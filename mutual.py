"""Strict monomorphic mutual blocks with direct recursive fields.

Build every type, minor and rule against the *ordered* family list.
Nothing from this block is installed until all checks succeed.
"""
from families import keys, split, telescope, valid
from flags import validate_flags
from levels import simultaneous
from recursor import Graph
from stream import array, fields, natural, require


def check_group(reader, group, known, budget, checker, families, ctors, recs):
    specs = group["types"]
    names = [d.name for d in families]
    count = len(names)
    rec_names = [name + ("rec",) for name in names]
    large = specs[0]["hasLargeElim"]
    require(count + len(ctors) < 84 and len(known) <= 4096, "mutual shape limit")
    require(not budget.pending_k and not budget.pending_application, "guarded mutual environment")
    require(not any(d.params for d in families + ctors), "polymorphic mutual block")
    require(("Nat",) not in names and ("Eq",) not in names, "mutual primitive")
    if natural(specs[0]["numParams"]) == 1:
        return check_uniform(reader, group, known, budget, checker, families, ctors, recs)
    for spec in specs:
        require(natural(spec["numParams"]) == natural(spec["numNested"]) == 0,
                "parameterized or nested mutual family")
    require(len(recs) == count and {r.name for r in recs} == set(rec_names),
            "nonstandard mutual recursor list")
    entries = {r.name: (r, row) for r, row in zip(recs, group["recs"], strict=True)}

    # The family *signatures* are elaborated before any member is available.
    # In particular a type may not use another new member as an index type.
    zero, _ = simultaneous(0)
    staged = dict(known)
    run = checker(reader, staged, budget, zero)
    nf = run.nf
    levels = []
    indexed = False
    for decl, spec in zip(families, specs, strict=True):
        n = natural(spec["numIndices"])
        target, _, _ = telescope(run, decl.annotation, n, ())
        levels.append(nf.sort(target))
        indexed |= n > 0
    require(not indexed, "indexed mutual family")
    require(not any(spec["hasEta"] for spec in specs), "mutual eta")
    require(all(level == levels[0] for level in levels), "different mutual universes")
    require(all(reader.exprs[d.annotation][0] == "sort" for d in families),
            "noncanonical mutual sort")
    staged.update({d.name: d for d in families})
    by_type = [[reader.name(j) for j in array(spec["ctors"])] for spec in specs]
    require([x for xs in by_type for x in xs] == [d.name for d in ctors],
            "noncanonical mutual constructor order")
    pos = {name: i for i, name in enumerate(names)}
    rows = {}
    recursive = False
    index = 0
    for owner, (decl, spec, constructor_names) in enumerate(zip(families, specs, by_type, strict=True)):
        for cidx, name in enumerate(constructor_names):
            row = group["ctors"][index]
            ctor = ctors[index]
            keys(row, "induct cidx numFields numParams")
            valid(reader.name(row["induct"]) == decl.name and natural(row["cidx"]) == cidx
                  and natural(row["numParams"]) == 0, "mutual constructor header")
            width = natural(row["numFields"])
            require(width + len(ctors) + count <= 96, "mutual rule depth")
            target, ctx, sorts = telescope(run, ctor.annotation, width, ())
            valid(nf.nodes[target] == ("Rigid", decl.name, ()), "wrong mutual constructor result")
            fields_raw, calls = [], []
            source = ctor.annotation
            for j, (slot, sort) in enumerate(zip(ctx, sorts, strict=True)):
                if not spec["isImpredicative"]:
                    valid(sort.join(levels[owner]) == levels[owner], "mutual field universe too high")
                _, ty, source = reader.exprs[source]
                raw = reader.exprs[ty]
                # For this fragment every domain is closed and atomic.
                # Other strictly positive fields need a richer reconstruction.
                require(raw[0] in ("sort", "const"), "computed mutual field")
                fields_raw.append(ty)
                if raw[0] == "const" and raw[1] in pos:
                    require(not raw[2] and nf.nodes[slot[0]] == ("Rigid", raw[1], ()),
                            "noncanonical mutual recursion")
                    calls.append((j, pos[raw[1]]))
                    recursive = True
            require(reader.exprs[source] == ("const", decl.name, ()),
                    "computed mutual constructor result")
            rows[name] = (owner, index, fields_raw, tuple(calls), all(s.zero for s in sorts))
            index += 1
    require(not nf.proof_step, "nonstructural mutual conversion")
    for owner, (decl, spec, ctor_names) in enumerate(zip(families, specs, by_type, strict=True)):
        elim, rec = entries[rec_names[owner]]
        fields(rec, "name type all isUnsafe k levelParams numIndices numMinors numMotives numParams rules")
        valid([reader.name(i) for i in array(rec["all"])] == names, "wrong mutual family list")
        valid(natural(rec["numParams"]) == natural(rec["numIndices"]) == 0 and
              natural(rec["numMotives"]) == count and natural(rec["numMinors"]) == len(ctors),
              "mutual recursor arity")
        require(type(rec["k"]) is bool, "mutual recursor flag")
        level = levels[owner]
        validate_flags(spec, may_prop=level.may_zero, always_prop=level.zero,
                       recursive=recursive, field_proofs=all(rows[n][4] for n in ctor_names),
                       num_ctors=len(ctor_names), indices=0, mutual=True, rec_k=rec["k"],
                       rec_has_rules=bool(array(rec["rules"])), excess_levels=len(elim.params),
                       num_fields=sum(len(rows[n][2]) for n in ctor_names))
        require(spec["isRec"] == recursive, "unsupported mutual recursion flag")

    # Recover motives, constructor minors and every pointwise direct call.
    g = Graph(reader, names[0])
    targets = [g.node("const", name, ()) for name in names]
    domains = {c.name: [g.read(i, ()) for i in rows[c.name][2]] for c in ctors}
    arity = verify_plan(g, targets, rec_names, entries, by_type, domains, rows, [()] * count, large)
    staged.update({ctor.name: ctor for ctor in ctors})
    for rec_name in rec_names:
        elim, rec = entries[rec_name]
        z, args = simultaneous(len(elim.params))
        sr = checker(reader, staged, budget, z)
        _, ty = sr.infer(elim.annotation, tuple(zip(elim.params, args)))
        sr.nf.sort(ty)
        budget.peak_nodes = max(budget.peak_nodes, len(sr.nf.nodes))
        budget.regions += z.size
    # The runtime uses the derived plan, never the supplied RHS.
    all_ctors = {ctor.name: ctor for ctor in ctors}
    known.update({d.name: d for d in families + ctors + recs})
    for owner, spec in enumerate(specs):
        local = [all_ctors[n] for n in by_type[owner]]
        reader.families[names[owner]] = (spec, local)
        reader.recursors[rec_names[owner]] = (spec, local)
        instructions = []
        for i, name in enumerate(by_type[owner]):
            _, minor, raw, calls, _ = rows[name]
            reader.constructors[name] = (names[owner], i)
            reader.widths[name] = len(raw)
            reader.recursive_fields[name] = tuple(j for j, _ in calls)
            instructions.append((count + minor, tuple((j, rec_names[family]) for j, family in calls)))
        reader.mutual[rec_names[owner]] = (arity, names[owner], tuple(instructions), 0)
    budget.regions += zero.size
    budget.peak_nodes = max(budget.peak_nodes, len(nf.nodes))
    budget.declarations += len(families) + len(ctors) + len(recs)


def verify_plan(g, targets, rec_names, entries, by_type, domains, rows, fixed, large,
                *, ctor_levels=None, params=()):
    """Derive recursor types and RHS terms for an ordered component plan.

    Each component has a closed carrier, and every recursive field has an
    unambiguous destination. A specialized container may add one fixed
    argument to the constructor *before* the runtime fields.
    """
    count = len(targets)
    out = g.node("param", 0) if large else g.node("zero")
    # All graph variables are absolute levels. Shared parameters precede
    # the motives and must also be passed to each recursive invocation.
    offset = len(params)
    prefix = [*params, *(g.bind("forallE", [t], g.node("sort", out)) for t in targets)]
    for owner, names in enumerate(by_type):
        for name in names:
            _, _, _, calls, _ = rows[name]
            ds = domains[name]
            args = [g.var(len(prefix) + j) for j in range(len(ds))]
            ih = [g.apply(g.var(offset + family), args[j]) for j, family in calls]
            levels = () if ctor_levels is None else ctor_levels[owner]
            made = g.apply(g.node("const", name, levels), *fixed[owner], *args)
            prefix.append(g.bind("forallE", ds + ih, g.apply(g.var(offset + owner), made)))
    common = tuple(g.var(i) for i in range(len(prefix)))
    for owner, rec_name in enumerate(rec_names):
        elim, rec = entries[rec_name]
        expected = g.bind("forallE", prefix + [targets[owner]], g.apply(g.var(offset + owner), g.var(len(prefix))))
        require(g.read(elim.annotation, elim.params) == expected, "noncanonical mutual recursor type")
        rules = rec["rules"]
        require(len(rules) == (len(by_type[owner]) if large else 0), "mutual reduction count")
        for i, rule in enumerate(rules):
            fields(rule, "ctor nfields rhs")
            name = by_type[owner][i]
            require(g.reader.name(rule["ctor"]) == name and natural(rule["nfields"]) == len(domains[name]),
                    "mutual rule header")
            _, minor, raw, calls, _ = rows[name]
            args = [g.var(len(prefix) + j) for j in range(len(raw))]
            applications = [g.apply(g.node("const", rec_names[fam], (out,)), *common, args[j])
                            for j, fam in calls]
            rhs = g.apply(g.var(offset + count + minor), *args, *applications)
            expected = g.bind("lam", prefix + domains[name], rhs)
            require(g.read(rule["rhs"], elim.params) == expected, "noncanonical mutual rule")
    return len(prefix)


def check_uniform(reader, group, known, budget, checker, families, ctors, recs):
    """A pair of mutually defined Type -> Type carriers.

    A field is either the uniform parameter or exactly one of the two
    carriers at that same parameter. No indices, negative occurrences,
    arbitrary type constructors, hidden dependencies or coercions.
    """
    names = [d.name for d in families]
    specs = group["types"]
    require(len(names) == len(recs) == 2 and
            all(natural(s["numParams"]) == 1 and natural(s["numIndices"]) ==
                natural(s["numNested"]) == 0 and s["hasLargeElim"] and s["isRec"]
                and not (s["isImpredicative"] or s["hasEta"]) for s in specs),
            "unsupported mutual carrier shape")
    rec_names = [name + ("rec",) for name in names]
    entries = {r.name: (r, row) for r, row in zip(recs, group["recs"], strict=True)}
    require(set(entries) == set(rec_names), "mutual carrier recursors")
    by_type = [[reader.name(j) for j in array(s["ctors"])] for s in specs]
    require([name for part in by_type for name in part] == [d.name for d in ctors]
            and all(by_type), "mutual carrier constructor order")
    g = Graph(reader, names[0])
    ground = g.node("sort", g.node("succ", g.node("zero")))
    a = g.var(0)
    targets = [g.apply(g.node("const", name, ()), a) for name in names]
    z, _ = simultaneous(0)
    staged = dict(known)
    run = checker(reader, staged, budget, z)
    for d in families:
        require(g.read(d.annotation, ()) == g.node("forallE", ground, ground),
                "nonuniform mutual signature")
        run.nf.sort(run.infer(d.annotation, ())[1])
    staged.update({d.name:d for d in families})
    domains, rows = {}, {}
    for owner, part in enumerate(by_type):
        for index, name in enumerate(part):
            i = len(rows)
            d, spec = ctors[i], group["ctors"][i]
            keys(spec, "induct cidx numFields numParams")
            width = natural(spec["numFields"])
            require(reader.name(spec["induct"]) == names[owner] and natural(spec["cidx"]) == index
                    and natural(spec["numParams"]) == 1 and width + len(ctors) + 3 <= 96,
                    "mutual carrier header")
            ds, result, env = g.telescope(d.annotation, 1 + width, ())
            require(ds[0] == ground and g.read(result, (), env, 1 + width) == targets[owner]
                    and all(x == a or x in targets for x in ds[1:]), "mutual carrier constructor")
            run.nf.sort(run.infer(d.annotation, ())[1])
            calls = tuple((j,targets.index(x)) for j,x in enumerate(ds[1:]) if x != a)
            rows[name] = (owner, i, ds[1:], calls, None)
            domains[name] = ds[1:]
    require(any(row[3] for row in rows.values()) and not run.nf.proof_step, "carrier recursion")
    check_headers(reader, entries, names, 1, 2, len(rows))
    for s, part in zip(specs, by_type, strict=True):
        validate_flags(s, may_prop=False, always_prop=False, recursive=True,
                       field_proofs=not any(domains[n] for n in part), num_ctors=len(part),
                       indices=0, mutual=True, rec_k=False, rec_has_rules=True,
                       excess_levels=1, num_fields=sum(len(domains[n]) for n in part))
    arity = verify_plan(g, targets, rec_names, entries, by_type, domains, rows,
                        [(a,), (a,)], True, params=(ground,))
    staged.update({d.name:d for d in ctors})
    for r in recs:
        u, args = simultaneous(len(r.params))
        check = checker(reader, staged, budget, u)
        check.nf.sort(check.infer(r.annotation, tuple(zip(r.params, args)))[1])
        require(not check.nf.proof_step, "nonstructural carrier signature")
        budget.peak_nodes = max(budget.peak_nodes, len(check.nf.nodes))
        budget.regions += u.size
    require(not budget.pending_k and not budget.pending_application, "guarded carrier")
    install_plan(reader, known, budget, run, families, specs, ctors, recs,
                 rec_names, names, by_type, arity, rows, (1,1))


def check_headers(reader, entries, names, params, motives, minors):
    for elim, rec in entries.values():
        fields(rec, "name type all isUnsafe k levelParams numIndices numMinors numMotives numParams rules")
        require(len(elim.params) == 1 and rec["k"] is False
                and [reader.name(i) for i in array(rec["all"])] == names
                and natural(rec["numParams"]) == params and natural(rec["numIndices"]) == 0
                and natural(rec["numMotives"]) == motives and natural(rec["numMinors"]) == minors,
                "mutual carrier metadata")
        array(rec["rules"])


def install_plan(reader, known, budget, run, families, specs, ctors, recs,
                 rec_names, names, by_type, arity, rows, fixed):
    """Register only fully verified declarations. Old constructors never change."""
    known.update({d.name:d for d in families + ctors + recs})
    for owner, part in enumerate(by_type):
        members = [known[name] for name in part]
        spec = specs[owner] if owner < len(specs) else specs[0]
        if owner < len(families):
            reader.families[names[owner]] = (spec, members)
        instructions = []
        for i, name in enumerate(part):
            _, minor, ds, calls, _ = rows[name]
            if owner < len(families):
                reader.constructors[name] = (names[owner], i)
                reader.widths[name] = len(ds)
                reader.recursive_fields[name] = tuple(j for j,_ in calls)
            instructions.append((arity - len(rows) + minor,
                                 tuple((j, rec_names[n]) for j,n in calls)))
        reader.recursors[rec_names[owner]] = (spec, members)
        reader.mutual[rec_names[owner]] = (arity, names[owner], tuple(instructions), fixed[owner])
    budget.peak_nodes = max(budget.peak_nodes, len(run.nf.nodes))
    budget.regions += 1
    budget.declarations += len(families) + len(ctors) + len(recs)


def check_specialization(reader, group, known, budget, run, family, ctors, recs, group_names):
    """Specialize BOTH components in declaration order, whichever is used first."""
    spec = group["types"][0]
    require(len(group_names) == 2 and len(set(group_names)) == 2 and len(recs) == 3
            and not family.params and not spec["numIndices"] and not spec["numParams"]
            and spec["hasLargeElim"] and spec["isRec"] and not spec["isK"]
            and not spec["hasEta"] and not spec["isImpredicative"]
            and family.name not in (("Nat",), ("Eq",)) and not run.nf.proof_step,
            "unsupported nested mutual specialization")
    names = [family.name] + group_names
    rec_names = [family.name + (s,) for s in ("rec", "rec_1", "rec_2")]
    entries = {r.name:(r,row) for r,row in zip(recs,group["recs"],strict=True)}
    require(set(entries) == set(rec_names), "specialization names")
    g = Graph(reader, family.name)
    ground = g.node("sort", g.node("succ", g.node("zero")))
    t = g.node("const", family.name, ())
    require(g.read(family.annotation, ()) == ground, "specialization sort")
    targets = [t] + [g.apply(g.node("const", name, ()), t) for name in group_names]
    parts = [ctors]
    for name in group_names:
        info = reader.families.get(name)
        require(info and known[name].tag == "family" and not known[name].params
                and [reader.name(j) for j in info[0]["all"]] == group_names
                and info[0]["numParams"] == 1 and not info[0]["numIndices"]
                and not info[0]["numNested"] and info[0]["hasLargeElim"]
                and not info[0]["hasEta"] and info[0]["isRec"]
                and name + ("rec",) in reader.mutual
                and g.read(known[name].annotation, ()) == g.node("forallE",ground,ground),
                "missing uniform mutual group")
        parts.append(info[1])
    by_type = [[c.name for c in part] for part in parts]
    total = sum(map(len,parts))
    require(0 < total <= 80, "specialization size")
    domains, rows = {}, {}
    for owner, part in enumerate(parts):
        for index, ctor in enumerate(part):
            if owner:
                width = reader.widths[ctor.name]
                require(not ctor.params and known.get(ctor.name) == ctor and
                        reader.constructors[ctor.name] == (names[owner], index),
                        "specialized constructor ownership")
                params, src, _ = g.telescope(ctor.annotation, 1, ())
                require(params == [ground], "specialized constructor parameter")
                env = (t,)
            else:
                width = natural(group["ctors"][index]["numFields"])
                src, env = ctor.annotation, ()
            require(width + total + 3 <= 96, "specialized constructor depth")
            ds, body, env = g.telescope(src, width, (), env)
            require(g.read(body, (), env, width) == targets[owner]
                    and all(x in targets for x in ds), "nonuniform specialized fields")
            calls = tuple((j,targets.index(x)) for j,x in enumerate(ds))
            rows[ctor.name] = (owner,len(rows),ds,calls,None)
            domains[ctor.name] = ds
    require(any(i for name in by_type[0] for _,i in rows[name][3]), "missing carrier field")
    require(any(i == 0 for part in by_type[1:] for name in part for _,i in rows[name][3]),
            "phantom carrier")
    check_headers(reader, entries, names[:1], 0, 3, total)
    arity = verify_plan(g, targets, rec_names, entries, by_type, domains, rows,
                        [(),(t,),(t,)], True)
    install_plan(reader, known, budget, run, [family], [spec], ctors, recs,
                 rec_names, names, by_type, arity, rows, (0,1,1))


def nested_scope(reader, group, known, local, budget):
    """Visit reachable rule expressions before trusting nested elimination.

    A syntactic name in the string table is not a declaration. Every constant
    in a computation rule must already exist or be introduced by this block.
    In particular a later definition cannot supply an auxiliary recursor.
    Do not traverse unrelated nodes, infer types or execute user reductions.
    """
    from stream import ref
    seen = set()
    for rec in group["recs"]:
        for rule in array(rec["rules"]):
            keys(rule, "rhs")
            pending = [ref(reader.exprs, rule["rhs"])]
            while pending:
                budget.tick()
                x = pending.pop()
                if x in seen:
                    continue
                require(len(seen) < 32768, "nested scope budget")
                seen.add(x)
                op, *args = reader.exprs[x]
                if op == "const":
                    valid(args[0] in local or args[0] in known, "undeclared nested rule constant")
                elif op in ("app", "lam", "forallE", "letE"):
                    pending.extend(args)
                elif op == "proj":
                    pending.append(args[-1])


def check_witness(reader, group, known, budget, run, family, ctors, recs):
    """A proposition F : P -> I -> Prop with nested existential fields.

    Restrict to monomorphic F, closed I, uniform parameter and impredicative
    small elimination. Reconstruct the *original* carrier and its constructor
    before specializing it. Only the witness and its evidence are exposed.
    """
    s = group["types"][0]
    require(s["numNested"] == s["numIndices"] == s["numParams"] == 1
            and s["isImpredicative"] and not s["isK"] and not s["hasLargeElim"]
            and not family.params and not run.nf.proof_step
            and family.name not in (("Nat",), ("Eq",))
            and 0 < len(ctors) < 80, "nested witness family")
    g = Graph(reader, family.name)
    const = lambda name: g.node("const", name, ())
    prop = g.node("sort", g.node("zero"))
    ds, tail, _ = g.telescope(family.annotation, 2, ())
    p, i = ds
    require(g.nodes[p][0] == "sort" and g.nodes[i][0] == "const"
            and not g.nodes[i][2] and g.nodes[i][1] in known
            and reader.exprs[tail] == ("sort", 0), "indexed proposition signature")
    a = g.var(0)
    base = g.apply(const(family.name), a)
    def pred(depth):
        return g.node("lam", i, g.apply(base, g.var(depth)))

    widths = [row["numFields"] for row in group["ctors"]]
    require(1 in widths and set(widths) <= {0, 1}, "witness field count")
    field = reader.exprs[ctors[widths.index(1)].annotation][2]
    carrier = g.read(reader.exprs[field][1], (), (a,), 1)
    def spine(node):
        args = []
        while g.nodes[node][0] == "app":
            _, node, arg = g.nodes[node]
            args.append(arg)
        return g.nodes[node], args[::-1]

    head, parts = spine(carrier)
    require(head[0] == "const" and head[1] in reader.families and len(head[2]) == 1
            and parts == [i, pred(1)], "noncanonical witness field")
    outer = head[1]
    spec, members = reader.families[outer]
    require(len(members) == len(spec["all"]) == 1 and spec["numParams"] == 2
            and not spec["numIndices"] and not spec["numNested"]
            and not spec["isRec"] and spec["isImpredicative"]
            and not spec["hasLargeElim"] and not spec["isK"]
            and reader.widths[members[0].name] == 2, "unsupported witness carrier")
    orig, intro = known[outer], members[0]
    require(len(orig.params) == 1 and orig.params == intro.params, "witness universes")
    u = g.node("param", 0)
    source = [g.node("sort", u), g.node("forallE", a, prop)]
    body = g.apply(g.node("const", outer, (u,)), a, g.var(1))
    require(g.read(orig.annotation, orig.params) == g.bind("forallE", source, prop)
            and g.read(intro.annotation, orig.params) == g.bind("forallE", source + [
                a, g.apply(g.var(1), g.var(2))], body), "witness constructor shape")
    def witness(depth):
        return g.apply(g.node(*head), i, pred(depth))

    # Use absolute binder levels throughout. The predicate lambda occurs
    # repeatedly at different depths, including underneath the IH itself.
    main, aux = g.var(1), g.var(2)
    prefix = [p, g.bind("forallE", [i, g.apply(base, g.var(1))], prop),
              g.node("forallE", witness(2), prop)]
    for ctor, width in zip(ctors, widths, strict=True):
        k = len(prefix)
        domains, after, _ = g.telescope(ctor.annotation, 1, ())
        require(domains == [p], "witness parameter")
        args, result, env = g.telescope(after, width, (), (a,), k)
        require(args == ([witness(k)] if width else []), "witness substitution")
        target, indices = spine(g.read(result, (), env, k + width))
        require(target == ("const", family.name, ()) and len(indices) == 2
                and indices[0] == a and indices[1] not in g.mentions, "witness index")
        made = g.apply(const(ctor.name), a)
        if width:
            made = g.apply(made, g.var(k))
            args.append(g.apply(aux, g.var(k)))
        prefix.append(g.bind("forallE", args, g.apply(main, indices[1], made)))
    k = len(prefix)
    x, proof = g.var(k), g.var(k+1)
    term = g.apply(g.node("const", intro.name, head[2]), i, pred(k+3), x, proof)
    prefix.append(g.bind("forallE", [i, g.apply(pred(k+1), x), g.apply(main, x, proof)],
                         g.apply(aux, term)))
    k += 1
    x, proof = g.var(k), g.var(k+1)
    req = {family.name + ("rec",): (1, [i, g.apply(base, x)], g.apply(main, x, proof)),
           family.name + ("rec_1",): (0, [witness(k)], g.apply(aux, x))}
    require({d.name for d in recs} == req.keys(), "witness recursors")
    for d, row in zip(recs, group["recs"], strict=True):
        fields(row, "name type all isUnsafe k levelParams numIndices numMinors numMotives numParams rules")
        n, ds, result = req[d.name]
        require(not d.params and row["k"] is False and not array(row["rules"])
                and [reader.name(j) for j in array(row["all"])] == [family.name]
                and natural(row["numParams"]) == 1 and natural(row["numIndices"]) == n
                and natural(row["numMotives"]) == 2 and natural(row["numMinors"]) == len(ctors)+1
                and g.read(d.annotation, ()) == g.bind("forallE", prefix + ds, result),
                "noncanonical witness recursor")
    # The recursors are proposition-valued and have no computation rules.
    known.update({d.name:d for d in [family] + ctors + recs})
    reader.families[family.name] = s, ctors
    for j, c in enumerate(ctors):
        reader.constructors[c.name] = family.name, j
        reader.widths[c.name] = widths[j]
        reader.recursive_fields[c.name] = ()
    budget.peak_nodes = max(budget.peak_nodes, len(run.nf.nodes))
    budget.declarations += 1 + len(ctors) + len(recs)
    budget.regions += 1


def check_nested(reader, group, known, budget, run, family, ctors, recs):
    """One direct monomorphic container C T nested in a ground family T.

    Analyze C in its original, already checked declaration. Its fields must
    specialize literally to T or C T. Hence no hidden function domain,
    parameter substitution under an index, or nonuniform recursion can
    acquire a trusted rule here.
    """
    spec = group["types"][0]
    require(not budget.pending_k and not budget.pending_application, "guarded nested environment")
    nested_scope(reader, group, known, {x.name for x in [family] + ctors + recs}, budget)
    if spec["numIndices"] and spec["isImpredicative"]:
        return check_witness(reader, group, known, budget, run, family, ctors, recs)
    if spec["numNested"] == 2:
        # Dispatch on a syntactic field head, never on recursor order.
        for ctor in ctors:
            source = ctor.annotation
            while reader.exprs[source][0] == "forallE":
                budget.tick()
                _, field, source = reader.exprs[source]
                dom = reader.exprs[field]
                if dom[0] == "app":
                    head = reader.exprs[dom[1]]
                    if head[0] == "const" and not head[2] and head[1] in reader.families:
                        names = [reader.name(j) for j in reader.families[head[1]][0]["all"]]
                        if len(names) == 2:
                            return check_specialization(reader, group, known, budget, run,
                                                        family, ctors, recs, names)
        from two_nested import validate
        return validate(reader, group, known, budget, run, family, ctors, recs)
    require(spec["numNested"] == 1 and not spec["numParams"] and not spec["numIndices"]
            and not family.params and not spec["isK"] and not spec["hasEta"]
            and not spec["isImpredicative"] and not run.nf.proof_step
            and reader.exprs[family.annotation][0] == "sort", "nested recursor")
    require(family.name not in (("Nat",), ("Eq",)), "unsupported nested primitive")
    rec_names = [family.name + (s,) for s in ("rec", "rec_1")]
    entries = {r.name: (r, row) for r, row in zip(recs, group["recs"], strict=True)}
    require(set(entries) == set(rec_names), "nested recursor names")
    g = Graph(reader, family.name)
    t = g.node("const", family.name, ())
    container, outer_name = None, None
    domains, rows = {}, {}
    for ctor, row in zip(ctors, group["ctors"], strict=True):
        width = natural(row["numFields"])
        ds, result, env = g.telescope(ctor.annotation, width, ())
        require(g.read(result, (), env, width) == t, "nested recursor result")
        calls = []
        for j, d in enumerate(ds):
            node = g.nodes[d]
            if d == t:
                calls.append((j, 0))
            elif node[0] == "app" and node[2] == t:
                head = g.nodes[node[1]]
                require(head[0] == "const" and not head[2] and head[1] in reader.families,
                        "nested recursor container")
                if container is None:
                    container, outer_name = d, head[1]
                require(d == container, "multiple nested containers")
                calls.append((j, 1))
            elif node[0] == "forallE":
                from dependent_nested import validate
                return validate(reader, group, known, budget, run, family, ctors, recs,
                                entries, rec_names)
            else:
                require(node[0] in ("sort", "const"), "computed nested component")
        domains[ctor.name] = ds
        rows[ctor.name] = (0, len(rows), ds, tuple(calls), None)
    require(container is not None, "nested recursor")
    outer, members = reader.families[outer_name]
    require(outer["numParams"] == 1 and outer["numIndices"] == outer["numNested"] == 0
            and not outer["isImpredicative"] and not outer["isK"]
            and not known[outer_name].params and len(outer["all"]) == 1, "nested recursor")
    require(len(members) + len(ctors) + 2 <= 84, "nested recursor size limit")
    sort = g.read(family.annotation, ())
    require(g.read(known[outer_name].annotation, ()) == g.node("forallE", sort, sort),
            "nested recursor universe")
    contains = False
    for ctor in members:
        width = reader.widths[ctor.name]
        domain, body, _ = g.telescope(ctor.annotation, 1, ())
        require(domain == [sort], "nested recursor constructor parameter")
        ds, result, env = g.telescope(body, width, (), (t,))
        require(g.read(result, (), env, width) == container, "nested recursor constructor result")
        require(all(d in (t, container) for d in ds), "nested recursor field")
        contains |= t in ds
        calls = tuple((j, 0 if d == t else 1) for j, d in enumerate(ds))
        domains[ctor.name] = ds
        rows[ctor.name] = (1, len(rows), ds, calls, None)
    # An empty carrier has no branch and no reduction rules. The
    # independently checked auxiliary motive still includes this type.
    require(contains or not members, "nested recursor phantom")
    large = spec["hasLargeElim"]
    require(not large or outer["hasLargeElim"], "restricted nested recursor elimination")
    by_type = [[c.name for c in part] for part in (ctors, members)]
    for elim, rec in entries.values():
        fields(rec, "name type all isUnsafe k levelParams numIndices numMinors numMotives numParams rules")
        require(len(elim.params) == int(large) and rec["k"] is False
                and [reader.name(i) for i in array(rec["all"])] == [family.name]
                and natural(rec["numParams"]) == natural(rec["numIndices"]) == 0
                and natural(rec["numMotives"]) == 2 and natural(rec["numMinors"]) == len(rows),
                "nested recursor metadata")
    arity = verify_plan(g, [t, container], rec_names, entries, by_type, domains, rows, [(), (t,)], large)
    known.update({d.name: d for d in [family] + ctors + recs})
    reader.families[family.name] = (spec, ctors)
    for i, ctor in enumerate(ctors):
        name = ctor.name
        reader.constructors[name] = (family.name, i)
        reader.widths[name] = len(domains[name])
        reader.recursive_fields[name] = tuple(j for j, _ in rows[name][3])
    for owner, target in enumerate((family.name, outer_name)):
        instructions = []
        for name in by_type[owner]:
            _, minor, _, calls, _ = rows[name]
            instructions.append((2 + minor, tuple((j, rec_names[i]) for j, i in calls)))
        reader.recursors[rec_names[owner]] = (spec, (ctors, members)[owner])
        reader.mutual[rec_names[owner]] = (arity, target, tuple(instructions), owner)
    budget.regions += 1
    budget.peak_nodes = max(budget.peak_nodes, len(run.nf.nodes))
    budget.declarations += 1 + len(ctors) + len(recs)


def reduce_group(nf, head, prefix, major):
    arity, target, rules, fixed = nf.raw.mutual[head[1]]
    if len(prefix) != arity:
        return None
    ctor, data = split(major, nf)
    owner = nf.raw.constructors.get(ctor[1]) if ctor[0] == "Rigid" else None
    if owner is None or owner[0] != target:
        if not fixed or not nf.raw.families[target][0]["hasEta"]:
            return None
        # Only the unary outer wrapper in a checked two-layer plan is
        # eligible. A neutral major z is definitionally the constructor
        # applied to its sole projection, including for dependent motives.
        spec, members = nf.raw.recursors[head[1]]
        require(spec["numNested"] == 2 and fixed == 1 and owner is None
                and ctor[0] in ("V", "Proj", "Rigid")
                and nf.raw.families[target][0]["hasProjections"]
                and len(members) == len(rules) == 1
                and nf.raw.widths[members[0].name] == 1, "nested eta major")
        from reductions import project
        data = (project(nf,target,0,major),)
        minor, calls = rules[0]
    else:
        if fixed:
            spec = nf.raw.recursors[head[1]][0]
            if spec["numNested"] == 2:
                expected = nf.raw.name(spec["name"])
                carrier_group = nf.raw.families[target][0]["all"]
                levels_match = (not ctor[2] if len(carrier_group) == 2 else
                                len(ctor[2]) == 1 and ctor[2][0].zero)
                require(levels_match and data,
                        "unresolved specialized constructor")
                if isinstance(fixed, tuple):
                    # The major must specialize the same list constructor
                    # at D -> L T. Check its closed parameter in this arena.
                    d, _ = nf.constant(fixed[0], ())
                    t, _ = nf.constant(expected, ())
                    l, _ = nf.constant(target, ctor[2])
                    ty = nf.make("Pi", d, (yield nf._apply(l, t)))
                    require(data[0] == ty, "functional nested parameter")
                    fixed = 1
                else:
                    require(nf.nodes[data[0]] == ("Rigid", expected, ()),
                        "unresolved specialized constructor")
        data = data[fixed:]
        require(len(data) == nf.raw.widths[ctor[1]], "mutual constructor saturation")
        minor, calls = rules[owner[1]]
    result = prefix[minor]
    for value in data:
        result = yield nf._apply(result, value)
    for step in calls:
        index, rec_name = step[:2]
        domain = step[2] if len(step) == 3 else None
        child, _ = nf.constant(rec_name, head[2])
        for arg in prefix:
            child = yield nf._apply(child, arg)
        if domain is None:
            child = yield nf._apply(child, data[index])
        else:
            # Reconstruct fun x : D => rec prefix (f x). Weaken both
            # the prefix and the field under x, even for open majors.
            if domain == "dependent":
                # Replay the checked constructor telescope with the actual
                # preceding arguments. This recovers P xs without referring
                # to any variable in the graph used to certify the rule.
                _, ty = nf.constant(ctor[1], ctor[2])
                for field in data[:index]:
                    _, rest = nf._function(ty)
                    ty = nf.instantiate(rest, field)
                fn, _ = nf._function(ty)
                d, _ = nf._function(fn)
            else:
                d, _ = nf.constant(domain, ())
            lifted = nf.lift(data[index], 1)
            value = yield nf._apply(lifted, nf.make("V", 0))
            body = yield nf._apply(nf.lift(child, 1), value)
            child = nf.make("Lam", d, body)
        result = yield nf._apply(result, child)
    return result

