"""Validation of ordinary single families, before adding any constants to the signature."""
from levels import simultaneous
from stream import Declaration, Decline, Reject, fields, array, natural, ref, require


def valid(cond, why):
    if not cond:
        raise Reject(why)


def keys(record, names):
    require(isinstance(record, dict) and set(names.split()) <= set(record), "incomplete family record")


def sig(reader, item, tag):
    keys(item, "name levelParams type isUnsafe")
    require(item["isUnsafe"] is False, "unsafe family")
    args = tuple(map(reader.name, array(item["levelParams"])))
    require(len(args) <= 6 and all(args), "family universe limit")
    valid(len(set(args)) == len(args), "duplicate family universe parameter")
    name = reader.name(item["name"])
    require(name, "anonymous family member")
    return Declaration(tag, name, args, ref(reader.exprs, item["type"]), None)


def split(node, nf):
    args = []
    while nf.nodes[node][0] == "App":
        nf.budget.tick()
        _, node, arg = nf.nodes[node]
        args.append(arg)
    return nf.nodes[node], list(reversed(args))


def telescope(run, term, size, env):
    """Check independent domains in their actual dependent contexts."""
    require(size <= 96, "telescope budget")
    ctx, sorts = (), []
    for _ in range(size):
        item = run.raw.exprs[term]
        if item[0] != "forallE":
            val, _ = run.infer(term, env, ctx)
            if run.nf.nodes[val][0] != "Pi":
                raise Reject("short telescope")
            raise Decline("computed telescope")
        ty, typ = run.infer(item[1], env, ctx)
        sorts.append(run.nf.sort(typ))
        ctx += ((ty, None),)
        term = item[2]
    val, ty = run.infer(term, env, ctx)
    run.nf.sort(ty)
    return val, ctx, sorts


def occurs(nf, term, name):
    todo, seen = [term], set()
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        nf.budget.tick()
        node = nf.nodes[i]
        if node[0] == "Rigid" and node[1] == name:
            return True
        if node[0] in {"Lam", "Pi", "App"}:
            todo.extend(node[1:])
        if node[0] == "Proj":
            todo.append(node[-1])
    return False


def check_target(run, expr, family, levels, p, n, count, context):
    nf = run.nf
    h, args = split(expr, nf)
    if h[0] == "Pi":
        raise Decline("computed constructor fields")
    valid(h[:2] == ("Rigid", family), "wrong family in constructor result")
    valid(h[2] == levels, "wrong universes in constructor result")
    valid(len(args) == p + n, "wrong family arity")
    for i, arg in enumerate(args[:p]):
        if nf.nodes[arg] != ("V", count - 1 - i):
            if nf.nodes[arg][0] == "V" and not nf._proposition(context[i][0], context[:i]):
                raise Reject("nonuniform constructor parameter")
            raise Decline("computed constructor parameter")
    for i in args[p:]:
        valid(not occurs(nf, i, family), "recursive index")
        # The resulting index has already been type checked in the telescope.
        # Its exact syntax must reappear in the reconstructed minor premise.


def check_field(run, term, family, levels, p, n, count, context):
    if not occurs(run.nf, term, family):
        return False
    nf = run.nf
    node = nf.nodes[term]
    while node[0] == "Pi":
        valid(not occurs(nf, node[1], family), "negative recursive occurrence")
        count += 1
        term = node[2]
        node = nf.nodes[term]
    head, _ = split(term, nf)
    require(head[:2] == ("Rigid", family), "nested occurrence")
    check_target(run, term, family, levels, p, n, count, context)
    return True


def check_block(reader, group, known, budget, checker):
    from flags import validate_flags
    from recursor import validate_recursor
    fields(group, "types ctors recs")
    ts, cs, rs = (array(group[k]) for k in ("types", "ctors", "recs"))
    require(ts and len(ts)+len(cs)+len(rs) <= 512, "family block size")
    decls = [sig(reader, t, "family") for t in ts]
    constructors = [sig(reader, t, "ctor") for t in cs]
    recursors = [sig(reader, t, "rec") for t in rs]
    names = [d.name for d in decls]
    slots = [d.name for d in decls + constructors + recursors]
    valid(len(set(slots)) == len(slots) and not any(i in known for i in slots),
          "duplicate family member")
    required = [i + ("rec",) for i in names]
    valid(not set(required).intersection(known), "reserved recursor name already in use")
    require(reader.version == "3.2.0", "family feature flags required")
    for spec in ts:
        keys(spec, "all ctors numParams numIndices isRec numNested isK isImpredicative hasLargeElim hasProjections hasEta")
        valid([reader.name(j) for j in array(spec["all"])] == names, "inconsistent mutual group")
        require(all(type(spec[k]) is bool for k in ("isRec","isK","isImpredicative","hasLargeElim","hasProjections","hasEta")),
                "inductive flag")
    if len(ts) > 1:
        for spec in ts:
            valid(not spec["isK"], "mutual K")
            for k in ("isImpredicative", "hasLargeElim"):
                valid(spec[k] == ts[0][k], "inconsistent mutual features")
        raise Decline("mutual family")
    spec, family = ts[0], decls[0]
    require(natural(spec["numNested"]) == 0, "nested recursor")
    valid(len(rs) == 1 and recursors[0].name == required[0], "missing or misnamed recursor")
    rec, elim = rs[0], recursors[0]
    keys(rec, "all k numMotives numMinors numParams numIndices rules")
    require(type(rec["k"]) is bool, "recursor flag")
    valid(list(map(reader.name, array(spec["ctors"]))) == [c.name for c in constructors],
          "constructor list mismatch")
    valid(list(map(reader.name, array(rec["all"]))) == names, "recursor family mismatch")
    p, n = natural(spec["numParams"]), natural(spec["numIndices"])
    valid((natural(rec["numParams"]), natural(rec["numIndices"]), natural(rec["numMotives"]),
           natural(rec["numMinors"])) == (p, n, 1, len(cs)), "recursor arity mismatch")
    zero, levels = simultaneous(len(family.params))
    env = tuple(zip(family.params, levels))
    require(len(known) <= 4096, "family environment limit")
    staged = dict(known)
    run = checker(reader, staged, budget, zero)
    nf = run.nf
    target, ctx, _ = telescope(run, family.annotation, p+n, env)
    level = nf.sort(target)
    may_prop = any(z.zero for z in level.parts)
    staged[family.name] = family
    fields_total, proofs, recursive = 0, True, False
    positions = {}
    for j, (ctor, d) in enumerate(zip(cs, constructors)):
        keys(ctor, "induct cidx numFields numParams")
        valid(reader.name(ctor["induct"]) == family.name and natural(ctor["cidx"]) == j and
              natural(ctor["numParams"]) == p and d.params == family.params, "constructor header")
        k = natural(ctor["numFields"])
        fields_total += k
        positions[d.name] = []
        result, domains, sorts = telescope(run, d.annotation, p+k, env)
        for i in range(p):
            nf.equal_types(ctx[i][0], domains[i][0], ctx[:i])
        check_target(run, result, family.name, levels, p, n, p+k, ctx)
        for i in range(p, p+k):
            if not spec["isImpredicative"]:
                valid(sorts[i].join(level) == level, "constructor field universe too high")
            proofs &= sorts[i].zero
            if check_field(run, domains[i][0], family.name, levels, p, n, i, ctx):
                recursive = True
                positions[d.name].append(i - p)
    validate_flags(spec, may_prop=may_prop, always_prop=level.zero, recursive=recursive,
                   field_proofs=proofs, num_ctors=len(cs), num_fields=fields_total, indices=n,
                   mutual=False, rec_k=rec["k"], rec_has_rules=bool(array(rec["rules"])),
                   excess_levels=len(elim.params)-len(family.params))
    valid(recursive == spec["isRec"], "inconsistent recursion flag")
    require(not run.nf.proof_step, "nonstructural constructor conversion")
    validate_recursor(reader, spec, cs, rec)
    staged.update({d.name: d for d in constructors})
    z, args = simultaneous(len(elim.params))
    rec_run = checker(reader, staged, budget, z)
    _, typ = rec_run.infer(elim.annotation, tuple(zip(elim.params, args)))
    rec_run.nf.sort(typ)
    known.update({d.name:d for d in decls + constructors + recursors})
    reader.families[family.name] = (spec, constructors)
    reader.recursors[elim.name] = (spec, constructors)
    for j, d in enumerate(constructors):
        reader.constructors[d.name] = (family.name, j)
        reader.widths[d.name] = cs[j]["numFields"]
        reader.recursive_fields[d.name] = tuple(positions[d.name])
    budget.declarations += len(slots)
    budget.regions += len(z.parts)+len(zero.parts)
    budget.peak_nodes = max(budget.peak_nodes, len(nf.nodes), len(rec_run.nf.nodes))
