"""A ground family T with one positive chain C.{0} T -> L.{0} T.

The already checked polymorphic declarations must themselves have the exact
shape of a unary wrapper and a finite-list family. The principal family and
all three recursor annotations have already passed the ordinary family checks.
Only structural, monomorphic derivations are admitted here.
"""
from recursor import Graph
from stream import array, fields, natural, require


def validate(reader, group, known, budget, run, family, ctors, recs):
    from mutual import verify_plan

    spec = group["types"][0]
    require(spec["numNested"] == 2 and not spec["numParams"] and not spec["numIndices"]
            and not family.params and spec["isRec"] and not spec["isK"]
            and not spec["hasEta"]
            and not spec["isImpredicative"] and spec["hasLargeElim"]
            and not run.nf.proof_step and not budget.pending_k
            and not budget.pending_application, "unsupported double nesting")
    require(family.name not in (("Nat",), ("Eq",)), "unsupported nested primitive")
    require(len(ctors) + 6 <= 84, "nested recursor size limit")
    rec_names = [family.name + (suffix,) for suffix in ("rec", "rec_1", "rec_2")]
    entries = {r.name:(r,row) for r,row in zip(recs,group["recs"],strict=True)}
    require(set(entries) == set(rec_names), "nested recursor names")

    g = Graph(reader, family.name)
    zero = g.node("zero")
    u = g.node("param",0)
    type_u = g.node("sort",g.node("succ",u))
    ground = g.node("sort",g.node("succ",zero))
    require(g.read(family.annotation,()) == ground, "expected a ground nested carrier")
    t = g.node("const",family.name,())
    def unary(name, recursive, widths):
        require(name in reader.families and name in known, "missing carrier declaration")
        meta, members = reader.families[name]
        decl = known[name]
        require(decl.tag == "family" and len(decl.params) == 1
                and len(meta["all"]) == 1 and meta["numParams"] == 1
                and not meta["numNested"] and not meta["numIndices"]
                and not meta["isK"] and not meta["isImpredicative"]
                and meta["hasLargeElim"] and meta["isRec"] == recursive
                and meta["hasEta"] != recursive and meta["hasProjections"] != recursive
                and [reader.widths[c.name] for c in members] == widths,
                "unrecognized unary carrier")
        require(g.read(decl.annotation,decl.params) == g.node("forallE",type_u,type_u),
                "unary carrier universe")
        require(all(c.tag == "ctor" and c.params == decl.params and known.get(c.name) == c
                    and reader.constructors.get(c.name) == (name,i)
                    for i,c in enumerate(members)), "unary constructor provenance")
        return members

    if spec["hasProjections"]:
        return functional(g, reader, known, budget, run, family, ctors, entries,
                          rec_names, spec, ground, t, unary)

    domains, rows = {}, {}
    outer = None
    for ctor, row in zip(ctors, group["ctors"], strict=True):
        width = natural(row["numFields"])
        require(width + 6 + len(ctors) <= 96, "nested rule depth")
        ds, result, env = g.telescope(ctor.annotation,width,())
        require(g.read(result,(),env,width) == t, "nested principal result")
        calls = []
        for j, domain in enumerate(ds):
            node = g.nodes[domain]
            if node[0] == "app" and node[2] == t:
                head = g.nodes[node[1]]
                require(head[0] == "const" and head[2] == (zero,) and head[1] in reader.families,
                        "expected a ground unary container")
                if outer is None:
                    outer = head[1]
                require(outer == head[1], "mixed specialized containers")
                calls.append((j,1))
            elif node[0] == "const":
                require(node[1] in known and node[1] != family.name,
                        "non-closed principal field")
            else:
                # Ordinary, nonrecursive data may be a closed prior C.{0} A.
                # Both constants predate T. Forbid computed arguments,
                # fields mentioning an earlier local and all hidden recursion.
                require(node[0] == "app" and domain not in g.mentions,
                        "unsupported principal field")
                head, arg = g.nodes[node[1]],g.nodes[node[2]]
                require(head[0] == "const" and head[1] in reader.families
                        and head[2] == (zero,) and arg[0] == "const"
                        and not arg[2] and arg[1] in known,
                        "expected ground nonrecursive application")
        domains[ctor.name] = ds
        rows[ctor.name] = (0,len(rows),ds,tuple(calls),None)
    require(outer is not None, "missing nested container")

    wrappers = unary(outer,False,[1])
    wrapper, = wrappers
    a = g.var(0)
    wrap_at_u = g.apply(g.node("const",outer,(u,)),a)
    ds, result, env = g.telescope(wrapper.annotation,2,wrapper.params)
    require(ds[0] == type_u and g.read(result,wrapper.params,env,2) == wrap_at_u,
            "unary wrapper result")
    layer = g.nodes[ds[1]]
    require(layer[0] == "app" and layer[2] == a, "nonuniform inner argument")
    inner_head = g.nodes[layer[1]]
    require(inner_head[0] == "const" and inner_head[2] == (u,) and inner_head[1] != outer,
            "inner carrier universe")
    inner = inner_head[1]
    members = unary(inner,True,[0,2])
    # Check the original polymorphic schemas, before substituting T.
    for ctor, expected in zip(members, ([type_u], [type_u,a,ds[1]]),strict=True):
        formal = g.bind("forallE",expected,ds[1])
        require(g.read(ctor.annotation,ctor.params) == formal, "inner constructor schema")

    targets = [t, g.apply(g.node("const",outer,(zero,)),t),
               g.apply(g.node("const",inner,(zero,)),t)]
    def component(owner,ctor,positions):
        slots = [targets[i] for i in positions]
        domains[ctor.name] = slots
        rows[ctor.name] = (owner,len(rows),slots,tuple(enumerate(positions)),None)
    component(1,wrapper,[2])
    component(2,members[0],[])
    component(2,members[1],[0,2])
    for elim, rec in entries.values():
        fields(rec,"name type all isUnsafe k levelParams numIndices numMinors numMotives numParams rules")
        require(len(elim.params) == 1 and rec["k"] is False
                and [reader.name(i) for i in array(rec["all"])] == [family.name]
                and natural(rec["numParams"]) == natural(rec["numIndices"]) == 0
                and natural(rec["numMotives"]) == 3 and natural(rec["numMinors"]) == len(rows),
                "nested recursor metadata")
    components = (ctors,wrappers,members)
    by_type = [[c.name for c in part] for part in components]
    arity = verify_plan(g,targets,rec_names,entries,by_type,domains,rows,[(),(t,),(t,)],True,
                        ctor_levels=[(),(zero,),(zero,)])

    # All signatures, rules and container instantiations matched. Install
    # only the new names; the two earlier families retain their own plans.
    known.update({d.name:d for d in [family]+ctors+recs})
    reader.families[family.name] = (spec,ctors)
    for i,c in enumerate(ctors):
        reader.constructors[c.name] = (family.name,i)
        reader.widths[c.name] = len(domains[c.name])
        reader.recursive_fields[c.name] = tuple(j for j,_ in rows[c.name][3])
    for owner,target in enumerate((family.name,outer,inner)):
        instructions = []
        for name in by_type[owner]:
            _,minor,_,calls,_ = rows[name]
            instructions.append((3+minor,tuple((j,rec_names[i]) for j,i in calls)))
        reader.recursors[rec_names[owner]] = (spec,components[owner])
        reader.mutual[rec_names[owner]] = (arity,target,tuple(instructions),int(owner != 0))
    budget.regions += 1
    budget.peak_nodes = max(budget.peak_nodes,len(run.nf.nodes))
    budget.declarations += 1 + len(ctors) + len(recs)


def functional(g, reader, known, budget, run, family, ctors, entries, rec_names,
               spec, ground, t, unary):
    """One positive function layer in a list-valued field.

    Derive, from already checked constructors, all components of
      T.mk : L (D -> L T) -> T
    where D is a previously installed, closed ground family. The same
    list constructors occur twice; rules are indexed by component,
    never by constructor name alone. No rule syntax is evaluated.
    """
    require(len(ctors) == 1 and reader.name(spec["ctors"][0]) == ctors[0].name,
            "functional nested record")
    principal = ctors[0]
    zero, u = g.node("zero"), g.node("param", 0)
    domains, body, env = g.telescope(principal.annotation, 1, ())
    require(g.read(body, (), env, 1) == t, "functional nested result")
    top = g.nodes[domains[0]]
    require(top[0] == "app", "functional nested container")
    head = g.nodes[top[1]]
    require(head[0] == "const" and head[2] == (zero,), "functional nested level")
    outer = head[1]
    members = unary(outer, True, [0, 2])
    # Check the full polymorphic constructor telescopes, including
    # parameter occurrences, before forming either specialization.
    a = g.var(0)
    type_u = g.node("sort", g.node("succ", u))
    l_a = g.apply(g.node("const", outer, (u,)), a)
    for c, fields_ in zip(members, ([type_u], [type_u, a, l_a]), strict=True):
        require(g.read(c.annotation, c.params) == g.bind("forallE", fields_, l_a),
                "functional list constructor schema")
    arrow = g.nodes[top[2]]
    inner = g.apply(top[1], t)
    require(arrow[0] == "forallE" and arrow[2] == inner, "functional nested codomain")
    arg = g.nodes[arrow[1]]
    require(arg[0] == "const" and not arg[2] and arg[1] in reader.families
            and arg[1] in known and not known[arg[1]].params
            and known[arg[1]].tag == "family" and arg[1] != family.name
            and g.read(known[arg[1]].annotation, ()) == ground,
            "functional nested argument")
    d = arrow[1]
    components = (ctors, members, members)
    targets = (t, domains[0], inner)
    slot_types = (([domains[0]],), ([], [top[2], domains[0]]), ([], [t, inner]))
    # Each triple states which field to visit, which specialized
    # recursor to call, and whether to visit under a new binder.
    calls = ((((0, 1, False),),),
             ((), ((0, 2, True), (1, 1, False))),
             ((), ((0, 0, False), (1, 2, False))))
    fixed = ((), (top[2],), (t,))
    prefix = [g.node("forallE", x, g.node("sort", u)) for x in targets]
    table = [[], [], []]
    for i, cs in enumerate(components):
        for j, c in enumerate(cs):
            width = len(prefix)
            slots = slot_types[i][j]
            args = [g.var(width + k) for k in range(len(slots))]
            induction = []
            for slot, target, under in calls[i][j]:
                value = args[slot]
                if under:
                    value = g.apply(value, g.var(width + len(args) + len(induction)))
                ih = g.apply(g.var(target), value)
                induction.append(g.node("forallE", d, ih) if under else ih)
            h = g.node("const", c.name, (zero,) if i else ())
            made = g.apply(h, *fixed[i], *args)
            prefix.append(g.bind("forallE", slots + induction, g.apply(g.var(i), made)))
            table[i].append((width, tuple((slot, rec_names[target], arg[1] if under else None)
                                         for slot, target, under in calls[i][j])))
    arity = len(prefix)
    common = [g.var(k) for k in range(arity)]
    for i, name in enumerate(rec_names):
        elim, rec = entries[name]
        fields(rec, "name type all isUnsafe k levelParams numIndices numMinors numMotives numParams rules")
        require(len(elim.params) == 1 and rec["k"] is False and rec["isUnsafe"] is False
                and [reader.name(n) for n in array(rec["all"])] == [family.name]
                and natural(rec["numParams"]) == natural(rec["numIndices"]) == 0
                and natural(rec["numMotives"]) == 3 and natural(rec["numMinors"]) == arity - 3
                and len(array(rec["rules"])) == len(components[i]), "functional nested metadata")
        expected = g.bind("forallE", prefix + [targets[i]], g.apply(g.var(i), g.var(arity)))
        require(g.read(elim.annotation, elim.params) == expected, "functional nested signature")
        for j, rule in enumerate(rec["rules"]):
            fields(rule, "ctor nfields rhs")
            slots = slot_types[i][j]
            require(reader.name(rule["ctor"]) == components[i][j].name
                    and natural(rule["nfields"]) == len(slots), "functional nested header")
            args = [g.var(arity + k) for k in range(len(slots))]
            induction = []
            for slot, target, under in calls[i][j]:
                child = g.node("const", rec_names[target], (u,))
                value = args[slot]
                if under:
                    value = g.apply(value, g.var(arity + len(slots)))
                call = g.apply(child, *common, value)
                induction.append(g.node("lam", d, call) if under else call)
            rhs = g.apply(g.var(table[i][j][0]), *args, *induction)
            rule_body = g.bind("lam", prefix + slots, rhs)
            require(g.read(rule["rhs"], elim.params) == rule_body, "functional nested rule")
    known.update({x.name: x for x in [family, principal] + [v[0] for v in entries.values()]})
    reader.families[family.name] = (spec, ctors)
    reader.constructors[principal.name] = (family.name, 0)
    reader.widths[principal.name] = 1
    reader.recursive_fields[principal.name] = (0,)
    for i, name in enumerate(rec_names):
        reader.recursors[name] = (spec, components[i])
        # Only the outer list takes a function-valued parameter.
        marker = (arg[1],) if i == 1 else int(i != 0)
        reader.mutual[name] = (arity, family.name if not i else outer, tuple(table[i]), marker)
    budget.regions += 1
    budget.peak_nodes = max(budget.peak_nodes, len(run.nf.nodes))
    budget.declarations += 2 + len(entries)
