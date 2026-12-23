"""Nested induction through a final field (p : P xs) -> C T.

T is a ground type, C a previously checked unary inductive. The argument
type may use earlier constructor fields but must not mention T. Rebuild
both the minor and the computation rule from the original telescope:
their binders live at different absolute depths.
"""
from recursor import Graph
from stream import array, fields, natural, require


def validate(reader, group, known, budget, run, family, ctors, recs, entries, names):
    from mutual import check_headers

    spec = group["types"][0]
    require(len(ctors) == 1 and spec["hasLargeElim"] and not spec["hasProjections"]
            and len(entries) == len(recs) == 2, "functional nested family")
    ctor = ctors[0]
    width = natural(group["ctors"][0]["numFields"])
    require(1 <= width <= 32, "functional nested field count")
    g = Graph(reader, family.name)
    zero = g.node("zero")
    u = g.node("param", 0)
    ground = g.node("sort", g.node("succ", zero))
    type_u = g.node("sort", g.node("succ", u))
    t = g.node("const", family.name, ())
    require(g.read(family.annotation, ()) == ground, "ground nested family")

    def slots(depth):
        ds, result, env = g.telescope(ctor.annotation, width, (), depth=depth)
        require(g.read(result, (), env, depth + width) == t
                and all(d not in g.mentions for d in ds[:-1]), "nonrecursive prefix")
        fn = g.nodes[ds[-1]]
        require(fn[0] == "forallE" and fn[1] not in g.mentions,
                "nested function domain")
        app = g.nodes[fn[2]]
        require(app[0] == "app" and app[2] == t, "nested function result")
        head = g.nodes[app[1]]
        require(head[0] == "const" and head[2] == (zero,), "ground carrier")
        return ds, head[1], fn[2]

    ds, carrier, ct = slots(2)
    require(carrier in reader.families and carrier in known, "unknown carrier")
    outer, members = reader.families[carrier]
    decl = known[carrier]
    require(decl.tag == "family" and len(decl.params) == 1 and len(outer["all"]) == 1
            and outer["numParams"] == 1 and not outer["numIndices"] and not outer["numNested"]
            and not outer["isK"] and not outer["isImpredicative"] and outer["hasLargeElim"]
            and outer["isRec"] and not outer["hasEta"] and not outer["hasProjections"]
            and 1 <= len(members) <= 32, "unsupported carrier")
    require(g.read(decl.annotation, decl.params) == g.node("forallE", type_u, type_u),
            "carrier universe")
    # Read generic constructor types before specialization. Each field is
    # literally the parameter or the same carrier applied to that parameter.
    a = g.var(0)
    ca = g.apply(g.node("const", carrier, (u,)), a)
    transitions = []
    for i, c in enumerate(members):
        require(c.params == decl.params and c.tag == "ctor" and known.get(c.name) == c
                and reader.constructors.get(c.name) == (carrier, i), "carrier constructor")
        n = reader.widths[c.name]
        types, result, env = g.telescope(c.annotation, n + 1, c.params)
        require(types[0] == type_u and all(d in (a, ca) for d in types[1:])
                and g.read(result, c.params, env, n + 1) == ca, "nonuniform carrier")
        transitions.append([int(d == ca) for d in types[1:]])
    require(any(0 in row for row in transitions), "phantom parameter")
    check_headers(reader, entries, [family.name], 0, 2, 1 + len(members))
    targets = t, ct
    prefix = [g.node("forallE", x, g.node("sort", u)) for x in targets]
    # The minor and its rule both introduce a fresh argument after all
    # the constructor fields. The domain was read *before* the last field.
    _, final, _ = g.telescope(ctor.annotation, width - 1, ())
    field = reader.exprs[reader.exprs[final][1]]
    require(field[0] == "forallE", "expected function syntax")

    def pointwise(kind, offset, fn):
        env = tuple(g.var(offset + k) for k in range(width - 1))
        # Local binders *inside* P start one slot deeper under this IH.
        domain = g.read(field[1], (), env, offset + width)
        f = g.var(offset + width - 1)
        value = g.apply(f, g.var(offset + width))
        return g.node(kind, domain, g.apply(fn, value))

    ih = pointwise("forallE", 2, g.var(1))
    made = g.apply(g.node("const", ctor.name, ()), *(g.var(2+j) for j in range(width)))
    prefix.append(g.bind("forallE", ds + [ih], g.apply(g.var(0), made)))
    for c, row in zip(members, transitions, strict=True):
        args = [g.var(len(prefix) + j) for j in range(len(row))]
        made = g.apply(g.node("const", c.name, (zero,)), t, *args)
        hyps = [g.apply(g.var(i), v) for i, v in zip(row, args, strict=True)]
        prefix.append(g.bind("forallE", [targets[i] for i in row] + hyps, g.apply(g.var(1), made)))
    arity = len(prefix)
    common = [g.var(i) for i in range(arity)]
    calls = [g.apply(g.node("const", n, (u,)), *common) for n in names]
    for owner, part in enumerate((ctors, members)):
        rec, row = entries[names[owner]]
        expected = g.bind("forallE", prefix + [targets[owner]], g.apply(g.var(owner), g.var(arity)))
        require(g.read(rec.annotation, rec.params) == expected and len(row["rules"]) == len(part),
                "nested recursor signature")
        for index, (c, rule) in enumerate(zip(part, array(row["rules"]), strict=True)):
            fields(rule, "ctor nfields rhs")
            if not owner:
                types, _, _ = slots(arity)
                hyps = [pointwise("lam", arity, calls[1])]
            else:
                steps = transitions[index]
                types = [targets[i] for i in steps]
                hyps = [g.apply(calls[i], g.var(arity+j)) for j, i in enumerate(steps)]
            args = [g.var(arity+j) for j in range(len(types))]
            rhs = g.apply(g.var(2 + owner + index), *args, *hyps)
            require(reader.name(rule["ctor"]) == c.name and natural(rule["nfields"]) == len(types)
                    and g.read(rule["rhs"], rec.params) == g.bind("lam", prefix + types, rhs),
                    "nested pointwise rule")

    # Nothing becomes available until every branch and header has matched.
    known.update({d.name: d for d in [family] + ctors + recs})
    reader.families[family.name] = (spec, ctors)
    reader.constructors[ctor.name] = (family.name, 0)
    reader.widths[ctor.name] = width
    reader.recursive_fields[ctor.name] = (width - 1,)
    reader.recursors[names[0]] = (spec, ctors)
    reader.recursors[names[1]] = (spec, members)
    primary = ((2, ((width - 1, names[1], "dependent"),)),)
    nested = tuple((3+i, tuple((j, names[k]) for j, k in enumerate(row)))
                   for i, row in enumerate(transitions))
    reader.mutual[names[0]] = (arity, family.name, primary, 0)
    reader.mutual[names[1]] = (arity, carrier, nested, 1)
    budget.regions += 1
    budget.peak_nodes = max(budget.peak_nodes, len(run.nf.nodes))
    budget.declarations += 2 + len(recs)
