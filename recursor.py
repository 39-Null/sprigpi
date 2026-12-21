"""Derive Lean recursors for one family, including a restricted indexed form.

The caller checks the inductive declaration, flags, positivity and constructor
types. This module independently reconstructs the recursor from those inputs.
It neither installs new declarations nor reduces a user-supplied rule.
"""
from stream import Decline, Reject, array, fields, natural, ref, require


def definite(condition, message):
    if not condition:
        raise Reject("recursor " + message)


def universe_names(reader, row):
    names = tuple(reader.name(i) for i in array(row["levelParams"]))
    require(len(names) <= 7 and all(names), "recursor universe scope")
    definite(len(set(names)) == len(names), "duplicate universe parameter")
    return names


class Graph:
    """Structural alpha comparison on a bounded DAG.

    The outermost term binder has level 0. Each new binder takes the current
    absolute depth as its level. Re-reading a field with a different context
    thus moves it under the motive and minors without capturing its parameters.
    Universe binders are represented by their positions, independently of names.
    """
    def __init__(self, reader, family):
        self.reader = reader
        self.family = family
        self.nodes = []
        self.ids = {}
        self.mentions = set()
        self.memo = {}
        self.level_memo = {}
        self.steps = 0

    def tick(self):
        self.steps += 1
        require(self.steps <= 120_000, "recursor work budget")

    def node(self, kind, *args):
        self.tick()
        key = kind, *args
        if key in self.ids:
            return self.ids[key]
        n = len(self.nodes)
        require(n < 32_768, "recursor graph budget")
        self.ids[key] = n
        self.nodes.append(key)
        if ((kind == "const" and args[0] == self.family) or
                (kind in ("app", "lam", "forallE", "letE") and
                 any(arg in self.mentions for arg in args))):
            self.mentions.add(n)
        return n

    def level(self, index, scope):
        self.tick()
        key = index, scope
        if key not in self.level_memo:
            tag, *args = self.reader.levels[ref(self.reader.levels, index)]
            if tag == "zero":
                result = self.node("zero")
            elif tag == "param":
                require(args[0] in scope, "free recursor universe")
                result = self.node("param", scope.index(args[0]))
            elif tag in ("succ", "max", "imax"):
                result = self.node(tag, *(self.level(i, scope) for i in args))
            else:
                raise Decline("unsupported recursor level")
            self.level_memo[key] = result
        return self.level_memo[key]

    def read(self, index, scope, env=(), depth=0):
        self.tick()
        require(depth <= 96, "recursor binder depth")
        key = index, scope, env, depth
        if key in self.memo:
            return self.memo[key]
        kind, *args = self.reader.exprs[ref(self.reader.exprs, index)]
        if kind == "bvar":
            definite(args[0] < len(env), "unbound variable")
            out = env[-1-args[0]]
        elif kind == "natVal":
            out = self.node("natVal", args[0])
        elif kind == "sort":
            out = self.node("sort", self.level(args[0], scope))
        elif kind == "const":
            out = self.node("const", args[0], tuple(self.level(u, scope) for u in args[1]))
        elif kind == "app":
            fn, arg = (self.read(j, scope, env, depth) for j in args)
            f, a = self.nodes[fn], self.nodes[arg]
            # A checked identity may be unfolded when the supplied type and
            # its universe agree exactly, including inside computation rules.
            if (f[0] == "const" and f[1] in self.reader.sort_identities and len(f[2]) == 1
                    and a[0] == "sort" and self.nodes[f[2][0]] == ("succ", a[1])):
                out = arg
            else:
                out = self.node("app", fn, arg)
        elif kind in ("lam", "forallE", "letE"):
            before = [self.read(j, scope, env, depth) for j in args[:-1]]
            body = self.read(args[-1], scope, env + (self.var(depth),), depth + 1)
            out = self.node(kind, *before, body)
        else:
            raise Decline("unsupported recursor subterm")
        self.memo[key] = out
        return out

    def var(self, depth):
        return self.node("var", depth)

    def apply(self, fn, *args):
        for arg in args:
            fn = self.node("app", fn, arg)
        return fn

    def bind(self, kind, domains, body):
        for domain in reversed(domains):
            body = self.node(kind, domain, body)
        return body

    def telescope(self, index, count, scope, env=(), depth=0):
        """Read count domains, preserving references to previous binders."""
        require(count + depth <= 96, "recursor telescope depth")
        domains = []
        for _ in range(count):
            tag, *args = self.reader.exprs[ref(self.reader.exprs, index)]
            require(tag == "forallE", "expected syntactic constructor telescope")
            domains.append(self.read(args[0], scope, env, depth))
            env += (self.var(depth),)
            depth += 1
            index = args[1]
        return domains, index, env


def legacy_flags(reader, result, ctors):
    """Only infer old-format flags when the elimination class is evident."""
    term = reader.exprs[ref(reader.exprs, result)]
    require(term[0] == "sort", "legacy inductive result")
    universe = reader.levels[ref(reader.levels, term[1])]
    if universe[0] == "succ":
        return True, False
    require(universe[0] == "zero", "legacy symbolic elimination")
    if not ctors:
        return True, False
    if len(ctors) > 1:
        return False, False
    require(natural(ctors[0]["numFields"]) == 0, "legacy elimination with fields")
    return True, True


def validate_recursor(reader, spec, ctors, rec):
    """Return None on a matching derivation. Reject clear contract violations only."""
    try:
        _validate(reader, spec, array(ctors), rec)
    except (KeyError, IndexError, TypeError, ValueError, RecursionError) as exc:
        raise Decline("unsupported recursor encoding") from exc


def _validate(reader, spec, ctors, rec):
    fields(rec, "name type all isUnsafe k levelParams numIndices numMinors numMotives numParams rules")
    require(rec["isUnsafe"] is False and type(rec["k"]) is bool, "unsafe or unknown recursor")
    indices = natural(spec["numIndices"])
    require(natural(spec["numNested"]) == 0 and indices <= 8, "nested or excessive indices")
    family = reader.name(spec["name"])
    require(tuple(map(reader.name, array(spec["all"]))) == (family,), "mutual inductive")
    require(reader.name(rec["name"]) == family + ("rec",), "nonstandard recursor name")
    definite(tuple(map(reader.name, array(rec["all"]))) == (family,), "family list mismatch")
    p, n = natural(spec["numParams"]), len(ctors)
    require(p + n <= 90, "recursor arity limit")
    if indices > 1:
        require(natural(rec["numIndices"]) == indices,
                "unsupported multi-index shape")
    definite(natural(rec["numParams"]) == p and natural(rec["numIndices"]) == indices
             and natural(rec["numMotives"]) == 1 and natural(rec["numMinors"]) == n,
             "arity mismatch")

    g = Graph(reader, family)
    us, vs = universe_names(reader, spec), universe_names(reader, rec)
    params, result, variables = g.telescope(spec["type"], p, us)
    legacy = "hasLargeElim" not in spec
    version = getattr(reader, "version", None)
    require(version is None or version == ("3.1.0" if legacy else "3.2.0"),
            "recursor flags do not match export version")
    if legacy:
        require(not indices and "isK" not in spec, "legacy indexed or mixed inductive flags")
        large, k = legacy_flags(reader, result, ctors)
    else:
        large, k = spec["hasLargeElim"], spec["isK"]
        require(type(large) is bool and type(k) is bool, "inductive flags")
    definite(rec["k"] == k, "K flag mismatch")
    definite(len(vs) == len(us) + int(large), "elimination universe arity")
    rules = array(rec["rules"])
    # Before format 3.2 even Prop-only recursors carried computation rules.
    if legacy:
        require(len(rules) == n, "legacy reduction count")
    else:
        definite(len(rules) == (n if large else 0), "reduction count")

    # Recursor universe binders are [motive-level?, family-levels...].
    # Use the family positions for the shared levels, and a fresh last slot
    # for the motive. This lets all decoded expressions share the same DAG.
    rec_scope = vs[1:] + vs[:1] if large else vs
    family_levels = tuple(g.node("param", i) for i in range(len(us)))
    elim = g.node("param", len(us)) if large else g.node("zero")
    rec_levels = ((elim,) if large else ()) + family_levels
    target = g.apply(g.node("const", family, family_levels), *variables)

    def family_indices(node):
        # Match a saturated family at the original parameters. Each index is
        # interpreted in the field's own context, not the major's context.
        rev = []
        for _ in range(indices):
            value = g.nodes[node]
            require(value[0] == "app" and value[2] not in g.mentions,
                    "invalid recursive index expression")
            rev.append(value[2])
            node = value[1]
        require(node == target, "indirect recursion or noncanonical family application")
        return tuple(reversed(rev))

    def major_telescope(depth):
        # The motive and the final target bind their own fresh copy of
        # the index before the major premise. Both copies share the parameters.
        domains, _, local = g.telescope(result, indices, us, variables, depth)
        args = local[p:]
        return domains + [g.apply(target, *args)], args

    motive_ty = g.bind("forallE", major_telescope(p)[0], g.node("sort", elim))
    motive = g.var(p)
    prefix = [*params, motive_ty]
    constructors = []
    for i, ctor in enumerate(ctors):
        name = reader.name(ctor["name"])
        scope = universe_names(reader, ctor)
        require(len(scope) == len(us), "constructor universe arity")
        domains, body, locs = g.telescope(ctor["type"], p, scope)
        require(domains == params, "noncanonical constructor parameters")
        count = natural(ctor["numFields"])
        depth = len(prefix)
        fields_ty, end, local = g.telescope(body, count, scope, locs, depth)
        constructed = g.read(end, scope, local, depth + count)
        index_args = family_indices(constructed)
        recursive = [j for j, field in enumerate(fields_ty) if field in g.mentions]
        constructors.append((name, scope, body, count, recursive))
        args = local[p:]
        ih = [g.apply(motive, *family_indices(fields_ty[j]), args[j]) for j in recursive]
        made = g.apply(g.node("const", name, family_levels), *local)
        minor = g.bind("forallE", fields_ty + ih, g.apply(motive, *index_args, made))
        prefix.append(minor)
    require(any(c[-1] for c in constructors) == spec["isRec"], "unresolved recursive field")
    major_types, index_args = major_telescope(len(prefix))
    major = g.var(len(prefix) + indices)
    expected = g.bind("forallE", prefix + major_types, g.apply(motive, *index_args, major))
    actual = g.read(rec["type"], rec_scope)
    require(actual == expected, "noncanonical recursor signature")

    # The rule for C_i binds the shared prefix and then C_i's fields.
    # Each direct recursive field additionally supplies its induction result.
    rec_fn = g.node("const", reader.name(rec["name"]), rec_levels)
    common = tuple(g.var(i) for i in range(len(prefix)))
    for i, rule in enumerate(rules):
        fields(rule, "ctor nfields rhs")
        name, scope, body, count, recursive = constructors[i]
        definite(reader.name(rule["ctor"]) == name, "rule constructor mismatch")
        definite(natural(rule["nfields"]) == count, "rule field arity")
        types, _, local = g.telescope(body, count, scope, variables, len(prefix))
        args = local[p:]
        calls = [g.apply(rec_fn, *common, *family_indices(types[j]), args[j]) for j in recursive]
        rhs = g.apply(g.var(p + 1 + i), *args, *calls)
        expected = g.bind("lam", prefix + types, rhs)
        actual = g.read(rule["rhs"], rec_scope)
        require(actual == expected, "noncanonical recursor reduction")
