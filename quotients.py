"""Check primitive quotient signatures independently of the file's names.

An ordinary definition or axiom cannot activate a computation rule. The
typing pass checks all primitive signatures after structural validation.
The only new redex is an eliminator applied to a verified constructor.
"""
from recursor import Graph
from stream import Reject, require

EQ = ("Eq",)
QUOT = ("Quot",)
MK = ("Quot", "mk")
LIFT = ("Quot", "lift")
IND = ("Quot", "ind")
NAMES = {"type": QUOT, "ctor": MK, "lift": LIFT, "ind": IND}


def check_signature(reader, known, decl):
    kind = decl.tag[5:]
    if decl.name != NAMES[kind] or len(decl.params) != (2 if kind == "lift" else 1):
        raise Reject("invalid quotient name or universe arity")
    if kind == "type":
        # Symbols of the same spelling already used by an unrelated
        # declaration must not acquire new meaning halfway through the file.
        if any(name in known for name in NAMES.values()):
            raise Reject("quotient name already occupied")
    else:
        for needed in ([QUOT] if kind == "ctor" else [QUOT, MK]):
            if needed in known and needed not in reader.quotients:
                raise Reject("nonprimitive quotient prerequisite")
            require(needed in reader.quotients, "missing quotient prerequisite")
    require(EQ in reader.families, "missing equality inductive")
    _, ctors = reader.families[EQ]
    if len(ctors) != 1 or len(known[EQ].params) != 1:
        raise Reject("invalid quotient equality family")

    # Absolute binder positions allow alpha renaming of both term and
    # universe variables. No identifiers are taken from the term graph.
    g = Graph(reader, EQ)
    sort = lambda level: g.node("sort", level)
    pi = lambda ds, body: g.bind("forallE", ds, body)
    const = lambda name, level: g.node("const", name, (level,))
    app = g.apply
    zero = g.node("zero")
    u, v = g.node("param", 0), g.node("param", 1)
    a, r, b, f, x, y = map(g.var, range(6))
    rel = pi([a, a], sort(zero))
    eq_type = pi([sort(u)], rel)
    refl_type = pi([sort(u), a], app(const(EQ, u), a, r, r))
    for d, wanted in [(known[EQ], eq_type), (ctors[0], refl_type)]:
        if g.read(d.annotation, d.params) != wanted:
            raise Reject("invalid equality prerequisite for quotient")
    prefix = [sort(u), rel]
    carrier = app(const(QUOT, u), a, r)
    if kind == "type":
        # A quotient over a proposition is still a type.
        wanted = pi(prefix, sort(g.node("max", g.node("succ", zero), u)))
    elif kind == "ctor":
        wanted = pi(prefix + [a], carrier)
    elif kind == "lift":
        respect = pi([a, a, app(r, x, y)],
                     app(const(EQ, v), b, app(f, x), app(f, y)))
        wanted = pi(prefix + [sort(v), pi([a], b), respect, carrier], b)
    else:
        predicate = pi([carrier], sort(zero))
        on_mk = pi([a], app(b, app(const(MK, u), a, r, f)))
        wanted = pi(prefix + [predicate, on_mk, carrier], app(b, x))
    actual = g.read(decl.annotation, decl.params)
    if actual != wanted:
        # An obviously wrong head is a malformed primitive. For a Pi
        # telescope there may be alternative but equivalent level syntax
        # (e.g. max u 1). Do not decide those by syntax alone.
        require(g.nodes[actual][0] not in ("forallE", "letE"),
                "noncanonical quotient telescope")
        if g.nodes[actual][0] == "const" and g.nodes[actual][1] in reader.families:
            raise Reject("family in place of quotient telescope")
        require(g.nodes[actual][0] == "sort", "unsupported quotient telescope")
        raise Reject("sort in place of quotient telescope")


def eliminate(nf, head, prefix, major):
    """Return the function and representative for a saturated redex."""
    from families import split
    name = head[1]
    if name not in nf.raw.quotients or name not in (LIFT, IND):
        return None
    if len(prefix) != (5 if name == LIFT else 4):
        return None
    ctor, args = split(major, nf)
    if ctor[:2] != ("Rigid", MK):
        return None
    require(MK in nf.raw.quotients and len(args) == 3 and ctor[2] == head[2][:1],
            "incompatible quotient constructor")
    # Both applications were already checked, including the proof of
    # compatibility in lift. Definitional equality need not be node identity.
    return prefix[3], args[2]
