"""Opaque String literals with an optional checked scalar-list expansion."""
from byte_literals import dependencies, schema
from stream import Reject, require


def signature(run):
    """Check the dependent introduction interface, not just a family name."""
    schema(run)
    (byte, nat, _, _), (_, _, _, _, payload) = dependencies(run)
    nf, zero = run.nf, run.zero
    small, prop = nf.make("Sort", zero.succ()), nf.make("Sort", zero)
    var, prev, first = (nf.make("V", n) for n in range(3))
    app = nf.apply

    def pi(*terms):
        out = terms[-1]
        for d in reversed(terms[:-1]):
            out = nf.make("Pi", d, out)
        return out

    def typed(name, tag, expected):
        key = tuple(name.split("."))
        decl = run.known.get(key)
        require(decl is not None and decl.tag == tag and not decl.params,
                "missing String dependency " + name)
        ty = run.infer(decl.annotation, ())[0]
        require(ty == expected, "String dependency type " + name)
        return decl

    def family(name, suffix, width, expected, rel=False):
        key = tuple(name.split("."))
        info = run.raw.families.get(key)
        require(info is not None, "missing String family")
        spec, ctors = info
        require(spec["numParams"] == int(rel) and not spec["numIndices"]
                and len(spec["all"]) == 1 and not spec["numNested"]
                and not spec["isRec"] and not spec["isK"]
                and spec["isImpredicative"] == rel and spec["hasLargeElim"] != rel
                and spec["hasEta"] != rel and spec["hasProjections"] != rel
                and len(ctors) == 1 and ctors[0].name == key + (suffix,)
                and run.raw.widths[ctors[0].name] == width, "unrecognized String family")
        typed(name, "family", expected)
        return run.constant(key, ())[0]

    seq = run.constant(("List",), (zero,))[0]
    bits = run.constant(("BitVec",), ())[0]
    u32 = family("UInt32", "ofBitVec", 1, small)
    typed("UInt32.ofBitVec", "ctor", pi(app(bits, run.literal(32)[0]), u32))
    char = family("Char", "mk", 2, small)
    typed("UInt32.IsValidChar", "def", pi(u32, prop))
    valid_char = run.constant(("UInt32", "IsValidChar"), ())[0]
    typed("Char.mk", "ctor", pi(u32, app(valid_char, var), char))
    typed("Char.ofNat", "def", pi(nat, char))
    chars = app(seq, char)
    typed("String.utf8EncodeChar", "def", pi(char, app(seq, byte)))
    encoder = typed("List.utf8Encode", "def", pi(chars, payload))
    exprs = run.raw.exprs

    def call(index, name, arity, universes=0):
        args = []
        for _ in range(arity):
            run.budget.tick()
            node = exprs[index]
            require(node[0] == "app", "String encoding application")
            args.append(node[2])
            index = node[1]
        head = exprs[index]
        require(head[:2] == ("const", tuple(name.split(".")))
                and len(head[2]) == universes
                and all(run.raw.levels[i] == ("zero",) for i in head[2]),
                "String encoding head " + name)
        return tuple(reversed(args))

    source = exprs[encoder.value]
    require(source[0] == "lam", "String encoding lambda")
    array, = call(source[2], "ByteArray.mk", 1)
    elem, flat = call(array, "Array.mk", 2, 1)
    domain, target, callback, arg = call(flat, "List.flatMap", 4, 2)
    call(elem, "UInt8", 0)
    call(domain, "Char", 0)
    call(target, "UInt8", 0)
    call(callback, "String.utf8EncodeChar", 0)
    require(exprs[arg] == ("bvar", 0), "String encoding lost its input")
    encoded = app(run.constant(("List", "utf8Encode"), ())[0], var)
    valid = family("ByteArray.IsValidUTF8", "intro", 2, pi(payload, prop), True)
    require(("Eq",) in run.raw.families, "missing equality family")
    eq = run.constant(("Eq",), (zero.succ(),))[0]
    proof = app(app(app(eq, payload), prev), encoded)
    typed("ByteArray.IsValidUTF8.intro", "ctor", pi(payload, chars, proof, app(valid, first)))
    string = family("String", "ofByteArray", 2, small)
    typed("String.ofByteArray", "ctor", pi(payload, app(valid, var), string))
    build = typed("String.ofList", "def", pi(chars, string))
    # Require the checked construction and its dependent witness. Neither
    # the witness nor the computed bytes are substituted for the literal.
    lam = exprs[build.value]
    require(lam[0] == "lam", "String builder lambda")
    body = exprs[lam[2]]
    require(body[0] == "app", "String builder witness")
    pack, witness = exprs[body[1]], exprs[body[2]]
    require(pack[0] == witness[0] == "app"
            and exprs[pack[1]] == ("const", ("String", "ofByteArray"), ())
            and exprs[witness[2]] == ("bvar", 0), "String builder application")
    enc, thm = exprs[pack[2]], exprs[witness[1]]
    require(enc[0] == "app" and exprs[enc[1]] == ("const", ("List", "utf8Encode"), ())
            and exprs[enc[2]] == ("bvar", 0) and thm[0] == "const" and not thm[2],
            "String byte source")
    lemma = run.known.get(thm[1])
    require(lemma is not None and lemma.tag == "thm" and not lemma.params
            and run.infer(lemma.annotation, ())[0] == pi(chars, app(valid, encoded)),
            "String builder proof")
    return string


def literal(run, text):
    info = run.raw.families.get(("String",))
    if info is None or not info[1] or not any(run.raw.widths[c.name] for c in info[1]):
        raise Reject("string literal requires a data-bearing String family")
    require(run.nf.allow_suspension, "string in family validation")
    run.budget.pending_application = True
    string = signature(run)
    if len(text) <= 128 and len(text.encode("utf-8")) <= 256:
        run.budget.saw_short_string = True
        if run.expand_strings:
            return expand(run, text), string
    return run.nf.make("StringLiteral", text), string


def expand(run, text):
    """Build through the checked Char and String constructors.

    Verify scalar payloads and the resulting bytes independently. The
    host codec supplies a cross-check only; the actual term and validity
    witness always come from the checked declaration in this stream.
    """
    from byte_literals import literal as bytes_value
    from families import split
    nf = run.nf

    def unpack(t, name, arity):
        h, args = split(t, nf)
        require(h == ("Rigid", name, ()) and len(args) == arity,
                "unexpected literal constructor")
        return args

    char = run.constant(("Char",), ())[0]
    cast = run.constant(("Char", "ofNat"), ())[0]
    nil = run.constant(("List", "nil"), (run.zero,))[0]
    cons = nf.apply(run.constant(("List", "cons"), (run.zero,))[0], char)
    value = nf.apply(nil, char)
    width, limit = (run.literal(n)[0] for n in (32, 1 << 32))
    for scalar in reversed(text):
        n = run.literal(ord(scalar))[0]
        c = nf.apply(cast, n)
        word, _ = unpack(c, ("Char", "mk"), 2)
        bits, = unpack(word, ("UInt32", "ofBitVec"), 1)
        size, finite = unpack(bits, ("BitVec", "ofFin"), 2)
        bound, code, _ = unpack(finite, ("Fin", "mk"), 3)
        require((size, bound, code) == (width, limit, n), "altered scalar")
        value = nf.apply(nf.apply(cons, c), value)
    builder = run.constant(("String", "ofList"), ())[0]
    result = apply_builder(run, builder, value)
    payload, _ = unpack(result, ("String", "ofByteArray"), 2)
    reference, ty = bytes_value(run, text.encode("utf-8").hex())
    nf._equal_at(payload, reference, ty, ())
    # Record the checked correspondence only in this private pass.
    # This is never populated from raw syntax, names or the host codec alone.
    encoded = text.encode("utf-8")
    require(run.verified_strings.setdefault(result, encoded) == encoded,
            "ambiguous scalar encoding")
    return result


def force_callback(run, node, arg):
    """Replay only an already-checked monomorphic callback at a closed input."""
    decl = run.known.get(node[1])
    require(decl is not None and decl.tag == "def" and not decl.params
            and not node[2] and not run.nf.need[arg], "unknown callback")
    form = run.raw.exprs[decl.value]
    require(form[0] == "lam", "callback lambda")
    return (yield _closed(run, form[2], (arg,)))


def _closed(run, expr, values):
    """Evaluate the checked syntax with a tuple of closed substitutions."""
    from reductions import project
    nf = run.nf
    forms = run.raw.exprs
    run.budget.tick()
    if not run.raw.widths_expr[expr]:
        return (yield run._replay(expr, ()))
    kind, *parts = forms[expr]
    if kind == "bvar":
        require(parts[0] < len(values), "callback scope")
        return values[-1-parts[0]]
    if kind == "letE":
        rhs = yield _closed(run, parts[1], values)
        return (yield _closed(run, parts[2], values + (rhs,)))
    if kind == "proj":
        obj = yield _closed(run, parts[2], values)
        return project(nf, parts[0], parts[1], obj)
    if kind == "app":
        args = []
        while forms[expr][0] == "app":
            run.budget.tick()
            _, expr, x = forms[expr]
            args.append(x)
        fn = yield _closed(run, expr, values)
        while args:
            # Skip a branch only after the checked function itself has
            # reduced to exactly (fun x y => x) or (fun x y => y).
            if len(args) == 2 and nf.nodes[fn][0] == "Lam":
                inner = nf.nodes[nf.nodes[fn][2]]
                if inner[0] == "Lam" and nf.nodes[inner[2]] in (("V", 0), ("V", 1)):
                    return (yield _closed(run, args[nf.nodes[inner[2]][1]], values))
            x = yield _closed(run, args.pop(), values)
            fn = yield nf._apply(fn, x)
        return fn
    unbound = yield run._replay(expr, ())
    return nf.instantiate_many(unbound, values)


def apply_builder(run, builder, value):
    """Replay an already type-checked builder in the guarded literal pass."""
    nf = run.nf
    require(run.expand_strings and not nf.need[builder] and not nf.need[value],
            "expected closed string builder")
    require(nf.literal_pass is None, "nested literal computation")
    nf.literal_pass = run
    try:
        return nf.apply(builder, value)
    finally:
        nf.literal_pass = None


def different_payloads(run, target, inferred):
    """Separate a closed equality from reflexivity by its checked bytes.

    This path runs only in a fresh private conversion attempt. First
    match Eq A x y against Eq A x x or Eq A y y. Then independently
    re-derive the representation interface and decode *both* data
    spines. Neither the source text nor a failed conversion supplies
    evidence of inequality. Proof arguments are not decoded.
    """
    from families import split
    nf = run.nf
    if nf.need[target] or nf.need[inferred]:
        return False
    h, x = split(target, nf)
    g, y = split(inferred, nf)
    if (h != g or h[:2] != ("Rigid", ("Eq",)) or len(x) != 3 or len(y) != 3
            or x[0] != y[0] or x[1] == x[2] or y[1] != y[2] or y[1] not in x[1:]):
        return False
    eq = run.known.get(h[1])
    info = run.raw.families.get(h[1])
    if not info or not eq or eq.tag != "family":
        return False
    spec, ctors = info
    if (len(ctors) != 1 or not spec.get("isK") or spec.get("numParams") != 2
            or spec.get("numIndices") != 1):
        return False
    ty = nf.nodes[x[0]]
    if ty not in (("Rigid", ("String",), ()), ("Rigid", ("ByteArray",), ())):
        return False
    signature(run)
    string = ty[1] == ("String",)
    a = _checked_bytes(run, x[1], string)
    b = _checked_bytes(run, x[2], string)
    return a != b


def _checked_bytes(run, value, string):
    """Recover a byte sequence and check it against the full conversion table."""
    from byte_literals import literal as bytes_value
    from families import split
    nf = run.nf

    def unpack(term, name, arity, levels=()):
        h, args = split(term, nf)
        require(h == ("Rigid", name, levels) and len(args) == arity,
                "incomplete byte constructor spine")
        return args

    if string:
        value, _ = unpack(value, ("String", "ofByteArray"), 2)
    array, = unpack(value, ("ByteArray", "mk"), 1)
    byte, seq = unpack(array, ("Array", "mk"), 2, (run.zero,))
    require(nf.nodes[byte] == ("Rigid", ("UInt8",), ()), "unknown byte element")
    eight, bound, zero = (run.literal(i)[0] for i in (8, 256, 0))
    data = bytearray()
    while True:
        run.budget.tick()
        h, args = split(seq, nf)
        if h == ("Rigid", ("List", "nil"), (run.zero,)) and args == (byte,):
            break
        require(len(data) < 256 and h == ("Rigid", ("List", "cons"), (run.zero,))
                and len(args) == 3 and args[0] == byte, "noncanonical byte list")
        _, item, seq = args
        word, = unpack(item, ("UInt8", "ofBitVec"), 1)
        width, finite = unpack(word, ("BitVec", "ofFin"), 2)
        limit, n, _ = unpack(finite, ("Fin", "mk"), 3)
        require(width == eight and limit == bound, "noncanonical byte bound")
        if n == zero:
            data.append(0)
        else:
            node = nf.nodes[n]
            require(node[:3] == ("NatRun", run.successor, zero)
                    and 0 < node[3] < 256, "incomplete byte numeral")
            data.append(node[3])
    reference, ty = bytes_value(run, data.hex())
    nf._equal_at(value, reference, ty, ())
    return bytes(data)

