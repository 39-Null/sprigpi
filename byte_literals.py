"""Checked byte literals, including the complete finite conversion domain."""
from families import split
from stream import Decline, Reject, require


# Family name, parameters, indices, recursive flag, constructors and widths.
_SCHEMA = (
    (("Nat",), 0, 0, True, (("zero", 0), ("succ", 1))),
    (("Nat", "le"), 1, 1, True, (("refl", 0), ("step", 2))),
    (("List",), 1, 0, True, (("nil", 0), ("cons", 2))),
    (("Array",), 1, 0, False, (("mk", 1),)),
    (("Fin",), 1, 0, False, (("mk", 2),)),
    (("BitVec",), 1, 0, False, (("ofFin", 1),)),
    (("UInt8",), 0, 0, False, (("ofBitVec", 1),)),
    (("ByteArray",), 0, 0, False, (("mk", 1),)),
)


def schema(run):
    for name, params, indices, recursive, expected in _SCHEMA:
        info = run.raw.families.get(name)
        require(info is not None, "missing byte literal family")
        spec, ctors = info
        rel = name == ("Nat", "le")
        require(spec["numParams"] == params and spec["numIndices"] == indices
                and len(spec["all"]) == 1 and not spec["numNested"]
                and len(spec["levelParams"]) == int(name in (("List",), ("Array",)))
                and spec["isRec"] == recursive and not spec["isK"]
                and spec["isImpredicative"] == rel and spec["hasLargeElim"] != rel
                and spec["hasEta"] != recursive and spec["hasProjections"] != recursive
                and len(ctors) == len(expected)
                and all(c.name == name + (suffix,) and run.raw.widths[c.name] == width
                        for c, (suffix, width) in zip(ctors, expected)),
                "unsupported byte literal representation")
    for name in (("Nat", "pow"), ("BitVec", "ofNat"), ("UInt8", "ofNat")):
        decl = run.known.get(name)
        require(decl is not None and decl.tag == "def" and not decl.params,
                "missing byte conversion dependency")


def dependencies(run):
    """Reconstruct the dependent fields rather than merely checking arity."""
    nf = run.nf
    zero = run.zero
    small, prop = nf.make("Sort", zero.succ()), nf.make("Sort", zero)
    var, prev, first = (nf.make("V", i) for i in range(3))
    app = nf.apply

    def pi(*terms):
        out = terms[-1]
        for d in reversed(terms[:-1]):
            out = nf.make("Pi", d, out)
        return out

    def typed(name, expected, levels=()):
        value, actual = run.constant(tuple(name.split(".")), levels)
        require(actual == expected, "unexpected type of " + name)
        return value

    nat = typed("Nat", small)
    typed("Nat.zero", nat)
    succ = typed("Nat.succ", pi(nat, nat))
    le = typed("Nat.le", pi(nat, nat, prop))
    typed("Nat.le.refl", pi(nat, app(app(le, var), var)))
    typed("Nat.le.step", pi(nat, nat, app(app(le, prev), var), app(app(le, first), app(succ, prev))))
    fin = typed("Fin", pi(nat, small))
    # Under n and i the last field must prove succ i <= n. In
    # particular a payload or arbitrary proposition is not admissible.
    proof = app(app(le, app(succ, var)), prev)
    typed("Fin.mk", pi(nat, nat, proof, app(fin, first)))
    word = typed("BitVec", pi(nat, small))
    power = typed("Nat.pow", pi(nat, nat, nat))
    two, eight, bound = (run.literal(n)[0] for n in (2, 8, 256))
    width = app(app(power, two), var)
    require(nf.need[width] == 1 and nf.instantiate(width, eight) == bound, "byte width bound")
    typed("BitVec.ofFin", pi(nat, app(fin, width), app(word, prev)))
    typed("BitVec.ofNat", pi(nat, nat, app(word, prev)))
    byte = typed("UInt8", small)
    typed("UInt8.ofBitVec", pi(app(word, eight), byte))
    payload = typed("ByteArray", small)
    seq = typed("List", pi(small, small), (zero,))
    arr = typed("Array", pi(small, small), (zero,))
    nil = typed("List.nil", pi(small, app(seq, var)), (zero,))
    cons = typed("List.cons", pi(small, var, app(seq, prev), app(seq, first)), (zero,))
    wrap = typed("Array.mk", pi(small, app(seq, var), app(arr, prev)), (zero,))
    pack = typed("ByteArray.mk", pi(app(arr, byte), payload))
    return (byte, nat, eight, bound), (app(nil, byte), app(cons, byte), app(wrap, byte), pack, payload)


def conversion(run, byte, nat, eight, bound):
    nf = run.nf
    exprs = run.raw.exprs
    of_nat = ("UInt8", "ofNat")
    annotation = run.known[of_nat]
    lam = exprs[annotation.value]
    require(lam[0] == "lam", "byte conversion is not a lambda")
    call = exprs[lam[2]]
    require(call[0] == "app" and exprs[call[1]] ==
            ("const", ("UInt8", "ofBitVec"), ()), "byte wrapper")
    cast = exprs[call[2]]
    require(cast[0] == "app" and exprs[cast[2]] == ("bvar", 0), "byte argument")
    inner = exprs[cast[1]]
    require(inner[0] == "app" and exprs[inner[1]] ==
            ("const", ("BitVec", "ofNat"), ()), "byte cast")
    require(run.infer(inner[2], ())[0] == eight, "byte width")
    # Inspect the declared type and domain without evaluating an open
    # width-specialized cast. The checked syntax above ensures the exact
    # beta-redex we will evaluate below, including the sole use of x.
    ty = run.infer(annotation.annotation, ())[0]
    require(run.infer(lam[1], ())[0] == nat, "byte conversion domain")
    outer = run.constant(("UInt8", "ofBitVec"), ())[0]
    cast_fn = run.constant(("BitVec", "ofNat"), ())[0]
    require(ty == nf.make("Pi", nat, byte), "byte conversion type")

    def unpack(obj, name, width):
        head, args = split(obj, nf)
        require(head == ("Rigid", name, ()) and len(args) == width,
                "noncanonical byte conversion")
        return args

    # Validate every input, even for empty or entirely unobserved literals.
    # Keep the actual checked constructor values including the original
    # bound proofs. A failure never publishes a partially built table.
    values = []
    for i in range(256):
        n = run.literal(i)[0]
        item = nf.apply(outer, nf.apply_many(cast_fn, (eight, n)))
        word, = unpack(item, ("UInt8", "ofBitVec"), 1)
        bits, finite = unpack(word, ("BitVec", "ofFin"), 2)
        limit, actual, _ = unpack(finite, ("Fin", "mk"), 3)
        require(bits == eight and limit == bound and actual == n,
                "unexpected byte payload")
        values.append(item)
    return tuple(values)


def checked_table(run, forms):
    """Evaluate in a private arena and export only fully forced data.

    Open terms inside a branch discarded by a later beta/iota reduction
    may contain delayed computations. No caches from that arena may
    survive. Export a closed graph of rigid constants, numeral runs and
    applications only. Resolve every rigid constant in the receiving pass
    so its type is checked and no private identifier can escape.
    """
    if not run.nf.allow_suspension:
        return conversion(run, *forms)
    budget = run.budget
    old = budget.pending_application
    scratch = type(run)(run.raw, run.known, budget, run.zero)
    scratch.nf.allow_suspension = True
    try:
        byte = scratch.constant(("UInt8",), ())[0]
        nat = scratch.constant(("Nat",), ())[0]
        eight, bound = (scratch.literal(n)[0] for n in (8, 256))
        table = conversion(scratch, byte, nat, eight, bound)
        source = scratch.nf.nodes
        # Verify the entire reachable graph before leaving the private
        # scope. A successful conversion alone does not suffice.
        seen = set()
        stack = list(table)
        while stack:
            budget.tick()
            key = stack.pop()
            if key not in seen:
                seen.add(key)
                tag, *parts = source[key]
                if tag in ("App", "NatRun"):
                    stack.extend(parts[:2])
                else:
                    require(tag == "Rigid", "incomplete byte graph")
        budget.pending_application = old
        run.nf.proof_step |= scratch.nf.proof_step
    finally:
        budget.peak_nodes = max(budget.peak_nodes, len(scratch.nf.nodes))
        scratch.nf.constant = None
    exported = {}
    for key in sorted(seen):
        tag, *parts = source[key]
        if tag == "Rigid":
            dest = run.constant(*parts)[0]
        elif tag == "NatRun":
            dest = run.nf.numeral(exported[parts[0]], exported[parts[1]], parts[2])
        else:
            dest = run.nf.apply(exported[parts[0]], exported[parts[1]])
        exported[key] = dest
    return tuple(exported[key] for key in table)


def literal(run, digits):
    require(len(digits) <= 512, "byte literal expansion budget")
    if run.byte_encoding is None:
        try:
            schema(run)
            forms, containers = dependencies(run)
            table = checked_table(run, forms)
        except Reject as exc:
            raise Decline("unverified byte conversion") from exc
        run.byte_encoding = (containers, table)
    (result, cons, wrap, pack, payload), table = run.byte_encoding
    app = run.nf.apply
    for i in reversed(bytes.fromhex(digits)):
        result = app(app(cons, table[i]), result)
    return app(pack, app(wrap, result)), payload
