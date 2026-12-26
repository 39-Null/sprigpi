"""Exact quotient-free evaluation of a restricted composition of Nat folds.

No user-defined operation names are consulted. The producer and consumer
are certified independently, on the checked normal forms. No reduction
here clears a deferred-application guard or establishes inequality.
"""
from families import split
from folds import body


def _record(nf, fn, name):
    """Project the first field of a record-valued Nat fold by its equations."""
    if nf.need[fn] or nf.lengths[fn] != 3:
        return None
    head, args = split(fn, nf)
    if head[:2] != ("Rigid", ("Nat", "rec")):
        return None
    term = body(nf, args[2], 2)
    if term is None:
        return None
    ctor, fields = split(term, nf)
    initial, seeds = split(args[1], nf)
    if (ctor != initial or ctor[0] != "Rigid"
            or nf.raw.constructors.get(ctor[1]) != (name, 0)):
        return None
    info, ctors = nf.raw.families[name]
    p = info["numParams"]
    size = nf.raw.widths[ctor[1]]
    if (not info["hasProjections"] or len(ctors) != 1 or size < 1
            or len(fields) != p + size or len(seeds) != p + size):
        return None
    return seeds[p], fields[p]


def _power(nf, fn, name, succ, zero):
    # A starts at a positive numeral. Its step applies a fixed H(A)
    # repeatedly to zero. Verify H(0,x)=x and H(i+1,x)=S(H(i,x)).
    fields = _record(nf, fn, name)
    if fields is None:
        return None
    start, update = fields
    if nf.nodes[start][:3] != ("NatRun", succ, zero):
        return None
    op = None
    for times in range(1, 65):
        nf.budget.tick()
        item = nf.nodes[update]
        if item[0] != "App" or (op is not None and item[1] != op):
            return None
        _, op, update = item
        if update == zero:
            break
    if update != zero or times < 2 or nf.nodes[op][:3] != ("Proj", name, 0):
        return None
    call = nf.nodes[nf.nodes[op][3]]
    x, y = nf.make("V", 0), nf.make("V", 1)
    if call[0] != "App" or call[2] != nf.make("Proj", name, 0, x):
        return None
    add = _record(nf, call[1], name)
    if add is None or body(nf, add[0], 1) != x:
        return None
    step = body(nf, add[1], 1)
    if step is None or nf.nodes[step] != (
            "NatRun", succ, nf.make("App", nf.make("Proj", name, 0, y), x), 1):
        return None
    return nf.nodes[start][3], times


def _expose(nf, step, name):
    # Replace a *closed* auxiliary fold prefix by a fresh neutral. Leave
    # one slot for the future residual x, above the predecessor and IH.
    # Replay the replacement backwards as an exact capture check.
    seen = {}
    prefix = None

    def walk(t, depth):
        nonlocal prefix
        nf.budget.tick()
        if (t, depth) in seen:
            return seen[t, depth]
        if depth > 48 or len(seen) >= 2048:
            return None
        item = nf.nodes[t]
        k = item[0]
        if k in ("V", "Rigid", "Sort"):
            out = t
        elif k in ("App", "Lam", "Pi"):
            a = walk(item[1], depth)
            if a is None:
                return None
            b = walk(item[2], depth + (k != "App"))
            if b is None:
                return None
            out = nf.make(k, a, b)
        elif k == "NatRun":
            base = walk(item[2], depth)
            if base is None:
                return None
            out = nf.make(k, item[1], base, item[3])
        elif k == "Proj":
            call = nf.nodes[item[3]]
            if (item[1:3] == (name, 0) and call[0] == "App"
                    and nf.nodes[call[2]][0] == "V" and not nf.need[call[1]]
                    and nf.lengths[call[1]] == 3
                    and nf.nodes[nf.heads[call[1]]][:2] == ("Rigid", ("Nat", "rec"))):
                if prefix is not None and prefix != call[1]:
                    return None
                prefix = call[1]
                obj = nf.make("App", nf.make("V", depth + 3), call[2])
            else:
                obj = walk(item[3], depth)
                if obj is None:
                    return None
            out = nf.make(k, item[1], item[2], obj)
        else:
            return None
        seen[t, depth] = out
        return out

    result = walk(step, 0)
    if (result is None or prefix is None or nf.support[result] != 0b1010
            or nf.edit(result, 3, -1, prefix) != step):
        return None
    return result, prefix


def _period(nf, prefix, name, succ, zero):
    """Prove R(f,m,h) = m mod p for all numerals f>m and any h.

    R denotes the first field of the auxiliary fold applied to m and h.
    In its successor case, check all constant leaves below p, then one
    OPEN equation R(i+1, S^p x, h) = R(i, x, h'). The latter decreases
    both fuel and argument, preserving f>m. No seed case is reachable.
    """
    fields = _record(nf, prefix, name)
    if fields is None:
        return None
    term = body(nf, fields[1], 2)
    if term is None:
        return None
    h, x, ih, i = (nf.make("V", j) for j in range(4))
    first = nf.make("Proj", name, 0, ih)
    for p in range(17):
        nf.budget.tick()
        small = nf.numeral(succ, zero, p)
        value = nf.instantiate_many(term, (i, ih, small, h))
        if value == small:
            continue
        if not p:
            return None
        result = nf.instantiate_many(term, (i, ih, nf.numeral(succ, x, p), h))
        if nf.lengths[result] == 2 and nf.heads[result] == first:
            if nf.nodes[nf.nodes[result][1]][2] == x:
                return p
        return None
    return None


def reduce_periodic(nf, fn, major):
    proj = nf.nodes[major]
    if (proj[0] != "Proj" or proj[2] or nf.need[fn] or nf.need[major]
            or nf.nodes[proj[3]][0] != "Deferred" or not nf.allow_suspension
            or not nf.budget.pending_application or nf.budget.pending_k
            or nf.budget.abstracted or nf.proof_step or nf.literal_pass is not None):
        return None
    _, producer, index = nf.nodes[proj[3]]
    n = nf.nodes[index]
    if (n[0] != "NatRun" or n[3] <= 8192 or nf.need[index]
            or nf.nodes[n[1]] != ("Rigid", ("Nat", "succ"), ())
            or nf.nodes[n[2]] != ("Rigid", ("Nat", "zero"), ())):
        return None
    rec = ("Nat", "rec")
    if rec not in nf.raw.recursors or rec in nf.raw.mutual:
        return None
    spec, ctors = nf.raw.recursors[rec]
    if (nf.raw.families.get(("Nat",)) != (spec, ctors) or not spec["hasLargeElim"]
            or spec["numParams"] or spec["numIndices"] or spec["numNested"]
            or not spec["isRec"] or spec["isK"] or spec["hasEta"]
            or [c.name for c in ctors] != [("Nat", "zero"), ("Nat", "succ")]
            or nf.raw.widths[ctors[0].name] or nf.raw.widths[ctors[1].name] != 1
            or nf.raw.recursive_fields[ctors[1].name] != (0,)
            or ctors[1].name in nf.raw.function_fields):
        return None
    head, args = split(fn, nf)
    if head[:2] != ("Rigid", rec) or len(args) != 3:
        return None
    step = body(nf, args[2], 2)
    if step is None or nf.support[step] != 0b10:
        return None
    _, succ, zero, count = n
    name = proj[1]
    power = _power(nf, producer, name, succ, zero)
    if power is None:
        return None
    start, multiplier = power
    exposed = _expose(nf, step, name)
    if exposed is None:
        return None
    lifted, prefix = exposed
    p = _period(nf, prefix, name, succ, zero)
    if p is None:
        return None
    # For every x, certify C(S^(2p) x) = R(S^(2p-1) x, x, h).
    # The producer yields start * multiplier^count >= 2^8192 > 2p.
    # Thus the certified branch is always taken, and x mod p = C mod p
    # where C's input differs from x by 2p.
    x, op = nf.make("V", 0), nf.make("V", 1)
    fuel = nf.numeral(succ, x, 2*p - 1)
    value = nf.instantiate_many(lifted, (fuel, None))
    expected = nf.make("Proj", name, 0, nf.make("App", op, fuel))
    if (nf.lengths[value] != 2 or nf.heads[value] != expected
            or nf.nodes[nf.nodes[value][1]][2] != x):
        return None
    return nf.numeral(succ, zero, (start * pow(multiplier, count, p)) % p)
