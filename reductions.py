"""Reduction rules for validated structures and primitive recursors."""
from stream import Decline, Reject, require
from families import split


def project(nf, name, index, term):
    """Reduce a constructor projection; keep projections on variables neutral."""
    head, args = split(term, nf)
    spec, constructors = nf.raw.families[name]
    if head[0] == "Rigid" and head[1] == constructors[0].name:
        return args[spec["numParams"] + index]
    return nf.make("Proj", name, index, term)


def field_type(nf, name, i, value, ty):
    head, args = split(ty, nf)
    if head[:2] != ("Rigid", name):
        raise Reject("projection family mismatch")
    info = nf.raw.families.get(name)
    if info is None or not info[0]["hasProjections"]:
        raise Reject("family does not support projections")
    spec, ctors = info
    if i >= nf.raw.widths[ctors[0].name]:
        raise Reject("invalid projection index")
    _, current = nf.constant(ctors[0].name, head[2])
    for k in range(spec["numParams"] + i):
        _, body = nf._function(current)
        arg = args[k] if k < len(args) else project(nf, name, k-len(args), value)
        current = nf.instantiate(body, arg)
    domain, _ = nf._function(current)
    return domain


def compare_fields(nf, left, right, ty, ctx):
    head, _ = split(ty, nf)
    if head[0] != "Rigid":
        return False
    name = head[1]
    info = nf.raw.families.get(name)
    if info is None or not info[0]["hasEta"]:
        return False
    spec, ctors = info
    for k in range(nf.raw.widths[ctors[0].name]):
        ty_k = field_type(nf, name, k, left, ty)
        x, y = project(nf, name, k, left), project(nf, name, k, right)
        # Recurse at the field type, which can itself be unit-like.
        # Distinct stuck projections fall through to a conservative decline.
        nf._equal_at(x, y, ty_k, ctx)
    return True


def reduce_app(nf, fn, major):
    head, prefix = split(fn, nf)
    if head[0] != "Rigid" or head[1] not in nf.raw.recursors:
        return None
    spec, ctors = nf.raw.recursors[head[1]]
    p, n = spec["numParams"], spec["numIndices"]
    if not spec["hasLargeElim"] or len(prefix) != p + len(ctors) + 1 + n:
        return None
    family = nf.raw.name(spec["name"])
    h, data = split(major, nf)
    owner = nf.raw.constructors.get(h[1]) if h[0] == "Rigid" else None
    if owner and owner[0] == family:
        idx, fields = owner[1], data[p:]
    elif spec["isK"] and not n:
        idx, fields = 0, []
    elif spec["isK"] and n:
        # Flags and arities guarantee a unique nullary reflexive constructor.
        _, annot = nf.constant(ctors[0].name, head[2][1:])
        for arg in prefix[:p]:
            annot = nf.instantiate(nf._function(annot)[1], arg)
        _, result = split(annot, nf)
        if result[p:] != prefix[-n:]:
            # The indices may coincide after substituting an open variable.
            # Leave the redex intact. Normal.edit replays applications after
            # substitution. A later failed conversion cannot establish falsity.
            nf.budget.pending_k = True
            return None
        idx, fields = 0, []
    elif spec["hasEta"]:
        idx = 0
        fields = [project(nf, family, j, major) for j in range(nf.raw.widths[ctors[0].name])]
    else:
        return None
    require(len(fields) == nf.raw.widths[ctors[idx].name], "incomplete constructor")
    result = prefix[p+1+idx]
    for arg in fields:
        result = nf.apply(result, arg)
    recursive = nf.raw.recursive_fields[ctors[idx].name]
    if n and recursive:
        # Rebuild the recursive call at the field's indices. Reusing the
        # parent's indices would be wrong for e.g. a tail at length n-1.
        _, field_ty = nf.constant(ctors[idx].name, h[2])
        for parameter in data[:p]:
            field_ty = nf.instantiate(nf._function(field_ty)[1], parameter)
        common = fn
        for _ in range(n):
            require(nf.nodes[common][0] == "App", "missing major indices")
            common = nf.nodes[common][1]
        for j, value in enumerate(fields):
            domain, body = nf._function(field_ty)
            if j in recursive:
                head_j, args = split(domain, nf)
                require(head_j[:2] == ("Rigid", family) and len(args) == p + n,
                        "noncanonical recursive domain")
                call = common
                for index in args[p:]:
                    call = nf.apply(call, index)
                result = nf.apply(result, nf.apply(call, value))
            field_ty = nf.instantiate(body, value)
    else:
        for j in recursive:
            result = nf.apply(result, nf.apply(fn, fields[j]))
    return result
