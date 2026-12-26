"""Reduction rules for validated structures and primitive recursors."""
from stream import Decline, Reject, require
from families import split


def project(nf, name, index, term):
    """Reduce a constructor projection; keep projections on variables neutral."""
    if nf.nodes[term][0] == "History":
        from folds import project_first
        return project_first(nf, term, name, index)
    head = nf.nodes[nf.heads[term]]
    require(head[0] not in ("History", "Shift"), "unforced numeral fold")
    spec, constructors = nf.raw.families[name]
    if head[0] == "Rigid" and head[1] == constructors[0].name:
        # Recover one argument backwards from the known constructor
        # width. Parameters are to the left of every projected field.
        width = nf.raw.widths[constructors[0].name]
        require(nf.lengths[term] == spec["numParams"] + width, "constructor saturation")
        for _ in range(width - 1 - index):
            nf.budget.tick()
            term = nf.nodes[term][1]
        return nf.nodes[term][2]
    if nf.nodes[term][0] == "Deferred" and nf.allow_suspension and index == 0:
        nf.budget.saw_delayed_projection = True
        if nf.scalar_retry:
            from folds import fixed_projection
            result = fixed_projection(nf, ("Proj", name, index, term))
            if result is not None:
                return result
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
    n = spec["numParams"] + i
    if (n >= 16 and len(args) == spec["numParams"] and not spec["numIndices"]
            and spec["numParams"] + nf.raw.widths[ctors[0].name] > 94):
        # For a previously checked syntactic telescope the field type is
        # the i-th domain in the context of the parameters and earlier
        # fields. Strip the binders before substituting. This avoids
        # rewriting all later fields for every parameter and projection.
        for _ in range(n):
            nf.budget.tick()
            _, current = nf._function(current)
        domain, _ = nf._function(current)
        # Keep every slot, oldest first. An unknown mask (-1) demands
        # all projections. The simultaneous substitution rejects any use
        # of an absent argument, even if interrupted by another reduction.
        needed = nf.support[domain]
        values = list(args)
        for k in range(i):
            if (needed >> (i - 1 - k)) & 1:
                values.append(project(nf, name, k, value))
            else:
                values.append(None)
        return nf.instantiate_many(domain, values)
    for k in range(n):
        _, body = nf._function(current)
        arg = args[k] if k < len(args) else project(nf, name, k-len(args), value)
        current = nf.instantiate(body, arg)
    domain, _ = nf._function(current)
    return domain


def closed_unit(nf, ty):
    """A closed, unparameterized eta record with only unit fields is unit.

    No field value or field projection is inspected. A dependent field
    or a non-record type goes through the ordinary comparison instead.
    Each successful subproblem is shared, even when a large tree of
    projections would have repeated the same components.
    """
    node = nf.nodes[ty]
    if node[0] != "Rigid":
        return False
    info = nf.raw.families.get(node[1])
    if info is None or not info[0]["hasEta"] or info[0]["numParams"]:
        return False
    nf.budget.tick()
    if ty in nf.unit_types:
        return nf.unit_types[ty]
    ctor = info[1][0]
    _, current = nf.constant(ctor.name, node[2])
    for _ in range(nf.raw.widths[ctor.name]):
        field, current = nf._function(current)
        if not closed_unit(nf, field):
            nf.unit_types[ty] = False
            return False
    nf.unit_types[ty] = current == ty
    return nf.unit_types[ty]


def compare_fields(nf, left, right, ty, ctx):
    head, _ = split(ty, nf)
    if head[0] != "Rigid":
        return False
    name = head[1]
    info = nf.raw.families.get(name)
    if info is None or not info[0]["hasEta"]:
        return False
    if closed_unit(nf, ty):
        return True
    spec, ctors = info
    for k in range(nf.raw.widths[ctors[0].name]):
        ty_k = field_type(nf, name, k, left, ty)
        x, y = project(nf, name, k, left), project(nf, name, k, right)
        # Recurse at the field type, which can itself be unit-like.
        # Distinct stuck projections fall through to a conservative decline.
        nf._equal_at(x, y, ty_k, ctx)
    return True


def separates_binder(nf, a, b):
    """Identity vs a captured variable, even under future substitutions.

    The inner binder is rigid and the outer variable cannot acquire this
    dependency by capture-avoiding substitution. Only certify monomorphic
    ground data: neither proof irrelevance nor record eta can identify the
    two results. Variable-vs-variable in an outer scope remains unresolved.
    """
    if a[0] != "Lam" or b[0] != "Lam" or a[1] != b[1]:
        return False
    x, y = nf.nodes[a[2]], nf.nodes[b[2]]
    if not (x[0] == y[0] == "V" and min(x[1], y[1]) == 0 and x[1] != y[1]):
        return False
    domain = nf.nodes[a[1]]
    kind = nf.rigid_types.get(a[1])
    if domain[0] != "Rigid" or domain[2] or kind is None:
        return False
    sort = nf.nodes[kind]
    family = nf.raw.families.get(domain[1])
    if sort[0] != "Sort" or sort[1].may_zero or family is None:
        return False
    spec, ctors = family
    return (not spec["hasEta"] and not spec["isImpredicative"]
            and not spec["numParams"] and not spec["numIndices"]
            and len(ctors) >= 2)


def distinct_data(nf, x, y):
    """Recognize a rigid mismatch that no local substitution can erase."""
    a, b = nf.nodes[x], nf.nodes[y]
    if separates_binder(nf, a, b):
        return True
    if (a[0] != "Rigid" or b[0] != "Rigid" or a[1] == b[1]
            or a[2] or b[2] or x not in nf.rigid_types or y not in nf.rigid_types):
        return False
    first = nf.raw.constructors.get(a[1])
    other = nf.raw.constructors.get(b[1])
    if first is None or other is None or first[0] != other[0]:
        return False
    ty = nf.rigid_types[x]
    if nf.rigid_types[y] != ty or nf.nodes[ty] != ("Rigid", first[0], ()):
        return False
    classifier = nf.rigid_types.get(ty)
    if classifier is None:
        return False
    node = nf.nodes[classifier]
    return node[0] == "Sort" and not node[1].may_zero


def eta_k_minor(nf, term, fresh, ctx):
    """Try iota on a K application exposed by typed function eta.

    The fresh major has a known type in this context. Conversion can
    identify an index with the constructor's index by proof irrelevance
    or structure eta, even where normal node identifiers differ. Never
    use the result outside this comparison or clear a pending guard.
    """
    h = nf.nodes[nf.heads[term]]
    if (h[0] != "Rigid" or h[1] not in nf.raw.recursors
            or h[1] in nf.raw.mutual or nf.nodes[term][0] != "App"
            or nf.nodes[term][2] != fresh):
        return term
    spec, ctors = nf.raw.recursors[h[1]]
    p, n = spec["numParams"], spec["numIndices"]
    if (not spec["isK"] or not spec["hasLargeElim"] or not n
            or len(ctors) != 1 or nf.raw.widths[ctors[0].name] != 0
            or nf.lengths[term] != p + n + 3):
        return term
    _, args = split(term, nf)
    domain = nf._head_type(fresh, ctx)
    family, indices = split(domain, nf)
    if (family != ("Rigid", nf.raw.name(spec["name"]), h[2][1:])
            or indices != args[:p] + args[p+2:-1]):
        return term
    _, annot = nf.constant(ctors[0].name, h[2][1:])
    for arg in args[:p]:
        annot = nf.instantiate(nf._function(annot)[1], arg)
    try:
        nf.equal_types(annot, domain, ctx)
    except Reject:
        return term
    return args[p+1]


def reduce_app(nf, fn, major):
    head, prefix = split(fn, nf)
    if head[0] != "Rigid":
        return None
    if head[1] in nf.raw.quotients:
        from quotients import eliminate
        redex = eliminate(nf, head, prefix, major)
        return None if redex is None else (yield nf._apply(*redex))
    if head[1] not in nf.raw.recursors:
        return None
    if head[1] in nf.raw.mutual:
        from mutual import reduce_group
        return (yield reduce_group(nf, head, prefix, major))
    spec, ctors = nf.raw.recursors[head[1]]
    p, n = spec["numParams"], spec["numIndices"]
    if not spec["hasLargeElim"] or len(prefix) != p + len(ctors) + 1 + n:
        return None
    family = nf.raw.name(spec["name"])
    defer = False
    open_run = None
    if (nf.nodes[major][0] == "NatRun" and head[1] == ("Nat", "rec")
            and family == ("Nat",) and p == n == 0 and len(ctors) == 2
            and [c.name for c in ctors] == [("Nat", "zero"), ("Nat", "succ")]
            and nf.raw.widths[ctors[0].name] == 0 and nf.raw.widths[ctors[1].name] == 1
            and nf.raw.recursive_fields[ctors[1].name] == (0,)
            and ctors[1].name not in nf.raw.function_fields):
        from folds import history, branching
        compact = history(nf, fn, major, prefix[1], prefix[2])
        if compact is not None:
            return compact
        if (nf.allow_suspension and nf.need[fn] == nf.need[major] == 0
                and branching(nf, nf.nodes[major][3], prefix[2])):
            # A closed function-valued fold may be used only reflexively
            # or under a branch that discards it. Retain the entire call.
            return nf.suspend(fn, major)
        # Save only validated, non-indexed Nat successor runs. Closed
        # calls keep their existing suspension policy.
        if nf.need[fn] or nf.need[major]:
            open_run = nf.nodes[major]
        # A complete descent takes at least two traversal frames per
        # successor. Try any nonrecursive branch below before suspending.
        defer = (nf.allow_suspension and nf.nodes[major][3] > 8192
                 and nf.need[fn] == nf.need[major] == 0)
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
            # Ground constructor disjointness and a protected inner
            # binder mismatch survive all later substitutions.
            # In all other cases retain the original uncertainty guard.
            if not any(distinct_data(nf, x, y) for x, y in zip(result[p:], prefix[-n:])):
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
        result = yield nf._apply(result, arg)
    recursive = nf.raw.recursive_fields[ctors[idx].name]
    if not n and len(recursive) == 1:
        branch = nf.nodes[result]
        if branch[0] == "Lam" and nf.need[branch[2]] == 0:
            # This already-typed minor ignores its sole induction hypothesis.
            return branch[2]
        if branch[0] == "Lam" and not (nf.support[branch[2]] & 1):
            # The IH is absent but the branch can still refer to outer
            # binders. Remove its slot and lower all indices above it.
            # The unknown-mask sentinel (-1) never enters this path.
            return (yield nf._edit(branch[2], 0, -1))
        if defer:
            return nf.suspend(fn, major)
        if open_run is not None and 4096 <= open_run[3] <= 65536:
            # Unroll the same equation from the residual tail. This also
            # handles a neutral tail and an open motive. Do not pass a
            # dummy predecessor: the result type may depend on its value.
            _, successor, tail, count = open_run
            value = yield nf._apply(fn, tail)
            step = nf.nodes[prefix[2]]
            invariant = step[0] == "Lam" and not (nf.support[step[2]] & 1)
            for i in range(count):
                nf.budget.tick()
                if invariant:
                    # result has already been lowered through this binder.
                    minor = result
                else:
                    pred = nf.numeral(successor, tail, i)
                    minor = yield nf._apply(prefix[2], pred)
                value = yield nf._apply(minor, value)
            nf.budget.completed_run(count)
            return value
    functional = nf.raw.function_fields.get(ctors[idx].name, {})
    if (n or functional) and recursive:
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
                width = functional.get(j, 0)
                # Function-valued children are visited pointwise. Domains
                # are those of the instantiated constructor field and so
                # refer to the original parameters, fields and arguments.
                domains = []
                target = domain
                for _ in range(width):
                    arg_type, target = nf._function(target)
                    domains.append(arg_type)
                head_j, args = split(target, nf)
                require(head_j[:2] == ("Rigid", family) and len(args) == p + n,
                        "noncanonical recursive domain")
                call = nf.lift(common, width)
                for index in args[p:]:
                    call = yield nf._apply(call, index)
                child = nf.lift(value, width)
                for slot in reversed(range(width)):
                    child = yield nf._apply(child, nf.make("V", slot))
                child = yield nf._apply(call, child)
                for arg_type in reversed(domains):
                    child = nf.make("Lam", arg_type, child)
                result = yield nf._apply(result, child)
            field_ty = nf.instantiate(body, value)
    else:
        for j in recursive:
            child = yield nf._apply(fn, fields[j])
            result = yield nf._apply(result, child)
    return result
