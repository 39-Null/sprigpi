"""Small, checked reductions of closed unary folds.

The optimizer never inspects a user operation's name. It works on a
validated two-constructor inductive and a typed recursor application.
An unrecognized computation is left to ordinary structural recursion.
"""
from families import split
from stream import require


def body(nf, term, arity):
    for _ in range(arity):
        node = nf.nodes[term]
        if node[0] != "Lam":
            return None
        term = node[2]
    return term


def branching(nf, count, step):
    """Estimate the size of a branching fold returning a function.

    Count different calls of the induction hypothesis to arguments that
    depend on the new input. Do not inspect lambda bodies at a different
    binder depth. Calls may share work or be discarded at run time, so
    this estimate is a scheduling hint, never an equality rule.
    """
    if count < nf.node_limit.bit_length() - 1:
        return False
    term = body(nf, step, 3)
    if term is None:
        return False
    stack, seen, inputs = [term], set(), set()
    recursive_consumer = False
    while stack and len(seen) < 512:
        nf.budget.tick()
        x = stack.pop()
        if x in seen or not (nf.support[x] & 2):
            continue
        seen.add(x)
        node = nf.nodes[x]
        if node[0] == "App":
            _, f, arg = node
            if nf.nodes[f] == ("V", 1) and (nf.support[arg] & 3) == 1:
                inputs.add(arg)
            # Calls combined by a neutral operator can share a small DAG.
            # Only defer if another saturated natural recursor consumes
            # a result depending on that same induction hypothesis.
            head = nf.nodes[nf.heads[f]]
            if (head[:2] == ("Rigid", ("Nat", "rec")) and nf.lengths[f] == 3
                    and nf.support[arg] & 2):
                recursive_consumer = True
            if recursive_consumer and len(inputs) > 1:
                return True
            stack.extend((f, arg))
        elif node[0] == "Proj":
            stack.append(node[3])
        elif node[0] == "NatRun":
            stack.append(node[2])
    return False


def countdown(nf, first, update, record):
    """Recognize F (n+1) 0 = z and F (n+1) (m+1) = F n m.

    The step receives first the predecessor, then the whole old record.
    The body must pass exactly that record to the inner case split.
    The zero branch can return any closed term. The successor branch
    must project the old function and apply it to the predecessor.
    This derives a recurrence without assuming an operation's name.
    """
    case = body(nf, update, 1)
    if case is None or nf.nodes[case][0] != "App" or nf.need[first]:
        return None
    head, args = split(case, nf)
    if head[:2] != ("Rigid", ("Nat", "rec")) or len(args) != 5:
        return None
    _, zero, succ, arg, prior = args
    v = nf.make("V", 0)
    if arg != v or prior != nf.make("V", 1):
        return None
    z = _countdown_branches(nf, zero, succ, record, v)
    return None if z is None else ("countdown", first, z)


def _countdown_branches(nf, zero, succ, record, v):
    # Do not erase the predecessor record or its other fields. This
    # checks the shape of the case split, not equality of its operands.
    z, s = body(nf, zero, 1), body(nf, succ, 3)
    if z is None or nf.need[z] or s is None:
        return None
    if nf.nodes[s] != ("App", nf.make("Proj", record, 0, v), nf.make("V", 2)):
        return None
    return z


def explicit_countdown(nf, term):
    """Detect the exposed counterpart of a blocked countdown.

    An ordinary Nat.rec on a variable cannot perform an iota step.
    Require exactly its checked declaration and this familiar shape
    with a closed constructor record and the unmodified predecessor.
    No claim is made about the value of that record's fields.
    """
    if (nf.lengths[term] != 5 or
            nf.nodes[nf.heads[term]][:2] != ("Rigid", ("Nat", "rec"))):
        return False
    group = nf.raw.recursors.get(("Nat", "rec"))
    if group is None or ("Nat", "rec") in nf.raw.mutual:
        return False
    spec, ctors = group
    if (not spec["hasLargeElim"] or spec["isK"] or spec["hasEta"]
            or spec["numIndices"] or spec["numParams"]
            or [c.name for c in ctors] != [("Nat", "zero"), ("Nat", "succ")]
            or nf.raw.widths[ctors[0].name] != 0 or nf.raw.widths[ctors[1].name] != 1
            or nf.raw.recursive_fields[ctors[1].name] != (0,)
            or ctors[1].name in nf.raw.function_fields):
        return False
    _, args = split(term, nf)
    _, zero, succ, arg, prior = args
    if nf.nodes[arg][0] != "V" or nf.need[prior]:
        return False
    head = nf.nodes[nf.heads[prior]]
    owner = nf.raw.constructors.get(head[1]) if head[0] == "Rigid" else None
    if not owner or owner[1] != 0:
        return False
    record, _ = owner
    info, ctors = nf.raw.families[record]
    return (info["hasProjections"] and len(ctors) == 1
            and nf.raw.widths[head[1]] == 2
            and nf.lengths[prior] == info["numParams"] + 2
            and _countdown_branches(nf, zero, succ, record, nf.make("V", 0)) is not None)


def cancel(nf, major, arg, plan):
    """Cancel proven successor pairs. Unknown open tails stay undecided."""
    _, first, z = plan
    _, succ, x, n = nf.nodes[major]
    y, m = arg, 0
    if nf.nodes[arg][:2] == ("NatRun", succ):
        _, _, y, m = nf.nodes[arg]
    zero = ("Rigid", ("Nat", "zero"), ())
    if n > m and nf.nodes[y] == zero:
        return z
    if n <= m and nf.nodes[x] == zero:
        return nf.apply(first, nf.numeral(succ, y, m - n))
    return None


def history(nf, fn, major, seed, step):
    """Find accumulator projection 0 for a fold over a closed numeral.

    A two-field record holds a function and history. If the initial
    function is identity and the new one is post-composition with one
    successor (or predecessor), induction gives a compact function on
    numerals. No claim about the unrequested history is necessary.
    """
    if nf.need[fn]:
        return None
    _, succ, zero, n = nf.nodes[major]
    if n <= 32:
        return None
    closed = nf.nodes[zero] == ("Rigid", ("Nat", "zero"), ())
    first = body(nf, step, 2)
    if first is None:
        return None
    if closed and nf.nodes[first] == ("V", 0):
        # S k r = r for every k. No part of the result depends on k.
        return seed
    init_head, init = split(seed, nf)
    ctor, data = split(first, nf)
    if ctor[0] != "Rigid" or init_head != ctor:
        return None
    owner = nf.raw.constructors.get(ctor[1])
    if not owner or owner[1] != 0:
        return None
    record = owner[0]
    spec, ctors = nf.raw.families[record]
    p = spec["numParams"]
    if (len(ctors) != 1 or not spec["hasProjections"] or
            nf.raw.widths[ctor[1]] != 2 or len(init) != p + 2 or len(data) != p + 2):
        return None
    plan = countdown(nf, init[p], data[p], record)
    if plan is not None:
        return nf.make("History", fn, major, record, plan)
    if not closed:
        return None
    var = nf.make("V", 0)
    if body(nf, init[p], 1) != var:
        return None
    expr = body(nf, data[p], 1)
    if expr is None:
        return None
    # The binders are predecessor, previous record, argument.
    previous = nf.make("Proj", record, 0, nf.make("V", 1))
    call = nf.make("App", previous, var)
    shape = nf.nodes[expr]
    if shape == ("NatRun", succ, call, 1):
        delta = n
    elif shape[0] == "App" and shape[2] == call:
        h, args = split(shape[1], nf)
        # pred = rec _ zero (fun k _ => k), verified syntactically.
        if h[:2] != ("Rigid", ("Nat", "rec")) or len(args) != 3 or args[1] != zero:
            return None
        if body(nf, args[2], 2) != nf.make("V", 1):
            return None
        delta = -n
    else:
        return None
    # Retain the entire principal application for intensional identity.
    # Only the projection proved above is supported on this delayed value.
    return nf.make("History", fn, major, record, delta)


def project_first(nf, term, family, index):
    _, fn, major, record, delta = nf.nodes[term]
    require(family == record and index == 0, "unforced history field")
    return nf.make("Shift", fn, major, delta)


def stuck_countdown(nf, term):
    """Certify one blocked iota step of a compact countdown.

    history() constructs this plan only for a validated Nat.rec step
    whose function has body (Nat.rec motive z s argument) oldRecord.
    With a positive major the projected field therefore exposes a case
    split on its argument. A local variable cannot be a constructor.
    Keep the compact term so substitution can still replay the split.
    """
    node = nf.nodes[term]
    if node[0] != "App" or nf.nodes[node[2]][0] != "V":
        return False
    nf.budget.tick()
    op = nf.nodes[node[1]]
    if op[0] != "Shift" or not isinstance(op[3], tuple) or op[3][0] != "countdown":
        return False
    major = nf.nodes[op[2]]
    return (major[0] == "NatRun" and major[3] > 0 and not nf.need[op[2]]
            and nf.nodes[major[2]] == ("Rigid", ("Nat", "zero"), ()))


def apply_shift(nf, fn, arg):
    _, _, major, delta = nf.nodes[fn]
    _, succ, zero, _ = nf.nodes[major]
    if isinstance(delta, tuple):
        value = cancel(nf, major, arg, delta)
        return nf.make("App", fn, arg) if value is None else value
    if delta > 0:
        return nf.numeral(succ, arg, delta)
    x = nf.nodes[arg]
    if x[:2] == ("NatRun", succ):
        if x[3] + delta >= 0:
            return nf.numeral(succ, x[2], x[3] + delta)
        if x[2] == zero:
            return zero
    if arg == zero:
        return zero
    # Substitution will replay this application. Do not assume that
    # a predecessor of a neutral term must itself be a numeral.
    return nf.make("App", fn, arg)


def expand_projection(nf, term, other=None):
    """Expose just the outer constructor equation of a large delayed fold.

    Only called in a comparison. A syntactic match with the other side
    proves equality. Failure to match has no authority to reject a term.
    """
    node = nf.nodes[term]
    arg = None
    if node[0] == "App":
        _, op, arg = node
        node = nf.nodes[op]
    # The countdown equation is positive evidence only. Try against
    # another compact call or an exposed recursor on the same local.
    countdown_call = False
    skip = 0
    if (node[0] == "Shift" and isinstance(node[3], tuple) and node[3][0] == "countdown"
            and arg is not None and other is not None):
        actual = nf.nodes[arg]
        major = nf.nodes[node[2]]
        tail = arg
        if actual[:2] == ("NatRun", major[1]) and actual[3] < major[3]:
            tail, skip = actual[2], actual[3]
        if (nf.nodes[tail][0] == "V" and not nf.need[node[2]]
                and nf.nodes[major[2]] == ("Rigid", ("Nat", "zero"), ())):
            if nf.lengths[other] == 5 and nf.nodes[nf.heads[other]][:2] == ("Rigid", ("Nat", "rec")):
                countdown_call = nf.nodes[nf.nodes[other][1]][2] == tail
            elif skip and stuck_countdown(nf, other):
                countdown_call = nf.nodes[other][2] == tail
    if node[0] == "Shift" and (countdown_call or (type(node[3]) is int and node[3] < -33)):
        _, fn, major, _ = node
        record = nf.nodes[nf.apply(fn, major)]
        if record[0] != "History":
            return None
        name, field = record[3], 0
    elif node[0] == "Proj" and nf.nodes[node[3]][0] == "Deferred":
        _, name, field, delayed = node
        _, fn, major = nf.nodes[delayed]
    else:
        return None
    if nf.nodes[major][0] != "NatRun" or nf.need[major] or nf.need[fn]:
        return None
    head, args = split(fn, nf)
    if head[:2] != ("Rigid", ("Nat", "rec")) or len(args) != 3:
        return None
    group = nf.raw.recursors.get(head[1])
    if group is None:
        return None
    spec, ctors = group
    if (not spec["hasLargeElim"] or spec["numParams"] or spec["numIndices"]
            or [c.name for c in ctors] != [("Nat", "zero"), ("Nat", "succ")]
            or nf.raw.recursive_fields[ctors[1].name] != (0,)
            or ctors[1].name in nf.raw.function_fields):
        return None
    # Reapply the exact checked step to the predecessor and its induction
    # hypothesis. Both are ordinary kernel terms, including any suspension.
    from reductions import project
    if countdown_call and skip:
        # F_(n+k) (S^k x) = F_n x. Reconstruct the exact shorter
        # history, including the original step, seed and every field.
        # The residual may fall below the compact representation threshold.
        _, succ, zero, count = nf.nodes[major]
        prior = nf.apply(fn, nf.numeral(succ, zero, count - skip))
        return nf.apply(project(nf, name, field, prior), tail)
    _, pred = nf.unapp(major)
    ih = nf.apply(fn, pred)
    if countdown_call:
        result = nf.apply_many(args[2], (pred, ih))
    else:
        result = nf.apply(nf.apply(args[2], pred), ih)
    value = project(nf, name, field, result)
    return value if arg is None else nf.apply(value, arg)


def fixed_projection(nf, node, arg=None):
    """Evaluate a deferred projection only at a certified fixed point.

    With no argument, the first field must start at a numeral and
    evolve by a fixed expression using only that same field. Otherwise
    the first field of the checked record must start at the identity on
    Nat. The step constructs the same record. Its updated function is
    either F_k(G(x)) or G(F_k(x)), with G independent of k and with
    exactly the same argument at every use of F_k in the second shape.
    A repeated interned numeral proves all remaining iterations by
    induction. The suspension guard remains active even on success.
    """
    _, name, field, delayed = node
    _, fn, major = nf.nodes[delayed]
    if (field or not nf.budget.pending_application or (arg is not None and nf.need[arg]) or
            nf.nodes[major][0] != "NatRun" or nf.need[major] or nf.need[fn]):
        return None
    _, succ, zero, count = nf.nodes[major]
    if (count <= 8192 or nf.nodes[zero] != ("Rigid", ("Nat", "zero"), ())
            or nf.nodes[succ] != ("Rigid", ("Nat", "succ"), ())):
        return None

    def numeral(term):
        entry = nf.nodes[term]
        return term == zero or entry[:3] == ("NatRun", succ, zero)

    if arg is not None and not numeral(arg):
        return None
    head, args = split(fn, nf)
    if head[:2] != ("Rigid", ("Nat", "rec")) or len(args) != 3:
        return None
    group = nf.raw.recursors.get(head[1])
    if group is None:
        return None
    spec, ctors = group
    if (not spec["hasLargeElim"] or spec["numParams"] or spec["numIndices"]
            or [c.name for c in ctors] != [("Nat", "zero"), ("Nat", "succ")]
            or nf.raw.widths[ctors[0].name] != 0 or nf.raw.widths[ctors[1].name] != 1
            or nf.raw.recursive_fields[ctors[1].name] != (0,)
            or ctors[1].name in nf.raw.function_fields):
        return None
    shape = body(nf, args[2], 2)
    if shape is None:
        return None
    initial, init = split(args[1], nf)
    ctor, fields = split(shape, nf)
    if (initial != ctor or ctor[0] != "Rigid"
            or nf.raw.constructors.get(ctor[1]) != (name, 0)):
        return None
    spec, ctors = nf.raw.families[name]
    p = spec["numParams"]
    size = nf.raw.widths[ctor[1]]
    if (len(ctors) != 1 or not spec["hasProjections"] or not size or
            len(init) != p + size or len(fields) != p + size):
        return None
    if arg is None:
        # The remaining components of a history can depend on its
        # length. Only the chosen field has to stabilize. Certify that
        # its recurrence does not read the index or any other component.
        if not numeral(init[p]) or nf.need[fields[p]] > 1:
            return None
        outer = pointwise_body(nf, name, fields[p], scalar=True)
        if outer is None:
            return None
        return _fixed_numeral(nf, outer, init[p], numeral, 4)
    seed, update = nf.nodes[init[p]], nf.nodes[fields[p]]
    if (seed[0] != "Lam" or update[:2] != seed[:2]
            or nf.nodes[seed[1]] != ("Rigid", ("Nat",), ())
            or nf.nodes[seed[2]] != ("V", 0)):
        return None
    expr = nf.nodes[update[2]]
    # If G(x) = x, F_(k+1)(x) = F_k(G(x)) = F_k(x).
    if (expr[0] == "App" and nf.need[expr[2]] <= 1
            and nf.nodes[expr[1]] == ("Proj", name, 0, nf.make("V", 1))):
        return arg if nf.instantiate(expr[2], arg) == arg else None

    # Otherwise try F_(k+1)(x) = G(F_k(x)). Only carry the exact numeral.
    outer = pointwise_body(nf, name, update[2])
    if outer is None:
        return None
    return _fixed_numeral(nf, outer, arg, numeral)


def _fixed_numeral(nf, outer, value, numeral, limit=16):
    for _ in range(limit):
        nf.budget.tick()
        nxt = nf.instantiate(outer, value)
        if nxt == value:
            return value
        if not numeral(nxt):
            return None
        value = nxt
    return None


def pointwise_body(nf, name, term, *, scalar=False):
    """Abstract previous.0 (scalar) or previous.0 x (pointwise).

    At inner depth d, x and previous have de Bruijn indices d and d+1.
    The output keeps local binders, replacing that whole application by
    variable d. A reference to any other outside binder aborts extraction,
    even in a type or a branch the computation might discard.
    """
    memo = {}

    def visit(node, depth):
        if nf.need[node] <= depth:
            return node
        if (node, depth) in memo:
            return memo[node, depth]
        nf.budget.tick()
        if depth > 96 or len(memo) >= 8192:
            return None
        tag, *parts = nf.nodes[node]
        if scalar and tag == "Proj" and parts == [name, 0, nf.make("V", depth)]:
            out = parts[2]
        elif (not scalar and tag == "App" and nf.nodes[parts[1]] == ("V", depth)
                and nf.nodes[parts[0]] == ("Proj", name, 0, nf.make("V", depth + 1))):
            out = parts[1]
        else:
            if tag == "App":
                children = ((0, 0), (1, 0))
            elif tag in ("Lam", "Pi"):
                children = ((0, 0), (1, 1))
            elif tag == "Proj":
                children = ((2, 0),)
            elif tag == "NatRun":
                children = ((1, 0),)
            else:
                return None
            for i, offset in children:
                parts[i] = visit(parts[i], depth + offset)
                if parts[i] is None:
                    return None
            out = nf.make(tag, *parts)
        memo[node, depth] = out
        return out

    return visit(term, 0)


def _stride(nf, update, record, number, arg):
    """Recognize a checked constant-stride fold under a second binder.

    For n > 0 its projection satisfies
        F_n(x, h) = 0                                     if x < d
        F_n(x, h) = succ(F_(n-1)(x-d, H(n,x,h)))          otherwise.
    Require enough fuel to end in the zero branch. The resulting value
    then does not depend on h by induction. No property of H is needed:
    both applications have checked types and the seed is never reached.
    """
    nodes = nf.nodes
    _, succ, zero, fuel = number
    if arg == zero:
        x = 0
    elif nodes[arg][:3] == ("NatRun", succ, zero):
        x = nodes[arg][3]
    else:
        return None
    term = body(nf, update, 2)
    if term is None or nf.lengths[term] != 5:
        return None
    nf.budget.tick()
    op, args = split(term, nf)
    if op[0] != "Rigid" or op[1] in nf.raw.mutual or op[1] in nf.raw.quotients:
        return None
    info = nf.raw.recursors.get(op[1])
    if not info:
        return None
    spec, constructors = info
    if (len(constructors) != 2 or spec["numParams"] or spec["numIndices"]
            or not spec["hasLargeElim"] or spec["isK"] or spec["hasEta"]
            or any(nf.raw.widths[c.name] for c in constructors)):
        return None
    _, stop, step, condition, _ = args
    if body(nf, stop, 1) != zero or nodes[condition][0] != "App":
        return None
    _, test, operand = nodes[condition]
    if nodes[operand] != ("V", 1) or nodes[test][0] != "Shift" or nf.need[test]:
        return None
    _, _, threshold, plan = nodes[test]
    if (not isinstance(plan, tuple) or plan[0] != "countdown"
            or nodes[threshold][:3] != ("NatRun", succ, zero)):
        return None
    high = body(nf, plan[1], 1)
    if high is None:
        return None
    if nodes[plan[2]] != ("Rigid", constructors[0].name, ()):
        return None
    if nodes[high] != ("Rigid", constructors[1].name, ()):
        return None
    stride = nodes[threshold][3]
    r = body(nf, step, 1)
    if r is None or nodes[r][:2] != ("NatRun", succ) or nodes[r][3] != 1:
        return None
    rec = nodes[nodes[r][2]]
    if rec[0] != "App" or nodes[rec[1]][0] != "App":
        return None
    _, fn, advance = nodes[rec[1]]
    if (nodes[fn][:3] != ("Proj", record, 0) or nodes[nodes[fn][3]] != ("V", 3)
            or nodes[advance][0] != "App" or nodes[nodes[advance][2]] != ("V", 2)):
        return None
    dec = nodes[nodes[advance][1]]
    if (dec[0] != "Shift" or dec[3] != -stride or nf.need[nodes[advance][1]]
            or nodes[dec[2]] != nodes[threshold]):
        return None
    if stride <= 0:
        return None
    q = x // stride
    if fuel <= q:
        return None
    nf.budget.tick()
    return nf.numeral(succ, zero, q)


def lazy_projection(nf, fn, arg):
    """Delay a checked record-valued Nat fold, force its first field on demand.

    The delayed form is the original application. A projection reduces by
    exactly one successor rule, selecting the constructor's first field.
    No claim is made about any of the remaining fields or the recursion's
    mathematical meaning. Only used during guarded literal elaboration.
    """
    node = nf.nodes[fn]
    projecting = node[0] == "Proj"
    if projecting:
        if node[2] or nf.need[fn] or nf.need[arg]:
            return None
        origin = nf.nodes[node[3]]
        if origin[0] != "App":
            return None
        _, rec, major = origin
    else:
        rec, major = fn, arg
    number = nf.nodes[major]
    if (number[0] != "NatRun" or nf.need[major] or nf.lengths[rec] != 3
            or nf.nodes[number[1]] != ("Rigid", ("Nat", "succ"), ())
            or nf.nodes[number[2]] != ("Rigid", ("Nat", "zero"), ())):
        return None
    root, args = split(rec, nf)
    if root[:2] != ("Rigid", ("Nat", "rec")) or len(args) != 3:
        return None
    info = nf.raw.recursors.get(root[1])
    if info is None or root[1] in nf.raw.mutual:
        return None
    spec, ctors = info
    if (not spec["hasLargeElim"] or spec["numParams"] or spec["numIndices"]
            or [c.name for c in ctors] != [("Nat", "zero"), ("Nat", "succ")]
            or nf.raw.widths[ctors[0].name] or nf.raw.widths[ctors[1].name] != 1
            or nf.raw.recursive_fields[ctors[1].name] != (0,)
            or ctors[1].name in nf.raw.function_fields):
        return None
    branch = body(nf, args[2], 2)
    if branch is None:
        return None
    ctor, fields = split(branch, nf)
    owner = nf.raw.constructors.get(ctor[1]) if ctor[0] == "Rigid" else None
    if owner is None or owner[1] or (projecting and node[1] != owner[0]):
        return None
    record, ctors = nf.raw.families[owner[0]]
    p, width = record["numParams"], nf.raw.widths[ctor[1]]
    if (len(ctors) != 1 or not record["hasProjections"] or not width
            or len(fields) != p + width or body(nf, fields[p], 2) is None):
        return None
    nf.budget.pending_application = True
    if not projecting:
        return nf.make("App", rec, major)
    prev = nf.numeral(number[1], number[2], number[3] - 1)
    ih = args[1] if prev == number[2] else nf.make("App", rec, prev)
    value = _stride(nf, fields[p], owner[0], number, arg)
    if value is not None:
        domain = nf.nodes[nf.nodes[fields[p]][2]][1]
        ty = yield nf._many(domain, 0, (prev, ih, arg))
        return nf.make("Lam", ty, value)
    # Simultaneous substitution into the first field's lambda body.
    return (yield nf._many(nf.nodes[fields[p]][2], 0, (prev, ih, arg)))


def positive_index(run, target, inferred):
    """Certify disagreement of typed Eq Nat indices at declaration scope.

    The inner fold starts at identity. Each step appends one successor.
    Thus H(m)(x) = x+m by induction. The outer accumulator starts at
    a positive numeral. Its update applies H(acc) a positive number of
    times to zero, so its first field stays positive for every numeral.
    No numeral representing the result is constructed. Never use this
    as an equality, as a rewrite, or for a failure inside conversion.
    """
    nf, raw, b = run.nf, run.raw, run.budget
    guards = b.delays
    if (not guards or b.pending_k or b.abstracted or nf.proof_step or nf.active_beta
            or nf.need[target] or nf.need[inferred] or run.keep_maps or run.keep_data
            or run.expand_strings or not run.numerals or nf.lengths[target] != 3
            or nf.lengths[inferred] != 3):
        return False
    one = run.zero.succ()
    nat, zero, succ = run.nat_type, run.numerals[0], run.successor
    rec = ("Nat", "rec")
    eq = ("Eq",)
    if (nf.nodes[nat] != ("Rigid", ("Nat",), ())
            or nf.nodes[zero] != ("Rigid", ("Nat", "zero"), ())
            or nf.nodes[succ] != ("Rigid", ("Nat", "succ"), ())
            or not b.pending_application or len(guards) > 2
            or rec not in raw.recursors or rec in raw.mutual or eq not in raw.families):
        return False
    h, x = split(target, nf)
    g, y = split(inferred, nf)
    if (h != g or h != ("Rigid", eq, (one,)) or len(x) != 3 or x[0] != nat
            or tuple(y) != (nat, zero, zero) or (x[1] == zero) == (x[2] == zero)):
        return False
    proj = nf.nodes[x[2] if x[1] == zero else x[1]]
    if proj[0] != "Proj" or proj[2] != 0:
        return False
    _, pair, _, delayed = proj
    term = nf.nodes[delayed]
    if term[0] != "Deferred" or guards[-1] != (nf.arena, delayed):
        return False
    _, outer, major = term
    n = nf.nodes[major]
    if n[:3] != ("NatRun", succ, zero) or n[3] <= 0:
        return False
    spec, ctors = raw.recursors[rec]
    if (raw.families.get(("Nat",)) != (spec, ctors) or not spec["hasLargeElim"]
            or spec["numParams"] or spec["numIndices"] or spec["numNested"]
            or spec["hasEta"] or spec["isK"] or not spec["isRec"]
            or [c.name for c in ctors] != [("Nat", "zero"), ("Nat", "succ")]
            or raw.constructors.get(ctors[0].name) != (("Nat",), 0)
            or raw.constructors.get(ctors[1].name) != (("Nat",), 1)
            or raw.widths[ctors[0].name] or raw.widths[ctors[1].name] != 1
            or raw.recursive_fields[ctors[1].name] != (0,)
            or ctors[1].name in raw.function_fields):
        return False
    fam, ctors = raw.families[eq]
    if (len(ctors) != 1 or not fam["isK"] or fam["numParams"] != 2
            or fam["numIndices"] != 1 or fam["numNested"] or fam["isRec"]):
        return False
    # Eq : (A : Type) -> A -> A -> Prop. Its data arguments cannot be
    # erased by proof irrelevance. Require the exact family signature.
    if pair not in raw.families:
        return False
    info, constructors = raw.families[pair]
    if (not info["hasProjections"] or info["numParams"] != 2
            or info["numIndices"] or info["numNested"] or info["isRec"]
            or len(constructors) != 1 or len(info["levelParams"]) != 2):
        return False
    mk = constructors[0].name
    if (raw.widths[mk] != 2 or raw.constructors.get(mk) != (pair, 0)
            or len(constructors[0].params) != 2):
        return False
    make = nf.make
    v, w, a, d = (make("V", j) for j in range(4))
    universe, prop = make("Sort", one), make("Sort", run.zero)
    def pi(dom, cod):
        return make("Pi", dom, cod)
    def app(fn, arg):
        return make("App", fn, arg)
    def lam(dom, cod):
        return make("Lam", dom, cod)
    if nf.constant(eq, (one,))[1] != pi(universe, pi(v, pi(w, prop))):
        return False
    record, kind = nf.constant(pair, (one, one))
    ctor, ctor_ty = nf.constant(mk, (one, one))
    if (kind != pi(universe, pi(universe, universe))
            or ctor_ty != pi(universe, pi(universe, pi(w, pi(w, app(app(record,d),a)))))):
        return False
    rec1 = ("Rigid", rec, (one,))
    rec2 = ("Rigid", rec, (one.succ(),))

    def components(fn, field):
        # Check both constructors, the motive and its *entire* dependent
        # history type. The unused field can never feed the accumulator.
        head, args = split(fn, nf)
        if nf.need[fn] or head != rec1 or len(args) != 3:
            return None
        motive, seed, step = args
        initial, xs = split(seed, nf)
        branch = body(nf, step, 2)
        if branch is None:
            return None
        updated, ys = split(branch, nf)
        if (initial != nf.nodes[ctor] or updated != initial
                or len(xs) != 4 or len(ys) != 4 or xs[0] != field or ys[0] != field
                or ys[3] != v):
            return None
        hist = lam(nat, lam(universe, app(app(record,field), v)))
        op = app(app(app(make(*rec2),lam(nat,universe)),xs[1]), hist)
        motive_body = app(app(record,field), app(op,v))
        if (motive != lam(nat, motive_body)
                or step != lam(nat, lam(motive_body, branch))
                or ys[1] != app(app(record,field), app(op,w))):
            return None
        return xs[2], ys[2], op

    found = components(outer, nat)
    if found is None:
        return False
    start, update, history_op = found
    if nf.nodes[start][:3] != ("NatRun", succ, zero) or nf.nodes[start][3] <= 0:
        return False
    if len(guards) == 2:
        # A large dependent record also suspends its history type at n-1.
        # It is the only extra suspension that can be justified here.
        who, prior = guards[0]
        if (who != nf.arena or n[3] <= 1 or nf.nodes[prior] !=
                ("Deferred", history_op, nf.numeral(succ,zero,n[3]-1))):
            return False
    op = None
    for _ in range(64):
        b.tick()
        item = nf.nodes[update]
        if item[0] != "App" or (op is not None and item[1] != op):
            return False
        _, op, update = item
        if update == zero:
            break
    if update != zero or nf.nodes[op][:3] != ("Proj",pair,0):
        return False
    call = nf.nodes[nf.nodes[op][3]]
    if call[0] != "App" or call[2] != make("Proj",pair,0,v):
        return False
    found = components(call[1], pi(nat,nat))
    if found is None:
        return False
    identity, advance, _ = found
    step = make("NatRun", succ, app(make("Proj",pair,0,w),v), 1)
    return (identity == lam(nat,v) and advance == lam(nat,step)
            and b.delays == guards and not b.pending_k and not b.abstracted)
