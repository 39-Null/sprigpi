"""Validation of ordinary single families, before adding any constants to the signature."""
from levels import simultaneous
from stream import Declaration, Decline, Reject, fields, array, natural, ref, require


def valid(cond, why):
    if not cond:
        raise Reject(why)


def keys(record, names):
    require(isinstance(record, dict) and set(names.split()) <= set(record), "incomplete family record")


def sig(reader, item, tag):
    keys(item, "name levelParams type isUnsafe")
    require(item["isUnsafe"] is False, "unsafe family")
    args = tuple(map(reader.name, array(item["levelParams"])))
    require(len(args) <= 8 and all(args), "family universe limit")
    valid(len(set(args)) == len(args), "duplicate family universe parameter")
    name = reader.name(item["name"])
    # Permit the root Name as the principal family. Its generated
    # recursor is then the one-component Name ("rec",).
    require(name or tag == "family", "anonymous family member")
    return Declaration(tag, name, args, ref(reader.exprs, item["type"]), None)


def split(node, nf):
    # Only complete spines are published. Arity and cache length are
    # bounded so long chains cannot build a quadratic live table.
    if node in nf.split_cache:
        nf.budget.tick()
        return nf.split_cache[node]
    original = node
    args = []
    while nf.nodes[node][0] in ("App", "NatRun", "CtorRun"):
        nf.budget.tick()
        node, arg = nf.unapp(node)
        args.append(arg)
    require(nf.nodes[node][0] not in ("History", "Shift"), "unforced numeral fold")
    result = nf.nodes[node], tuple(reversed(args))
    if 3 <= len(args) <= 16 and len(nf.split_cache) < 4096:
        nf.split_cache[original] = result
    return result


def telescope(run, term, size, env):
    """Check independent domains in their actual dependent contexts."""
    require(size <= run.context_limit, "telescope budget")
    ctx, sorts = (), []
    for _ in range(size):
        item = run.raw.exprs[term]
        if item[0] != "forallE":
            val, _ = run.infer(term, env, ctx)
            if run.nf.nodes[val][0] != "Pi":
                raise Reject("short telescope")
            raise Decline("computed telescope")
        ty, typ = run.infer(item[1], env, ctx)
        sorts.append(run.nf.sort(typ))
        ctx += ((ty, None),)
        term = item[2]
    val, ty = run.infer(term, env, ctx)
    run.nf.sort(ty)
    return val, ctx, sorts


def occurs(nf, term, name):
    todo, seen = [term], set()
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        nf.budget.tick()
        node = nf.nodes[i]
        if node[0] == "Rigid" and node[1] == name:
            return True
        if node[0] in {"Lam", "Pi", "App"}:
            todo.extend(node[1:])
        if node[0] in ("History", "Shift", "Deferred"):
            todo.extend(node[1:3])
        if node[0] in ("NatRun", "CtorRun"):
            todo.extend(node[1:3])
        if node[0] == "Proj":
            todo.append(node[-1])
    return False


def check_target(run, expr, family, levels, p, n, count, context):
    nf = run.nf
    h, args = split(expr, nf)
    if h[0] == "Pi":
        raise Decline("computed constructor fields")
    valid(h[:2] == ("Rigid", family), "wrong family in constructor result")
    valid(h[2] == levels, "wrong universes in constructor result")
    valid(len(args) == p + n, "wrong family arity")
    for i, arg in enumerate(args[:p]):
        if nf.nodes[arg] != ("V", count - 1 - i):
            if nf.nodes[arg][0] == "V" and not nf._proposition(context[i][0], context[:i]):
                raise Reject("nonuniform constructor parameter")
            head, _ = split(arg, nf)
            if (nf.nodes[context[i][0]][0] == "Sort"
                    and head[:2] == ("Rigid", family)):
                # A type parameter is a variable. An application
                # headed by the new opaque family cannot reduce to it.
                raise Reject("nonuniform recursive type parameter")
            raise Decline("computed constructor parameter")
    for i in args[p:]:
        valid(not occurs(nf, i, family), "recursive index")
        # The resulting index has already been type checked in the telescope.
        # Its exact syntax must reappear in the reconstructed minor premise.


def check_field(run, term, family, levels, p, n, count, context):
    if not occurs(run.nf, term, family):
        return False
    nf = run.nf
    node = nf.nodes[term]
    while node[0] == "Pi":
        valid(not occurs(nf, node[1], family), "negative recursive occurrence")
        count += 1
        term = node[2]
        node = nf.nodes[term]
    head, _ = split(term, nf)
    require(head[:2] == ("Rigid", family), "nested occurrence")
    check_target(run, term, family, levels, p, n, count, context)
    return True


def inspect_nested(run, term, family, level, spec):
    """Detect an explicit negative argument in an instantiated container.

    This is only a necessary check. Refuse to certify positivity of a nested
    family. In particular, no induction principles are registered here.
    """
    nf = run.nf
    if not occurs(nf, term, family):
        return
    while nf.nodes[term][0] == "Pi":
        _, domain, term = nf.nodes[term]
        valid(not occurs(nf, domain, family), "negative recursive occurrence")
    head, args = split(term, nf)
    if head[0] != "Rigid" or head[1] not in run.raw.families:
        return
    outer, constructors = run.raw.families[head[1]]
    p = outer["numParams"]
    if len(args) != p + outer["numIndices"]:
        return
    if any(nf.nodes[a][:2] == ("Rigid", family) for a in args[:p]):
        # Specialized nested carriers share a simultaneous block. Its
        # type signatures must already exist before any new type can
        # be mentioned, even in the domain of an index.
        _, sig = run.constant(head[1], head[2])
        for arg in args[:p]:
            sig = nf.instantiate(nf._function(sig)[1], arg)
        for _ in range(outer["numIndices"]):
            index_type, sig = nf._function(sig)
            h, _ = split(index_type, nf)
            valid(h[:2] != ("Rigid", family), "recursive nested index type")
        if nf.nodes[sig][0] == "Sort":
            valid(nf.sort(sig) == level, "different nested carrier universe")
            valid(outer["isImpredicative"] == spec["isImpredicative"],
                  "inconsistent nested impredicativity")
    for c in constructors:
        _, ty = run.constant(c.name, head[2])
        for arg in args[:p]:
            ty = nf.instantiate(nf._function(ty)[1], arg)
        for _ in range(run.raw.widths[c.name]):
            domain, ty = nf._function(ty)
            while nf.nodes[domain][0] == "Pi":
                _, negative, domain = nf.nodes[domain]
                valid(not occurs(nf, negative, family), "negative nested occurrence")


def nested_rules(reader, recs, ctors):
    widths = dict(reader.widths)
    for c in ctors:
        widths[reader.name(c["name"])] = natural(c["numFields"])
    for rec in recs:
        keys(rec, "rules")
        for rule in array(rec["rules"]):
            keys(rule, "ctor nfields")
            name = reader.name(rule["ctor"])
            if name in widths:
                valid(natural(rule["nfields"]) == widths[name], "nested rule field count")


def check_cycle(trial, ctor, elim, rec, index, levels):
    """Find a literal same-redex recurrence in a normalized nullary rule.

    The signature and rule binder domains have passed validation. Only in
    this private pass, use the signature as a rigid constant. No reduction
    for the candidate is installed. Failure to type under that assumption
    says nothing about validity with the real recursor.
    """
    nf = trial.nf
    budget = nf.budget
    depth = 1 + rec["numMinors"]
    try:
        env = tuple(zip(elim.params, levels))
        term, _ = trial.infer(rec["rules"][index]["rhs"], env)
        call, _ = trial.constant(elim.name, tuple(levels))
        major, _ = trial.constant(ctor.name, ())
        for i in reversed(range(depth)):
            budget.tick()
            require(nf.nodes[term][0] == "Lam", "unknown rule binder")
            term = nf.nodes[term][2]
            call = nf.apply(call, nf.make("V", i))
        call = nf.apply(call, major)
    except Reject as exc:
        raise Decline("unresolved recursor dependency") from exc
    require(not (nf.proof_step or budget.pending_application or budget.pending_k
                 or budget.abstracted), "uncertain recursor dependency")
    # Same universes, motive, every minor, and constructor. Never descend
    # through a binder where the indices would have a different meaning.
    stack, seen = [term], set()
    while stack:
        budget.tick()
        node = stack.pop()
        if node in seen:
            continue
        seen.add(node)
        valid(node != call, "nondecreasing recursor rule")
        entry = nf.nodes[node]
        if entry[0] == "App":
            # No search under a variable, another eliminator, quotient,
            # theorem, or reducible function. Their arguments may be
            # erased by further reduction. Permit only a rigid axiom
            # or a type constructor at the head of the whole spine.
            head = nf.nodes[nf.heads[node]]
            if head[0] == "Rigid" and trial.known[head[1]].tag in ("axiom", "family"):
                stack.extend(entry[1:])
        elif entry[0] == "Proj":
            stack.append(entry[3])


def check_unindexed_result(run, ctor, rec, index, levels, may_prop, spec, width, on_missing=None):
    """Distinguish a typed mismatch from a merely noncanonical rule.

    The graph has already matched the entire recursor signature and all
    of this rule's binder domains. Infer the offered lambda's type *without*
    enabling this recursor or installing any of its reduction rules. If
    the lambda depends on the absent rules, conservatively give up.
    """
    require(spec["numIndices"] == 0 and spec["hasLargeElim"], "unchecked rule shape")
    nf = run.nf
    try:
        env = tuple(zip((run.raw.name(x) for x in rec["levelParams"]), levels))
        _, ty = run.infer(rec["rules"][index]["rhs"], env)
    except Reject as exc:
        if on_missing is not None:
            on_missing()
        raise Decline("rule requires an unregistered declaration") from exc
    p = spec["numParams"]
    minors = rec["numMinors"]
    depth = p + 1 + minors + width
    ctx = ()
    for _ in range(depth):
        d, ty = nf._function(ty)
        ctx += ((d, None),)
    # Ctor A_1 ... A_p field_1 ... field_k is the mandated major.
    made, _ = run.constant(ctor.name, levels[1:])
    for i in list(range(p)) + list(range(depth - width, depth)):
        made = nf.apply(made, nf.make("V", depth-1-i))
    motive = nf.make("V", minors + width)
    expected = nf.apply(motive, made)
    # The family isn't registered yet. Avoid comparisons requiring
    # its own eta rule unless both sides are the same constructor.
    # Don't compare proof-family arguments here.
    if may_prop or spec["hasEta"]:
        h, xs = split(ty, nf)
        rigid = h[:2] == ("Rigid", run.raw.name(spec["name"]))
        same_constructor = False
        if not may_prop and h == nf.nodes[motive] and len(xs) == 1:
            offered, actual_args = split(xs[0], nf)
            required, expected_args = split(made, nf)
            # For this one-constructor record, eta on two constructor
            # applications computes exactly to comparing their fields.
            same_constructor = (offered == required and len(actual_args) == p + width
                                and actual_args[:p] == expected_args[:p])
        require(rigid or same_constructor, "noncanonical rule at proof or eta family")
    nf.equal_types(expected, ty, ctx)


def check_block(reader, group, known, budget, checker):
    from flags import validate_flags
    from recursor import RuleBodyMismatch, validate_recursor
    fields(group, "types ctors recs")
    ts, cs, rs = (array(group[k]) for k in ("types", "ctors", "recs"))
    require(ts and len(ts)+len(cs)+len(rs) <= 512, "family block size")
    decls = [sig(reader, t, "family") for t in ts]
    constructors = [sig(reader, t, "ctor") for t in cs]
    recursors = [sig(reader, t, "rec") for t in rs]
    names = [d.name for d in decls]
    require(len(names) == 1 or all(names), "anonymous mutual family")
    slots = [d.name for d in decls + constructors + recursors]
    valid(len(set(slots)) == len(slots) and not any(i in known for i in slots),
          "duplicate family member")
    required = [i + ("rec",) for i in names]
    valid(not set(required).intersection(known), "reserved recursor name already in use")
    require(reader.version == "3.2.0", "family feature flags required")
    for spec in ts:
        keys(spec, "all ctors numParams numIndices isRec numNested isK isImpredicative hasLargeElim hasProjections hasEta")
        valid([reader.name(j) for j in array(spec["all"])] == names, "inconsistent mutual group")
        require(all(type(spec[k]) is bool for k in ("isRec","isK","isImpredicative","hasLargeElim","hasProjections","hasEta")),
                "inductive flag")
    if len(ts) > 1:
        for spec in ts:
            valid(not spec["isK"], "mutual K")
            for k in ("isImpredicative", "hasLargeElim"):
                valid(spec[k] == ts[0][k], "inconsistent mutual features")
        from mutual import check_group
        return check_group(reader, group, known, budget, checker, decls, constructors, recursors)
    spec, family = ts[0], decls[0]
    nested = natural(spec["numNested"])
    if nested:
        require(nested < 512, "nested family size")
        # Like the principal recursor, each auxiliary recursor belongs
        # to this block. A previous definition may not supply its rules.
        for index in range(1, nested + 1):
            reserved = family.name + (f"rec_{index}",)
            valid(reserved not in known, "reserved nested recursor name already in use")
        principal = [(r, d) for r, d in zip(rs, recursors) if d.name == required[0]]
        require(len(principal) == 1, "unsupported nested principal")
        rec, elim = principal[0]
    else:
        valid(len(rs) == 1 and recursors[0].name == required[0], "missing or misnamed recursor")
        rec, elim = rs[0], recursors[0]
    keys(rec, "all k numMotives numMinors numParams numIndices rules")
    require(type(rec["k"]) is bool, "recursor flag")
    valid(list(map(reader.name, array(spec["ctors"]))) == [c.name for c in constructors],
          "constructor list mismatch")
    valid(list(map(reader.name, array(rec["all"]))) == names, "recursor family mismatch")
    p, n = natural(spec["numParams"]), natural(spec["numIndices"])
    if not nested:
        valid((natural(rec["numParams"]), natural(rec["numIndices"]), natural(rec["numMotives"]),
               natural(rec["numMinors"])) == (p, n, 1, len(cs)), "recursor arity mismatch")
    zero, levels = simultaneous(len(family.params))
    env = tuple(zip(family.params, levels))
    require(len(known) <= 4096, "family environment limit")
    staged = dict(known)
    run = checker(reader, staged, budget, zero)
    nf = run.nf
    target, ctx, _ = telescope(run, family.annotation, p+n, env)
    level = nf.sort(target)
    may_prop = level.may_zero
    staged[family.name] = family
    fields_total, proofs, recursive = 0, True, False
    positions = {}
    function_fields = {}
    for j, (ctor, d) in enumerate(zip(cs, constructors)):
        keys(ctor, "induct cidx numFields numParams")
        valid(reader.name(ctor["induct"]) == family.name and natural(ctor["cidx"]) == j and
              natural(ctor["numParams"]) == p and d.params == family.params, "constructor header")
        k = natural(ctor["numFields"])
        # The isolated constructor and recursor passes can afford one
        # wider telescope for a single unindexed, nonrecursive record.
        # Reserve the motive and minor in the rule. The declared width
        # only schedules work: all domains, flags, rules and universes
        # still have to check before publishing any declaration.
        if (not nested and not n and len(cs) == 1 and not spec["isRec"]
                and spec["hasProjections"] and spec["hasLargeElim"]
                and 96 < p + k + 2 <= 256):
            run.context_limit = p + k + 2
        fields_total += k
        positions[d.name] = []
        function_fields[d.name] = {}
        if not nested and spec["hasLargeElim"] and j < len(array(rec["rules"])):
            rule = rec["rules"][j]
            keys(rule, "ctor nfields")
            if reader.name(rule["ctor"]) == d.name:
                valid(natural(rule["nfields"]) == k, "field count differs from recursor rule")
        result, domains, sorts = telescope(run, d.annotation, p+k, env)
        for i in range(p):
            nf.equal_types(ctx[i][0], domains[i][0], ctx[:i])
        check_target(run, result, family.name, levels, p, n, p+k, ctx)
        for i in range(p, p+k):
            if not spec["isImpredicative"]:
                valid(sorts[i].join(level) == level, "constructor field universe too high")
            proofs &= sorts[i].zero
            if nested:
                inspect_nested(run, domains[i][0], family.name, level, spec)
                continue
            if check_field(run, domains[i][0], family.name, levels, p, n, i, ctx):
                recursive = True
                positions[d.name].append(i - p)
                # Record how many arguments reach the positive occurrence.
                # The entire normalized field, including every domain and
                # index, has passed check_field before this point.
                tail, arity = domains[i][0], 0
                while nf.nodes[tail][0] == "Pi":
                    arity += 1
                    nf.budget.tick()
                    tail = nf.nodes[tail][2]
                if arity:
                    function_fields[d.name][i - p] = arity
    if nested:
        # A nested family is recursive. Its constructor telescopes, flags,
        # field counts and recursor annotations must all type-check. Even
        # success here is insufficient to trust the nested elimination rules.
        recursive = True
        nested_rules(reader, rs, cs)
    validate_flags(spec, may_prop=may_prop, always_prop=level.zero, recursive=recursive,
                   field_proofs=proofs, num_ctors=len(cs), num_fields=fields_total, indices=n,
                   mutual=False, rec_k=rec["k"], rec_has_rules=bool(array(rec["rules"])),
                   excess_levels=len(elim.params)-len(family.params))
    valid(recursive == spec["isRec"], "inconsistent recursion flag")
    require(not run.nf.proof_step, "nonstructural constructor conversion")
    staged.update({d.name: d for d in constructors})
    if nested:
        for signature in recursors:
            z, args = simultaneous(len(signature.params))
            rec_run = checker(reader, staged, budget, z)
            _, typ = rec_run.infer(signature.annotation, tuple(zip(signature.params, args)))
            rec_run.nf.sort(typ)
            budget.peak_nodes = max(budget.peak_nodes, len(rec_run.nf.nodes))
            budget.regions += z.size
        from mutual import check_nested
        return check_nested(reader, group, known, budget, run, family, constructors, recursors)
    # Only this call can use definitional equality of constructor
    # parameters and the normalized shape of an unindexed target.
    # Validation of raw recursor graphs alone remains syntactic.
    shapes = {c.name: {j: function_fields[c.name].get(j, 0) for j in positions[c.name]}
              for c in constructors}
    mismatch = None
    try:
        validate_recursor(reader, spec, cs, rec, checked_fields=shapes,
                          depth_limit=run.context_limit)
    except RuleBodyMismatch as exc:
        mismatch = exc.index
    z, args = simultaneous(len(elim.params))
    rec_run = checker(reader, staged, budget, z)
    rec_run.context_limit = run.context_limit
    _, typ = rec_run.infer(elim.annotation, tuple(zip(elim.params, args)))
    rec_run.nf.sort(typ)
    if mismatch is not None:
        def check_missing():
            if (not recursive and not may_prop and spec["hasLargeElim"]
                    and not p and not n and not family.params and not cs[mismatch]["numFields"]):
                trial = checker(reader, {**staged, elim.name: elim}, budget, z)
                check_cycle(trial, constructors[mismatch], elim, rec, mismatch, args)

        check_unindexed_result(rec_run, constructors[mismatch], rec, mismatch,
                               args, may_prop, spec, cs[mismatch]["numFields"], check_missing)
        # A type-correct but different RHS still isn't trustworthy.
        raise Decline("noncanonical recursor reduction")
    known.update({d.name:d for d in decls + constructors + recursors})
    reader.families[family.name] = (spec, constructors)
    reader.recursors[elim.name] = (spec, constructors)
    for j, d in enumerate(constructors):
        reader.constructors[d.name] = (family.name, j)
        reader.widths[d.name] = cs[j]["numFields"]
        reader.recursive_fields[d.name] = tuple(positions[d.name])
        if function_fields[d.name]:
            reader.function_fields[d.name] = function_fields[d.name]
    budget.declarations += len(slots)
    budget.regions += z.size+zero.size
    budget.peak_nodes = max(budget.peak_nodes, len(nf.nodes), len(rec_run.nf.nodes))
