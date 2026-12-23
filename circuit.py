"""A negative conversion certificate for two different blocked data heads.

Only after the ordinary checker declines. A private check first validates
a typed reflexivity claim, including its arguments, with opaque definitions.
That check alone gives NO negative information. Weak heads are subsequently
computed from the original transparent syntax. There is no positive verdict
and no comparison of unequal partially unfolded expressions.
"""
from stream import Decline, Reject, require


class _Cell:
    __slots__ = ("slots", "expr", "env", "stack", "cached")

    def __init__(self, slots, expr, env=(), stack=()):
        self.slots = slots
        slots[0] += 1
        require(slots[0] <= slots[2], "weak head space")
        slots[1] = max(slots[0], slots[1])
        self.expr, self.env, self.stack = expr, env, stack
        self.cached = None

    def __del__(self):
        self.slots[0] -= 1


class _Force:
    """Call by need over checked terms. Only a constructor enables iota.

    Arguments on the stack are reversed. A local denotes its original
    variable, never an assignment picked to make the comparison succeed.
    Universe arguments can be erased here: no rule evaluates them. Only
    beta, transparent delta, let, checked fields, literal constructors
    and non-indexed, first-order primitive recursion are supported.
    """
    def __init__(self, raw, known, budget, capacity):
        self.raw, self.known, self.budget = raw, known, budget
        self.cells = [0, 0, capacity]
        self.closed = {}

    def thunk(self, expr, env):
        node = self.raw.exprs[expr]
        if node[0] == "bvar":
            require(node[1] < len(env), "local scope")
            return env[-1-node[1]]
        if not self.raw.widths_expr[expr]:
            if expr not in self.closed:
                self.closed[expr] = _Cell(self.cells, expr)
            return self.closed[expr]
        return _Cell(self.cells, expr, env)

    def force(self, origin):
        self.budget.tick()
        if origin.cached is not None:
            return origin.cached
        raw, cells = self.raw, self.cells
        e, env, args = origin.expr, origin.env, list(origin.stack)
        while True:
            self.budget.tick()
            require(len(args) <= 96 and len(env) <= 96, "weak head width")
            if isinstance(e, int):
                node = raw.exprs[e]
                tag = node[0]
                if tag == "app":
                    args.append(self.thunk(node[2], env))
                    e = node[1]
                    continue
                if tag == "letE":
                    env += (self.thunk(node[2], env),)
                    e = node[3]
                    continue
                if tag == "lam":
                    if not args:
                        break
                    env += (args.pop(),)
                    e = node[2]
                    continue
                if tag == "bvar":
                    e, env, tail = yield self.force(self.thunk(e, env))
                    args.extend(tail)
                    continue
                if tag == "const":
                    name = node[1]
                    decl = self.known.get(name)
                    require(decl is not None and len(decl.params) == len(node[2]),
                            "unknown weak head")
                    env = ()
                    if hasattr(self, "specialize"):
                        special = yield self.specialize(name, node[2], args)
                        if special is not None:
                            e = special
                            continue
                    elif hasattr(self,"primitive"):
                        special = yield self.primitive(name,args)
                        if special is not None:
                            e = special
                            continue
                    e = decl.value if decl.tag == "def" else ("rigid", name)
                    continue
                if tag == "natVal":
                    require(len(node[1]) <= 256, "natural literal budget")
                    e, env = ("number", int(node[1])), ()
                    continue
                if tag == "proj":
                    _, name, i, target = node
                    info = raw.families.get(name)
                    require(info is not None, "unknown projection")
                    spec, ctors = info
                    require(len(ctors) == 1 and spec["hasProjections"]
                            and not spec["numIndices"], "projection family")
                    width = raw.widths[ctors[0].name]
                    require(0 <= i < width, "projection slot")
                    head, _, fields = yield self.force(self.thunk(target, env))
                    if head == ("rigid", ctors[0].name):
                        require(len(fields) == width + spec["numParams"], "field count")
                        value = fields[width-1-i]
                        e, env = value.expr, value.env
                        args.extend(value.stack)
                        continue
                    require(self.blocked(head), "open projection")
                    e, env = ("projection", name, i), ()
                    break
                raise Decline("weak head form")
            require(e[0] != "unavailable", "demanded eta field")
            if e[0] == "callback" and args:
                e = yield self.callback(e, args)
                continue
            if e[0] == "number":
                require(not args and e[1] >= 0, "literal application")
                if e[1]:
                    args.append(_Cell(cells, ("number", e[1]-1)))
                    e = ("rigid", ("Nat", "succ"))
                else:
                    e = ("rigid", ("Nat", "zero"))
            if e[0] != "rigid" or e[1] not in raw.recursors:
                break
            name = e[1]
            require(name not in raw.mutual, "mutual weak head")
            spec, ctors = raw.recursors[name]
            require(spec["hasLargeElim"] and not spec["isK"] and not spec["numIndices"],
                    "indexed weak head")
            p = spec["numParams"]
            pos = p + len(ctors) + 1
            require(pos < len(args), "partial recursor")
            prefix, major = args[-pos:], args[-1-pos]
            del args[-1-pos:]
            h, _, xs = yield self.force(major)
            if self.blocked(h):
                require(not spec["hasEta"] and len(ctors) > 1, "record major")
                e, env = ("recursor", name), ()
                break
            require(isinstance(h, tuple) and h[0] == "rigid", "unfinished major")
            owner = raw.constructors.get(h[1])
            if (owner is None and hasattr(self,"primitive") and spec["hasEta"]
                    and len(ctors)==1 and not spec["isRec"] and spec["hasProjections"]):
                # The eta rule supplies projected fields. Their values
                # remain unavailable. Any attempt to force one declines.
                branch = prefix[-2-p]
                args.extend(_Cell(cells, ("unavailable",)) for _ in range(raw.widths[ctors[0].name]))
                e, env = branch.expr, branch.env
                args.extend(branch.stack)
                continue
            require(owner is not None and owner[0] == raw.name(spec["name"])
                    and len(xs) == p + raw.widths[h[1]], "wrong major")
            require(h[1] not in raw.function_fields, "functional recursion")
            branch = prefix[-2-p-owner[1]]
            fields = list(reversed(xs))[p:]
            for j in reversed(raw.recursive_fields[h[1]]):
                self.budget.tick()
                args.append(_Cell(cells, e, (), [fields[j]] + prefix))
            args.extend(reversed(fields))
            e, env = branch.expr, branch.env
            args.extend(branch.stack)
        origin.cached = e, env, tuple(args)
        return origin.cached

    @staticmethod
    def blocked(head):
        return isinstance(head, tuple) and head[0] in ("local", "projection", "recursor")

def _spine(forms, expr, count):
    args = []
    for _ in range(count):
        node = forms[expr]
        require(node[0] == "app", "reflexivity shape")
        _, expr, x = node
        args.append(x)
    item = forms[expr]
    require(item[0] == "const", "reflexivity constant")
    return item, tuple(reversed(args))


def _certificate(p, decl, drive):
    forms, nf, budget = p.raw.exprs, p.nf, p.budget
    target, proof = decl.annotation, decl.value
    depth = 0
    while forms[target][0] == "forallE":
        budget.tick()
        require(depth < 32 and forms[proof][:2] == ("lam", forms[target][1]), "binder")
        domain = forms[forms[target][1]]
        require(domain[0] == "const" and not domain[2], "local data type")
        local = p.raw.families.get(domain[1])
        require(local is not None and len(local[1]) > 1 and local[0]["hasLargeElim"]
                and not local[0]["numParams"] and not local[0]["numIndices"]
                and not local[0]["hasEta"], "computational local")
        depth += 1
        target, proof = forms[target][2], forms[proof][2]
    require(depth > 0, "open reflexivity")
    eq, (ty, left, right) = _spine(forms, target, 3)
    intro, actual = _spine(forms, proof, 2)
    require(actual[0] == ty and actual[1] in (left, right) and left != right
            and intro[2] == eq[2] and len(eq[2]) == 1, "reflexive argument")
    family = p.raw.families.get(eq[1])
    require(family is not None and len(family[1]) == 1
            and family[1][0].name == intro[1], "reflexivity constructor")
    require(forms[ty][0] == "const" and not forms[ty][2], "closed result type")
    info = p.raw.families.get(forms[ty][1])
    require(info is not None and len(info[1]) > 1 and not info[0]["hasEta"]
            and not info[0]["numIndices"] and not info[0]["numParams"]
            and info[0]["hasLargeElim"], "ordinary data required")
    nf.allow_suspension = True
    p.keep_data = True
    # Validate the entire statement and proof independently. Withholding
    # previously checked definitions can only make these positive checks
    # stricter. Require the full reflexive family and constructor signatures.
    _, sort = p.infer(decl.annotation, ())
    require(nf.sort(sort).zero, "statement is not a proposition")
    drive(p._type_only(decl.value, ()))
    _, kind = p.infer(ty, ())
    level = nf.sort(kind)
    require(not level.zero and p.level(eq[2][0], ()) == level, "erased data")
    head, sig = p.constant(eq[1], (level,))
    _, constructor = p.constant(intro[1], (level,))
    x, y = nf.make("V", 0), nf.make("V", 1)
    pi = lambda a, b: nf.make("Pi", a, b)
    app = lambda a, b: nf.make("App", a, b)
    require(sig == pi(kind, pi(x, pi(y, sort)))
            and constructor == pi(kind, pi(x, app(app(app(head, y), x), x))),
            "nonreflexive signature")
    # Verify the standard literal constructors before using numeral spines.
    p.literal(0)
    require(not (budget.pending_application or budget.pending_k or budget.abstracted
                 or nf.proof_step), "guarded typing")
    force = _Force(p.raw, p.known, budget, nf.node_limit - len(nf.nodes))
    try:
        env = tuple(_Cell(force.cells, ("local", i)) for i in range(depth))
        heads = []
        for expr in (left, right):
            h, _, _ = drive(force.force(force.thunk(expr, env)))
            require(force.blocked(h), "non-neutral result")
            heads.append(h[0])
        # A saturated stuck recursor and a projection from a stuck
        # origin have incompatible heads. The common data type rules
        # out function eta, record eta and proof irrelevance here.
        return set(heads) == {"recursor", "projection"}
    finally:
        budget.peak_nodes = max(budget.peak_nodes, len(nf.nodes) + force.cells[1])


def different_heads(reader, known, budget, zero, decl):
    from kernel import Pass, _drive

    class Private(Pass):
        def _data_or_iterator(self, decl):
            return True

    if (not budget.adaptive or budget.pending_k or budget.pending_application
            or budget.abstracted or decl.params or decl.tag != "thm"):
        return False
    p = Private(reader, known, budget, zero)
    try:
        return _certificate(p, decl, _drive)
    except (Decline, Reject):
        return False
    finally:
        budget.peak_nodes = max(budget.peak_nodes, len(p.nf.nodes))
        budget.pending_application = budget.pending_k = budget.abstracted = False
