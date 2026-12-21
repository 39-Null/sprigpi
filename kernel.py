"""Type synthesis and strongly normalized terms for SprigPi."""

from levels import regions, simultaneous
from stream import Decline, Reject, require
from reductions import compare_fields, field_type, project, reduce_app


class Budget:
    def __init__(self, limit=400_000):
        self.steps = 0
        self.limit = limit
        self.declarations = 0
        self.regions = 0
        self.peak_nodes = 0
        self.pending_k = False

    def tick(self):
        self.steps += 1
        if self.steps > self.limit:
            raise Decline("work budget")


class Normal:
    """Interned normal forms in one universe region.

    A node uses only integers for its children. 'need' is the minimum context
    length for an open term. It lets weakening and substitution skip closed
    subterms even under arbitrarily many surrounding binders.
    """
    def __init__(self, budget):
        self.budget = budget
        self.ids = {}
        self.nodes = []
        self.need = []
        self.edits = {}
        self.rigid_types = {}
        self.proof_step = False
        self.raw = None

    def make(self, kind, *args):
        self.budget.tick()
        data = (kind, *args)
        if data in self.ids:
            return self.ids[data]
        if kind == "V":
            need = args[0] + 1
        elif kind in ("Pi", "Lam"):
            need = max(self.need[args[0]], self.need[args[1]] - 1)
        elif kind == "App":
            need = max(self.need[args[0]], self.need[args[1]])
        elif kind == "Proj":
            need = self.need[args[2]]
        else:  # Sort or a closed rigid constant
            need = 0
        index = len(self.nodes)
        require(index < 65_536, "normal term budget")
        self.ids[data] = index
        self.nodes.append(data)
        self.need.append(need)
        return index

    def edit(self, term, cutoff, shift, replacement=None):
        """Raise free indices, or remove a binder and substitute its argument.

        cutoff counts binders crossed so far. A replacement starts in the
        outer context and must be weakened by exactly this amount on insertion.
        Rebuilding an application may create a redex. Contract it immediately.
        """
        self.budget.tick()
        if self.need[term] <= cutoff:
            return term
        key = term, cutoff, shift, replacement
        if key in self.edits:
            return self.edits[key]
        kind, *args = self.nodes[term]
        if kind == "V":
            index = args[0]
            if replacement is not None and index == cutoff:
                answer = self.lift(replacement, cutoff)
            else:
                answer = self.make("V", index + shift)
        elif kind == "Proj":
            value = self.edit(args[2], cutoff, shift, replacement)
            answer = project(self, args[0], args[1], value)
        elif kind == "App":
            fn = self.edit(args[0], cutoff, shift, replacement)
            arg = self.edit(args[1], cutoff, shift, replacement)
            answer = self.apply(fn, arg)
        elif kind in ("Pi", "Lam"):
            domain = self.edit(args[0], cutoff, shift, replacement)
            body = self.edit(args[1], cutoff + 1, shift, replacement)
            answer = self.make(kind, domain, body)
        else:
            raise Decline("inconsistent context width")
        self.edits[key] = answer
        return answer

    def lift(self, term, by):
        return self.edit(term, 0, by) if by else term

    def instantiate(self, body, arg):
        return self.edit(body, 0, -1, arg)

    def apply(self, fn, arg):
        node = self.nodes[fn]
        if node[0] == "Lam":
            return self.instantiate(node[2], arg)
        if self.raw is not None and self.raw.recursors:
            value = reduce_app(self, fn, arg)
            if value is not None:
                return value
        return self.make("App", fn, arg)

    def sort(self, term):
        node = self.nodes[term]
        if node[0] != "Sort":
            raise Reject("expected a type")
        return node[1]

    def _bind(self, ctx, domain):
        require(len(ctx) < 96, "conversion binder depth")
        return ctx + ((domain, None),)

    def _spine(self, term):
        """Split a normal neutral at its variable or opaque head."""
        args = []
        while self.nodes[term][0] == "App":
            self.budget.tick()
            _, term, arg = self.nodes[term]
            args.append(arg)
        require(self.nodes[term][0] in ("V", "Rigid"), "unsupported neutral head")
        args.reverse()
        return term, args

    def _head_type(self, head, ctx):
        self.budget.tick()
        node = self.nodes[head]
        if node[0] == "V":
            i = node[1]
            require(0 <= i < len(ctx), "missing conversion context")
            domain, value = ctx[-1 - i]
            require(value is None, "unsubstituted local definition")
            return self.lift(domain, i + 1)
        require(head in self.rigid_types, "missing rigid annotation")
        return self.rigid_types[head]

    def _function(self, ty):
        node = self.nodes[ty]
        require(node[0] == "Pi", "unresolved neutral function type")
        return node[1], node[2]

    def _proposition(self, ty, ctx):
        """Whether the *type* ty lives in Sort 0. Prop itself lives in Sort 1."""
        self.budget.tick()
        node = self.nodes[ty]
        if node[0] == "Sort":
            return False
        if node[0] == "Pi":
            # imax u v is zero exactly when the codomain's universe v is zero.
            return self._proposition(node[2], self._bind(ctx, node[1]))
        head, args = self._spine(ty)
        classifier = self._head_type(head, ctx)
        for arg in args:
            _, body = self._function(classifier)
            classifier = self.instantiate(body, arg)
        result = self.nodes[classifier]
        require(result[0] == "Sort", "unresolved sort of neutral type")
        return result[1].zero

    def _neutral(self, left, right, ctx):
        """Compare checked neutrals in a position where proofs cannot be erased.

        Earlier equal arguments justify using the left substitution to give
        the next pair a common type, even if the family is dependent.
        """
        lh, xs = self._spine(left)
        rh, ys = self._spine(right)
        ty = self._head_type(lh, ctx)
        if lh != rh:
            self._head_type(rh, ctx)
            raise Reject("different neutral heads")
        require(len(xs) == len(ys), "inconsistent neutral arity")
        for i, (x, y) in enumerate(zip(xs, ys, strict=True)):
            domain, body = self._function(ty)
            self._equal_at(x, y, domain, ctx)
            if i + 1 < len(xs):
                ty = self.instantiate(body, x)

    def _equal_at(self, left, right, ty, ctx):
        """Compare two already typed terms at their common type ty."""
        self.budget.tick()
        if left == right:
            return
        if self._proposition(ty, ctx):
            self.proof_step = True
            return
        kind = self.nodes[ty][0]
        if kind == "Sort":
            self.equal_types(left, right, ctx)
        elif kind == "Pi":
            # Function eta. Weaken each function before applying it to the
            # same fresh variable. The codomain already binds this variable.
            domain, body = self._function(ty)
            extended = self._bind(ctx, domain)
            arg = self.make("V", 0)
            x = self.apply(self.lift(left, 1), arg)
            y = self.apply(self.lift(right, 1), arg)
            self._equal_at(x, y, body, extended)
        else:
            if self.raw is None or not compare_fields(self, left, right, ty, ctx):
                self._neutral(left, right, ctx)

    def equal_types(self, left, right, ctx=()):
        """Compare already checked types. The context uses Pass.infer's format."""
        self.budget.tick()
        if left == right:
            return
        require(max(self.need[left], self.need[right]) <= len(ctx), "missing conversion context")
        x, y = self.nodes[left], self.nodes[right]
        if x[0] == y[0] == "Pi":
            self.equal_types(x[1], y[1], ctx)
            self.equal_types(x[2], y[2], self._bind(ctx, x[1]))
        elif x[0] == y[0] == "Sort":
            raise Reject("different universe levels")
        elif x[0] in ("Sort", "Pi") or y[0] in ("Sort", "Pi"):
            raise Reject(f"incompatible type heads {x[0]} and {y[0]}")
        else:
            self._neutral(left, right, ctx)


class Pass:
    """One declaration checked in one region, sharing a common file budget."""

    def __init__(self, raw, known, budget, zero):
        self.raw = raw
        self.known = known
        self.budget = budget
        self.nf = Normal(budget)
        self.nf.raw = raw
        self.nf.constant = self.constant
        self.zero = zero
        self.levels = {}
        self.typed = {}
        self.numerals = []

    def literal(self, number):
        """Lower small numerals to checked constructors. No arithmetic by name."""
        nat, z, s = ("Nat",), ("Nat", "zero"), ("Nat", "succ")
        if not self.numerals:
            family = self.raw.families.get(nat)
            if family is None:
                raise Reject("natural literal requires the Nat inductive")
            spec, ctors = family
            if (spec["numParams"] or spec["numIndices"] or self.known[nat].params
                    or [c.name for c in ctors] != [z, s]):
                raise Reject("invalid Nat family for literals")
            ty, kind = self.constant(nat, ())
            zero, zero_type = self.constant(z, ())
            successor, succ_type = self.constant(s, ())
            if (self.nf.nodes[kind] != ("Sort", self.zero.succ()) or zero_type != ty
                    or self.nf.nodes[succ_type] != ("Pi", ty, ty)):
                raise Reject("invalid natural constructor types")
            self.numerals.append(zero)
            self.nat_type = ty
            self.successor = successor
        while len(self.numerals) <= number:
            self.numerals.append(self.nf.apply(self.successor, self.numerals[-1]))
        return self.numerals[number], self.nat_type

    def level(self, index, env):
        self.budget.tick()
        key = index, env
        if key in self.levels:
            return self.levels[key]
        kind, *args = self.raw.levels[index]
        if kind == "zero":
            value = self.zero
        elif kind == "param":
            value = dict(env).get(args[0])
            if value is None:
                raise Reject("unbound universe parameter")
        elif kind == "succ":
            value = self.level(args[0], env).succ()
        else:
            x = self.level(args[0], env)
            y = self.level(args[1], env)
            value = x.imax(y) if kind == "imax" else x.join(y)
        self.levels[key] = value
        return value

    def constant(self, name, us):
        """Only previous declarations can be instantiated."""
        decl = self.known.get(name)
        if decl is None:
            raise Reject("undeclared constant")
        if len(us) != len(decl.params):
            raise Reject("wrong universe arity")
        scope = tuple(zip(decl.params, us))
        annotation, _ = self.infer(decl.annotation, scope)
        if decl.tag == "def":
            value, _ = self.infer(decl.value, scope)
        else:
            value = self.nf.make("Rigid", name, us)
            self.nf.rigid_types[value] = annotation
        return value, annotation

    def infer(self, expr, env, ctx=()):
        """Return a pair (normal value, normal type) without erasing any checks."""
        self.budget.tick()
        key = expr, env, ctx
        if key in self.typed:
            return self.typed[key]
        require(len(ctx) <= 96, "binder depth")
        form = self.raw.exprs[expr]
        nf = self.nf
        match form:
            case ("natVal", n):
                require(len(n) <= 4 and int(n) <= 512, "natural expansion budget")
                value, ty = self.literal(int(n))
            case ("sort", i):
                u = self.level(i, env)
                value, ty = nf.make("Sort", u), nf.make("Sort", u.succ())
            case ("bvar", i):
                if i >= len(ctx):
                    raise Reject("free variable")
                # Both components were formed before introducing this binder.
                domain, assignment = ctx[-1 - i]
                ty = nf.lift(domain, i + 1)
                value = nf.make("V", i) if assignment is None else nf.lift(assignment, i + 1)
            case ("const", name, indices):
                value, ty = self.constant(name, tuple(self.level(i, env) for i in indices))
            case ("proj", name, index, expr_id):
                obj, obj_type = self.infer(expr_id, env, ctx)
                ty = field_type(nf, name, index, obj, obj_type)
                value = project(nf, name, index, obj)
            case ("app", fn, arg):
                f, fty = self.infer(fn, env, ctx)
                pi = nf.nodes[fty]
                if pi[0] != "Pi":
                    raise Reject("applied a non-function")
                x, xty = self.infer(arg, env, ctx)
                nf.equal_types(pi[1], xty, ctx)
                ty = nf.instantiate(pi[2], x)
                value = nf.apply(f, x)
            case ("lam" | "forallE", domain, body):
                d, dty = self.infer(domain, env, ctx)
                u = nf.sort(dty)
                b, bty = self.infer(body, env, ctx + ((d, None),))
                if form[0] == "lam":
                    value = nf.make("Lam", d, b)
                    ty = nf.make("Pi", d, bty)
                else:
                    v = nf.sort(bty)
                    value = nf.make("Pi", d, b)
                    ty = nf.make("Sort", u.imax(v))
            case ("letE", annotation, rhs, body):
                d, dty = self.infer(annotation, env, ctx)
                nf.sort(dty)
                x, xty = self.infer(rhs, env, ctx)
                nf.equal_types(d, xty, ctx)
                b, bty = self.infer(body, env, ctx + ((d, x),))
                value, ty = nf.instantiate(b, x), nf.instantiate(bty, x)
            case _:
                raise Decline("unsupported term")
        if max(nf.need[value], nf.need[ty]) > len(ctx):
            raise Decline("inconsistent scope")
        self.typed[key] = value, ty
        return value, ty

    def check(self, decl, values):
        env = tuple(zip(decl.params, values))
        target, target_type = self.infer(decl.annotation, env)
        u = self.nf.sort(target_type)
        if decl.tag == "thm" and not u.zero:
            raise Reject("theorem statement must be a proposition")
        if decl.tag == "axiom":
            # Assumptions enter the signature only after their type has checked.
            return
        _, inferred = self.infer(decl.value, env)
        self.nf.equal_types(target, inferred)


def check(reader, stream, budget):
    from families import check_block
    from stream import Block
    known = {}
    for decl in reader.read(stream):
        if isinstance(decl, Block):
            check_block(reader, decl.spec, known, budget, Pass)
            continue
        if decl.name in known:
            raise Reject("repeated declaration name")
        proof_step = False
        for zero, values in regions(len(decl.params)):
            region = Pass(reader, known, budget, zero)
            region.check(decl, values)
            proof_step |= region.nf.proof_step
            budget.regions += 1
            budget.peak_nodes = max(budget.peak_nodes, len(region.nf.nodes))
        if proof_step and decl.params:
            # Do not accept by treating a symbolic type as Prop only at
            # selected instantiations. Recheck with one uniform derivation.
            zero, values = simultaneous(len(decl.params))
            uniform = Pass(reader, known, budget, zero)
            try:
                uniform.check(decl, values)
            except Reject as exc:
                raise Decline("nonuniform proof conversion") from exc
            budget.peak_nodes = max(budget.peak_nodes, len(uniform.nf.nodes))
        # Only already validated, transparent identities of the exact shape
        # (fun T : Sort u => T) are safe to erase in recursor binder domains.
        if decl.tag == "def" and len(decl.params) == 1:
            rhs = reader.exprs[decl.value]
            if rhs[0] == "lam":
                domain = reader.exprs[rhs[1]]
                if (domain[0] == "sort" and reader.levels[domain[1]] == ("param", decl.params[0])
                        and reader.exprs[rhs[2]] == ("bvar", 0)
                        and reader.exprs[decl.annotation] == ("forallE", rhs[1], rhs[1])):
                    reader.sort_identities.add(decl.name)
        known[decl.name] = decl
        budget.declarations += 1
