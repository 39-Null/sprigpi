"""Type synthesis and strongly normalized terms for SprigPi."""

from levels import regions
from stream import Decline, Reject, require


class Budget:
    def __init__(self, limit=400_000):
        self.steps = 0
        self.limit = limit
        self.declarations = 0
        self.regions = 0
        self.peak_nodes = 0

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
        return self.make("App", fn, arg)

    def sort(self, term):
        node = self.nodes[term]
        if node[0] != "Sort":
            raise Reject("expected a type")
        return node[1]

    def equal_types(self, left, right):
        """Only called on types. Decline genuinely undecided comparisons."""
        self.budget.tick()
        if left == right:
            return
        x, y = self.nodes[left], self.nodes[right]
        if x[0] == y[0] == "Pi":
            self.equal_types(x[1], y[1])
            self.equal_types(x[2], y[2])
        elif x[0] == y[0] == "Sort":
            raise Reject("different universe levels")
        elif x[0] in ("Sort", "Pi") or y[0] in ("Sort", "Pi"):
            raise Reject(f"incompatible type heads {x[0]} and {y[0]}")
        else:
            # Distinct arguments of a neutral type family might be proofs
            # of one proposition or agree after function eta expansion.
            raise Decline("neutral conversion outside structural equality")


class Pass:
    """One declaration checked in one region, sharing a common file budget."""

    def __init__(self, raw, known, budget, zero):
        self.raw = raw
        self.known = known
        self.budget = budget
        self.nf = Normal(budget)
        self.zero = zero
        self.levels = {}
        self.typed = {}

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
            case ("app", fn, arg):
                f, fty = self.infer(fn, env, ctx)
                pi = nf.nodes[fty]
                if pi[0] != "Pi":
                    raise Reject("applied a non-function")
                x, xty = self.infer(arg, env, ctx)
                nf.equal_types(pi[1], xty)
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
                nf.equal_types(d, xty)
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
        _, inferred = self.infer(decl.value, env)
        self.nf.equal_types(target, inferred)


def check(reader, stream, budget):
    known = {}
    for decl in reader.read(stream):
        if decl.name in known:
            raise Reject("repeated declaration name")
        for zero, values in regions(len(decl.params)):
            region = Pass(reader, known, budget, zero)
            region.check(decl, values)
            budget.regions += 1
            budget.peak_nodes = max(budget.peak_nodes, len(region.nf.nodes))
        known[decl.name] = decl
        budget.declarations += 1
