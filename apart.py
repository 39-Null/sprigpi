"""Narrow disjointness witnesses for a failed ground theorem.

These routines only inspect the normal forms produced by a fresh strict
typing pass. They neither unfold delayed functions nor infer disequality
from a failed comparison. Success must isolate the obstructing heads.
"""

from reductions import separates_binder
from stream import Decline, Reject


class _Unknown(Exception):
    pass


class _Apart(Exception):
    pass


def _need(ok):
    if not ok:
        raise _Unknown


class _Witness:
    def __init__(self, run):
        self.nf = run.nf
        self.raw = run.raw
        self.known = run.known
        self.z = run.zero
        self.n = self.nf.nodes
        self.type = ("Sort", self.z.succ())
        self.prop = ("Sort", self.z)

    def spine(self, term, count):
        args = []
        for _ in range(count):
            self.nf.budget.tick()
            node = self.n[term]
            _need(node[0] == "App")
            term, arg = node[1:]
            args.append(arg)
        _need(self.n[term][0] == "Rigid")
        return term, tuple(reversed(args))

    def signature(self, head, count):
        _need(head in self.nf.rigid_types)
        term = self.nf.rigid_types[head]
        domains = []
        for _ in range(count):
            self.nf.budget.tick()
            node = self.n[term]
            _need(node[0] == "Pi")
            domains.append(self.n[node[1]])
            term = node[2]
        return domains, term

    def family(self, head, params, indices=0):
        node = self.n[head]
        _need(node[0] == "Rigid" and node[1] in self.raw.families)
        spec, ctors = self.raw.families[node[1]]
        _need(spec["numParams"] == params and spec["numIndices"] == indices
              and len(spec["all"]) == 1 and not spec["numNested"])
        return spec, ctors

    def identity(self, h):
        # (A : Type) -> (a : A) -> A -> Prop, with the only nullary
        # constructor returning R A a a. The spelling of R is irrelevant.
        spec, ctors = self.family(h, 2, 1)
        _need(spec["isK"] and spec["hasLargeElim"] and len(ctors) == 1)
        dom, target = self.signature(h, 3)
        _need(dom == [self.type, ("V", 0), ("V", 1)] and self.n[target] == self.prop)
        key = ("Rigid", ctors[0].name, self.n[h][2])
        _need(key in self.nf.ids)
        dom, out = self.signature(self.nf.ids[key], 2)
        f, args = self.spine(out, 3)
        _need(dom == [self.type, ("V", 0)] and f == h
              and tuple(self.n[k] for k in args) == (("V", 1), ("V", 0), ("V", 0)))

    def functions(self, ty, left, right, depth=None):
        # At D -> D, one function returns its argument and the other a
        # captured variable, for a rigid non-eta, non-propositional D.
        f = self.n[ty]
        x, y = self.n[left], self.n[right]
        _need(f[0] == "Pi" and f[1] == f[2] and x[:2] == y[:2] == ("Lam", f[1]))
        if not separates_binder(self.nf, x, y):
            self.neutral_chain(f[1], x[2], y[2], depth)

    def neutral_chain(self, domain, a, b, depth):
        """Distinguish a constructor from a chain of stuck data recursors.

        Only the major determines whether a non-K, non-eta enumeration
        recursor can reduce. Follow that edge to a separately certified
        stuck equality eliminator under the lambda, without recursion.
        """
        _need(depth is not None)
        spec, ctors = self.family(domain, 0)
        _, sort = self.signature(domain, 0)
        _need(self.n[sort] == self.type and not self.n[domain][2]
              and not spec["hasEta"] and not spec["isRec"] and not spec["isK"]
              and not spec["isImpredicative"] and spec["hasLargeElim"]
              and len(ctors) == 2)
        for ctor in ctors:
            _need(self.raw.widths[ctor.name] == 0)

        def is_point(term):
            node = self.n[term]
            return (node[0] == "Rigid" and self.nf.rigid_types.get(term) == domain
                    and node[1] in (ctors[0].name, ctors[1].name))

        _need(is_point(a) != is_point(b))
        term = b if is_point(a) else a
        while self.nf.lengths[term] == 4:
            head, (motive, u, v, term) = self.spine(term, 4)
            _, name, levels = self.n[head]
            _need(name in self.raw.recursors and name not in self.raw.mutual
                  and self.raw.recursors[name][0] is spec
                  and levels == (self.z.succ(),)
                  and self.n[motive] == ("Lam", domain, domain)
                  and is_point(u) and is_point(v))

        # Stop at one equality elimination. Its witness must be a rigid
        # local (possibly applied), and its two indices identity vs capture.
        head, (ty, x, _, _, y, major) = self.spine(term, 6)
        _, name, levels = self.n[head]
        _need(name in self.raw.recursors and name not in self.raw.mutual)
        eq = self.raw.recursors[name][0]
        key = ("Rigid", self.raw.name(eq["name"]), levels[1:])
        _need(key in self.nf.ids)
        self.identity(self.nf.ids[key])
        h = self.n[self.nf.heads[major]]
        _need(h[0] == "V" and h[1] < depth + 1
              and self.n[ty] == ("Pi", domain, domain)
              and self.n[x][:2] == self.n[y][:2] == ("Lam", domain)
              and separates_binder(self.nf, self.n[x], self.n[y]))

    def wrapped(self, ty, left, right):
        # C : (A : Type) -> A -> F A. Here A is Prop, so its payload
        # is a proposition as a type, NOT a proof. Inductive heads at
        # the end of matching Pi telescopes stay distinct under every
        # substitution. A mere difference in proof arguments won't do.
        fam, (a,) = self.spine(ty, 1)
        spec, cs = self.family(fam, 1)
        _need(not spec["hasEta"] and len(cs) >= 2 and self.n[a] == self.prop)
        dom, out = self.signature(fam, 1)
        _need(dom == [self.type] and self.n[out] == self.type)
        ctor, (pa, x) = self.spine(left, 2)
        other, (pb, y) = self.spine(right, 2)
        _need(ctor == other and pa == pb == a)
        owner = self.raw.constructors.get(self.n[ctor][1])
        _need(owner is not None and owner[0] == self.n[fam][1])
        dom, out = self.signature(ctor, 2)
        f, (arg,) = self.spine(out, 1)
        _need(dom == [self.type, ("V", 0)] and f == fam and self.n[arg] == ("V", 1))
        for _ in range(8):
            self.nf.budget.tick()
            l, r = self.n[x], self.n[y]
            if l[0] != "Pi" or r[0] != "Pi":
                break
            _need(l[1] == r[1])
            x, y = l[2], r[2]
        l, r = self.n[self.nf.heads[x]], self.n[self.nf.heads[y]]
        _need(l[0] == r[0] == "Rigid" and l[1] != r[1]
              and l[1] in self.raw.families and r[1] in self.raw.families)

    def stuck(self, term, ctx):
        # A saturated singleton eliminator can reduce on a constructor
        # or on convertible indices. Rule out BOTH. No function or
        # projection major whose head could still compute is admitted.
        head, (ty, x, _, _, y, major) = self.spine(term, 6)
        _, name, us = self.n[head]
        _need(name in self.raw.recursors and name not in self.raw.mutual)
        spec, _ = self.raw.recursors[name]
        family = self.raw.name(spec["name"])
        key = ("Rigid", family, us[1:])
        _need(key in self.nf.ids)
        self.identity(self.nf.ids[key])
        h = self.n[self.nf.heads[major]]
        if h[0] == "V":
            _need(h[1] < len(ctx) and ctx[-1-h[1]][1] is None)
        else:
            _need(h[0] == "Rigid" and h[1] in self.known
                  and self.known[h[1]].tag in ("axiom", "thm"))
        if self.n[ty][0] == "Pi":
            self.functions(ty, x, y, len(ctx))
        else:
            self.wrapped(ty, x, y)

    def records(self, ty, x, y):
        # Same checked constructor of an eta product. The second field
        # has a nondependent function type. Unequal applications to a
        # fresh variable witness unequal projections of the records.
        fam, (a, b) = self.spine(ty, 2)
        spec, cs = self.family(fam, 2)
        _need(spec["hasEta"] and spec["hasProjections"] and len(cs) == 1)
        dom, out = self.signature(fam, 2)
        _need(dom == [self.type, self.type] and self.n[out] == self.type)
        ctor, (p, q, u, v) = self.spine(x, 4)
        other, (s, t, w, z) = self.spine(y, 4)
        _need(ctor == other and self.n[ctor][1] == cs[0].name
              and p == s == a and q == t == b and u == w)
        dom, out = self.signature(ctor, 4)
        f, (r, j) = self.spine(out, 2)
        _need(dom == [self.type, self.type, ("V", 1), ("V", 1)]
              and f == fam and self.n[r] == ("V", 3) and self.n[j] == ("V", 2))
        self.functions(b, v, z)

    def types(self, left, right, ctx):
        h, (ty, x, base) = self.spine(left, 3)
        g, (other, y, end) = self.spine(right, 3)
        _need(h == g and ty == other and base == end == y)
        self.identity(h)
        if self.n[ty][0] == "App":
            self.records(ty, x, y)
        else:
            # A stuck eliminator and a nullary constructor at a data
            # type cannot be equal via proof irrelevance or record eta.
            spec, cs = self.family(ty, 0)
            dom, sort = self.signature(ty, 0)
            _need(self.n[sort] == self.type and not spec["hasEta"] and len(cs) >= 2)
            _need(self.n[y][0] == "Rigid" and self.nf.rigid_types.get(y) == ty)
            owner = self.raw.constructors.get(self.n[y][1])
            _need(owner is not None and owner[0] == self.n[ty][1])
            self.stuck(x, ctx)


def certify(run, left, right, ctx):
    budget = run.budget
    if (not budget.pending_k or budget.pending_application or budget.abstracted
            or run.nf.allow_suspension or run.retry_lets or len(ctx) > 96
            or any(ctx[-i-1][1] is not None for i in range(len(ctx)))):
        return
    w = _Witness(run)
    try:
        if right is None:
            w.stuck(left, ctx)
        else:
            w.types(left, right, ctx)
    except _Unknown:
        return
    raise _Apart


def replay(run, decl):
    """One private monomorphic trial. Never reuse its cache or accept it."""
    budget = run.budget
    run.prove_apart = True
    try:
        run.check(decl, ())
    except _Apart:
        return not (budget.pending_application or budget.abstracted)
    except (Decline, Reject, RecursionError):
        pass
    finally:
        budget.peak_nodes = max(budget.peak_nodes, len(run.nf.nodes))
        run.nf.constant = None
    return False
