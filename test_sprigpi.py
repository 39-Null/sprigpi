"""Ordinary examples built independently of the Arena's data."""
from io import BytesIO
import json
from itertools import product
import random
import unittest

from kernel import Budget, Normal
from levels import regions
from sprigpi import decide


class Example:
    """A tiny NDJSON writer used exclusively by tests."""

    def __init__(self, version="3.2.0"):
        self.rows = [{"meta": {"format": {"version": version},
                              "lean": {"version": "synthetic", "githash": ""},
                              "exporter": {"name": "Example", "version": "1"}}}]
        self.next = {"in": 1, "il": 1, "ie": 0}
        self.one = self.level("succ", 0)
        self.prop = self.expr("sort", 0)
        self.type = self.expr("sort", self.one)
        self.x = self.expr("bvar", 0)
        self.y = self.expr("bvar", 1)

    def node(self, index, kind, value):
        i = self.next[index]
        self.next[index] += 1
        self.rows.append({index: i, kind: value})
        return i

    def name(self, s):
        return self.node("in", "str", {"pre": 0, "str": s})

    def level(self, kind, value):
        return self.node("il", kind, value)

    def expr(self, kind, value):
        return self.node("ie", kind, value)

    def pi(self, d, b):
        return self.expr("forallE", dict(name=0, type=d, body=b, binderInfo="default"))

    def lam(self, d, b):
        return self.expr("lam", dict(name=0, type=d, body=b, binderInfo="default"))

    def app(self, f, x):
        return self.expr("app", dict(fn=f, arg=x))

    def let(self, d, x, b):
        return self.expr("letE", dict(name=0, type=d, value=x, body=b, nondep=False))

    def const(self, n, *us):
        return self.expr("const", dict(name=n, us=us))

    def decl(self, title, ty, val, params=(), tag="def"):
        n = self.name(title)
        row = dict(name=n, type=ty, value=val, levelParams=params, all=[n])
        if tag == "def":
            row.update(safety="safe", hints="abbrev")
        if tag == "opaque":
            row["isUnsafe"] = False
        self.rows.append({tag: row})
        return n

    def identity(self):
        u = self.name("u")
        sort = self.expr("sort", self.level("param", u))
        return self.decl("identity", self.pi(sort, self.pi(self.x, self.y)),
                         self.lam(sort, self.lam(self.x, self.x)), (u,))

    def bytes(self):
        return b"".join((json.dumps(r, separators=(",", ":")) + "\n").encode() for r in self.rows)


class Typing(unittest.TestCase):
    def setUp(self):
        self.e = Example()

    def verdict(self, code, text="", **options):
        result, message = decide(BytesIO(self.e.bytes()), **options)
        self.assertEqual(code, result, message)
        self.assertIn(text, message)

    def test_propositional_specialization(self):
        e = self.e
        identity = e.identity()
        claim = e.pi(e.prop, e.pi(e.x, e.y))
        proof = e.decl("reflexive", claim, e.const(identity, 0), tag="thm")
        e.decl("again", claim, e.const(proof), tag="thm")
        self.verdict(0, "3 declarations, 4 regions")

    def test_type_specialization(self):
        e = self.e
        generic = e.const(e.identity(), e.one)
        statement = e.pi(e.prop, e.x)
        result = e.app(e.app(generic, e.prop), statement)
        e.decl("proposition", e.prop, result)
        self.verdict(0)

    def test_let_type_alias(self):
        e = self.e
        x = e.let(e.type, e.prop, e.let(e.x, e.pi(e.prop, e.x), e.x))
        e.decl("aliased", e.prop, x)
        self.verdict(0)

    def test_universe_max_and_imax(self):
        e = self.e
        names = [e.name("u"), e.name("v")]
        u, v = (e.level("param", n) for n in names)
        left = e.level("imax", [u, e.level("succ", v)])
        right = e.level("max", [e.level("succ", v), u])
        e.decl("unconditional", e.expr("sort", e.level("succ", right)), e.expr("sort", left), names)
        self.verdict(0, "4 regions")

    def test_universe_equality_must_hold_everywhere(self):
        e = self.e
        p = e.name("u")
        u = e.level("param", p)
        # Sort u has type Sort (u+1), which is Type only when u = 0.
        e.decl("tooSmall", e.type, e.expr("sort", u), (p,))
        self.verdict(1, "different universe")

    def test_bad_argument(self):
        e = self.e
        endo = e.lam(e.prop, e.x)
        e.decl("mismatch", e.prop, e.app(endo, e.type))
        self.verdict(1, "different universe")

    def test_theorem_requires_proposition(self):
        e = self.e
        e.decl("sort", e.type, e.prop, tag="thm")
        self.verdict(1, "theorem statement")

    def test_opaque_value_can_be_reused(self):
        e = self.e
        n = e.decl("carrier", e.type, e.prop, tag="opaque")
        e.decl("carrierAgain", e.type, e.const(n))
        self.verdict(0)

    def test_opaque_value_does_not_unfold(self):
        e = self.e
        n = e.decl("carrier", e.type, e.prop, tag="opaque")
        e.decl("opaqueMismatch", e.const(n), e.pi(e.prop, e.x))
        self.verdict(1, "incompatible type heads")

    def test_unsupported_assumption(self):
        e = self.e
        ax = dict(name=e.name("hypothesis"), type=e.prop, levelParams=[], isUnsafe=False)
        e.rows.append({"axiom": ax})
        self.verdict(2, "unsupported declaration")

    def test_budget(self):
        self.e.identity()
        self.verdict(2, "budget", limit=1)

    def test_both_export_versions(self):
        for version in ("3.1.0", "3.2.0"):
            self.e = Example(version)
            self.e.identity()
            self.verdict(0)


class Normalization(unittest.TestCase):
    def test_crossing_a_binder_preserves_the_outer_variable(self):
        nf = Normal(Budget())
        z, _ = next(regions(0))
        d = nf.make("Sort", z)
        x = nf.make("V", 0)
        y = nf.make("V", 1)
        const = nf.make("Lam", d, nf.make("Lam", d, y))
        # ((fun a b => a) x) = (fun b => x), with x from outside the term.
        self.assertEqual(nf.apply(const, x), nf.make("Lam", d, y))

    def test_substitution_can_expose_another_redex(self):
        nf = Normal(Budget())
        z, _ = next(regions(0))
        p = nf.make("Sort", z)
        typ = nf.make("Sort", z.succ())
        x = nf.make("V", 0)
        ident = nf.make("Lam", typ, x)
        f = nf.make("Lam", nf.make("Pi", typ, typ), nf.apply(x, p))
        self.assertEqual(nf.apply(f, ident), p)


class Universes(unittest.TestCase):
    def test_symbolic_levels_against_direct_arithmetic(self):
        # Compute both ways, using plain integer arithmetic as a finite oracle.
        rng = random.Random(1341)
        instructions = [(rng.randrange(3), rng.randrange(i), rng.randrange(i))
                        for i in range(4, 132)]
        for zero, env in regions(3):
            symbolic = [zero, *env]
            for tag, i, j in instructions:
                x, y = symbolic[i], symbolic[j]
                symbolic.append((x.succ(), x.join(y), x.imax(y))[tag])
            for slack in product((0, 1, 4, 1000), repeat=3):
                direct = [0, *(0 if u.zero else 1 + k for u, k in zip(env, slack))]
                for tag, i, j in instructions:
                    a, b = direct[i], direct[j]
                    direct.append((a + 1, max(a, b), 0 if b == 0 else max(a, b))[tag])
                for form, actual in zip(symbolic, direct, strict=True):
                    terms = [n + s for n, s in zip(form.offsets, slack) if n]
                    self.assertEqual(max([form.floor, *terms]), actual)
                    self.assertEqual(form.zero, actual == 0)


if __name__ == "__main__":
    unittest.main()
