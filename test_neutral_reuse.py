"""Scope, metering, rollback and differential tests for neutral application reuse."""
from random import Random
from unittest import TestCase
from unittest.mock import patch
from kernel import Normal, Budget, Pass
from levels import regions
from stream import Reader, Decline


def fixture(adaptive=True):
    nf = Normal(Budget(None if adaptive else 400_000))
    nf.budget.declarations = 256
    nf.raw = Reader()
    return nf


class NeutralReuse(TestCase):
    def test_new_children_required(self):
        nf = fixture()
        x = nf.make("V", 0)
        a = nf.make("Rigid", ("A",), ())
        b = nf.make("Rigid", ("B",), ())
        fa = nf.make("App", x, a)
        self.assertEqual(nf._known_app(x, a), fa)
        self.assertIsNone(nf._known_app(x, b))
        self.assertIsNone(nf._known_app(a, x))
        self.assertIsNone(nf._known_app(fa, a))
        faa = nf.make("App", fa, a)
        self.assertEqual(nf._known_app(fa, a), faa)
        nf.literal_pass = object()
        self.assertIsNone(nf._known_app(fa, a))

    def test_no_redex_or_suspended_head(self):
        nf = fixture()
        x = nf.make("V", 0)
        a = nf.make("Rigid", ("A",), ())
        lam = nf.make("Lam", a, x)
        for head in (lam, nf.make("SuspendedFn", ("f",), ()),
                     nf.make("Deferred", lam, a), nf.make("Proj", ("P",), 0, x)):
            nf.make("App", head, a)
            self.assertIsNone(nf._known_app(head, a))
        self.assertEqual(nf.instantiate(nf.make("App", x, a), lam), a)
        nf.raw.recursors[("R",)] = object()
        nf.raw.quotients.add(("Q",))
        for name in (("R",), ("Q",), ("Nat", "succ")):
            op = nf.make("Rigid", name, ())
            partial = nf.make("App", op, a)
            nf.make("App", partial, a)
            self.assertIsNone(nf._known_app(op, a))
            self.assertIsNone(nf._known_app(partial, a))

    def test_budget_and_rewind(self):
        for adaptive in (True, False):
            nf = fixture(adaptive)
            nf.budget.declarations = 255
            x = nf.make("V", 0)
            a = nf.make("Rigid", ("A",), ())
            lifted = nf.make("App", a, x)
            aa = nf.make("App", a, a)
            self.assertIsNone(nf._known_app(a, a))
            nf.budget.declarations = 256
            self.assertEqual(nf._known_app(a, a), aa if adaptive else None)
            nf.budget.adaptive = False
            nf.budget.limit = nf.budget.steps
            with self.assertRaisesRegex(Decline, "work budget"):
                nf.instantiate(lifted, a)
        zero, _ = next(iter(regions(0)))
        r = Pass(Reader(), {}, Budget(None), zero)
        r.budget.declarations = 256
        x = r.nf.make("V", 0)
        a = r.nf.make("Rigid", ("A",), ())
        mark = r.checkpoint()
        old = r.nf.make("App", x, a)
        self.assertEqual(r.nf._known_app(x, a), old)
        r.rewind(mark)
        self.assertEqual(r.nf.make("App", a, x), old)
        self.assertIsNone(r.nf._known_app(x, a))

    def test_single_and_simultaneous(self):
        nf = fixture()
        variables = [nf.make("V", i) for i in range(2)]
        f, x = variables
        a, b = [nf.make("Rigid", (c,), ()) for c in "AB"]
        fa = nf.make("App", b, a)
        left = nf.make("App", f, a)
        both = nf.make("App", x, f)
        with patch.object(nf, "_apply", side_effect=AssertionError("redundant apply")):
            self.assertEqual(nf.instantiate(left, b), fa)
            self.assertEqual(nf.instantiate_many(both, [b, a]), fa)
        self.assertGreater(nf.budget.steps, 7)

    def test_nested_random_differential(self):
        # Compare normal node graphs, output IDs, pending guards and peaks,
        # not just a count of successful calls.
        def replay(fast):
            rand = Random(5101)
            nf = fixture(fast)
            a,b,c = [nf.make("Rigid", (s,), ()) for s in "ABC"]
            neutral = [a,b,c]
            answer = []
            for _ in range(512):
                arity = rand.randrange(1, 6)
                n = rand.randrange(4)
                term = rand.choice(neutral)
                args = rand.choices(neutral, k=arity)
                variables = [rand.randrange(0, arity + n + 2) for _ in range(5)]
                expected = term
                def var(k):
                    if k < n:
                        return nf.make("V", k)
                    if k >= arity + n:
                        return nf.make("V", k - arity)
                    return args[n - k - 1]
                for k in variables:
                    term = nf.make("App", term, nf.make("V", k))
                    expected = nf.make("App", expected, var(k))
                for _ in range(n):
                    term = nf.make("Lam", a, term)
                    expected = nf.make("Lam", a, expected)
                result = nf.instantiate_many(term, args)
                self.assertEqual(result, expected)
                answer.append(result)
            self.assertFalse(nf.budget.pending_k or nf.budget.pending_application)
            return answer, nf.nodes, nf.budget.steps
        quick, full = replay(True), replay(False)
        self.assertEqual(quick[:2], full[:2])
        self.assertLess(quick[2], full[2])
