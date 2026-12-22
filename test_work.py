"""Credit accounting and open branch contraction in a typed Nat fold."""
from io import BytesIO
from unittest import TestCase

from kernel import Budget
from sprigpi import decide
from stream import Decline
from test_families import install
from test_literals_indices import numbers
from test_recursor import app, lam, translate


def input_term(n, expected, mode):
    nat, t, zero, succ = numbers()
    e = install(nat)
    rec = e.const(nat.rec_name, e.one)
    def num(x):
        return e.expr("natVal", str(x))
    def declared(name, ty):
        key = e.name(name)
        e.rows.append(dict(axiom=dict(name=key, type=ty, levelParams=[], isUnsafe=False)))
        return e.const(key)
    predicate = declared("Q", e.pi(t, e.prop))
    evidence = declared("witness", e.app(predicate, num(expected)))
    result = {"outer": "a", "inner": "b", "prior": "ih",
              "nested": app(lam("c", t, "a"), "b"), "bad": e.type}[mode]
    step = lam("pred", t, lam("ih", t, result))
    fold = app(rec, lam("x", t, t), zero, step, num(n))
    selected = translate(e, app(lam("a", t, lam("b", t, fold)), num(11), num(29)))
    e.decl("consume", e.app(predicate, selected), evidence)
    return e.bytes()


class FileBudgetTests(TestCase):
    def test_short_and_explicit(self):
        for limit, done in [(None, 255), (0, 9999), (31, 9999), (400_000, 1000)]:
            b = Budget(limit)
            b.declarations = done
            b.steps = b.limit
            with self.assertRaisesRegex(Decline, "work budget"):
                b.tick()
            self.assertEqual(b.steps, b.limit + 1)

    def test_credit_and_ceiling(self):
        b = Budget(None)
        self.assertEqual(b.limit, 400_000)
        b.steps = b.limit
        b.declarations = 256
        b.tick()
        self.assertEqual((b.limit, b.steps), (524_288, 400_001))
        b.steps = b.limit
        with self.assertRaises(Decline):
            b.tick()
        b.declarations = 100_000
        b.tick()
        self.assertEqual(b.limit, 4_000_000)
        b.steps = b.limit
        with self.assertRaises(Decline):
            b.tick()

    def test_skip_absent_hypothesis_only(self):
        for n in (1, 15, 65_537, 10**70):
            for kind, true in [("outer", 11), ("inner", 29), ("nested", 11)]:
                for offset in (0, 1):
                    wire = input_term(n, true + offset, kind)
                    code, detail = decide(BytesIO(wire), limit=40_000)
                    self.assertEqual(code, offset, (kind, n, detail))

    def test_live_hypothesis_zero_and_ill_typed_branch(self):
        for kind, n, expected, status in [("prior", 12, 0, 0), ("prior", 12, 11, 1),
                ("outer", 0, 0, 0), ("bad", 0, 0, 1), ("bad", 16, 11, 1)]:
            code, text = decide(BytesIO(input_term(n, expected, kind)))
            self.assertEqual(code, status, (kind, n, text))
