"""Boundary tests for scratch conversion and sparse simultaneous substitution."""
import unittest
from unittest.mock import patch
from byte_literals import checked_table
from kernel import Budget, Normal
from stream import Decline


class Arena:
    """Minimal arena to inject faults at the export boundary only."""
    def __init__(self, raw=None, known=None, budget=None, zero=None):
        self.budget = budget or Budget()
        self.nf = Normal(self.budget)
        self.nf.allow_suspension = True
        self.raw, self.known, self.zero = raw, known, zero

    def constant(self, name, us):
        return self.nf.make("Rigid", name, us), None

    def literal(self, n):
        return self.constant(("literal", n), ())


def table(arena, *args):
    a = arena.constant(("ctor",), ())[0]
    b = arena.literal(5)[0]
    arena.budget.pending_application = True
    arena.budget.pending_k = True
    arena.nf.proof_step = True
    return (arena.nf.apply(a, b),) * 256


class Compact(unittest.TestCase):
    def test_flags_and_independent_identifiers(self):
        for pending in (False, True):
            r = Arena()
            r.budget.pending_application = pending
            for i in range(17):
                r.nf.make("V", i)
            with patch("byte_literals.conversion", table):
                values = checked_table(r, ())
            self.assertEqual(r.budget.pending_application, pending)
            self.assertTrue(r.budget.pending_k)
            self.assertTrue(r.nf.proof_step)
            self.assertEqual(values, (r.nf.apply(r.constant(("ctor",), ())[0],
                                                 r.literal(5)[0]),) * 256)
            self.assertGreater(r.budget.steps, 256)

    def test_hidden_delayed_or_open_proof(self):
        for kind in ["Deferred", "Shift", "V", "Proj", "Lam", "History"]:
            r = Arena()
            def corrupt(q, *args):
                data = list(table(q))
                a = data[0]
                h = q.nf.make(kind, a, a, -100) if kind in ("Shift", "History") else (
                    q.nf.make(kind, ("x",), 0, a) if kind == "Proj" else
                    q.nf.make(kind, 0) if kind == "V" else q.nf.make(kind, a, a))
                data[-1] = q.nf.apply(a, q.nf.apply(a, h))
                return data
            with patch("byte_literals.conversion", corrupt):
                with self.assertRaisesRegex(Decline, "incomplete byte graph"):
                    checked_table(r, ())
            self.assertTrue(r.budget.pending_application)
            self.assertFalse(r.nf.nodes)

    def test_same_work_limit(self):
        r = Arena(budget=Budget(120))
        with patch("byte_literals.conversion", table):
            with self.assertRaisesRegex(Decline, "work budget"):
                checked_table(r, ())
        self.assertEqual(r.budget.steps, 121)
        self.assertFalse(r.nf.nodes)

    def test_mask_offsets_and_arity(self):
        nf = Normal(Budget())
        v = [nf.make("V", i) for i in range(131)]
        t = nf.make("Pi", v[2], v[2])
        self.assertEqual(nf.instantiate_many(t, v[8:11]), nf.make("Pi", v[8], v[10]))
        before = len(nf.multi)
        self.assertEqual(nf.instantiate_many(t, (v[8], v[9], v[11])), nf.make("Pi", v[8], v[10]))
        self.assertEqual(before, len(nf.multi))
        self.assertEqual(nf.instantiate_many(t, (v[8], v[10], v[11])), nf.make("Pi", v[8], v[11]))
        self.assertEqual(nf.instantiate_many(v[130], v[1:4]), v[127])
        self.assertEqual(nf.instantiate_many(v[130], v[1:5]), v[126])

