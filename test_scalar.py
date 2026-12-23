"""Closed scalar fields in record-valued folds."""
from io import BytesIO
import unittest
from unittest.mock import patch
from test_folds import paired_numbers
from test_recursor import app, lam, translate
from sprigpi import decide


def example(kind, n, expected):
    e, t, z, succ, rec, pair, f, mk = paired_numbers(scalar=True)

    def literal(k):
        return e.expr("natVal", str(k))

    def field(obj, i=0):
        return e.expr("proj", dict(typeName=pair, idx=i, struct=obj))

    prev = field(e.x, int(kind == "wrong_field"))
    zero_case = literal(1) if kind in ("toggle", "wrong_field") else z
    change = app(rec, lam("i", t, t), zero_case, lam("i", t, lam("r", t, z)), prev)
    if kind == "identity":
        change = prev
    if kind == "index":
        change = "k"
    step = lam("k", t, lam("prev", f, app(mk, change, "k")))
    fold = translate(e, app(rec, lam("i", t, f), app(mk, literal(1), z), step, literal(n)))

    def assume(name, ty):
        ref = e.name(name)
        e.rows.append(dict(axiom=dict(name=ref, type=ty, levelParams=[], isUnsafe=False)))
        return e.const(ref)

    predicate = assume("Check", e.pi(t, e.prop))
    witness = assume("Witness", e.app(predicate, literal(expected)))
    e.decl("conclusion", e.app(predicate, field(fold)), witness)
    return e.bytes()


class Scalar(unittest.TestCase):
    def test_failed_retry_preserves_the_original_guards(self):
        from types import SimpleNamespace
        from kernel import Budget, Pass, PassCache
        from stream import Decline, Reject
        budget, cache = Budget(), PassCache()
        mark = object()

        def blocked(*args):
            budget.delay(mark, 1)
            budget.saw_delayed_projection = True
            raise Decline("original")

        def fail(*args):
            budget.tick()
            budget.pending_k = budget.abstracted = True
            budget.delay(mark, 2)
            raise Reject("trial")

        with patch.object(cache, "_ordinary", blocked), patch.object(Pass, "check", fail):
            with self.assertRaisesRegex(Decline, "original"):
                cache.checked(None, {}, budget, None, SimpleNamespace(tag="thm", params=()), ())
        self.assertTrue(budget.pending_application)
        self.assertEqual(budget.delays, ((mark, 1),))
        self.assertFalse(budget.pending_k or budget.abstracted)
        self.assertEqual(budget.steps, 1)

    def test_constant_and_identity(self):
        for kind, answer in (("settle", 0), ("identity", 1)):
            for n in (4, 10**33):
                v = example(kind, n, answer)
                self.assertEqual(decide(BytesIO(v))[0], 0)
                self.assertNotEqual(decide(BytesIO(example(kind, n, 1-answer)))[0], 0)
                if n > 8192:
                    with patch("folds.fixed_projection", return_value=None):
                        self.assertEqual(decide(BytesIO(v))[0], 2)

    def test_independent_step_uses_actual_predecessor(self):
        # No recursive dependency. Ordinary reduction takes one step.
        n = 10**30
        for value in (0, 1, n-1):
            self.assertEqual(decide(BytesIO(example("index", n, value)))[0], int(value != n-1))

    def test_dependencies_and_cycles(self):
        for kind in ("wrong_field", "toggle"):
            for value in (0, 1):
                code, msg = decide(BytesIO(example(kind, 10**30, value)))
                self.assertEqual(code, 2, (kind, msg))
