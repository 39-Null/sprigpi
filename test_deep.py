"""Depth, scoping and failure behavior for iterative traversal."""
from io import BytesIO
import unittest

from kernel import Budget, Normal
from sprigpi import decide
from test_sprigpi import Example
from test_literals_indices import numbers
from test_families import install
from test_recursor import app, lam, translate


def chain(depth, wrong=False):
    e = Example()
    identity = e.lam(e.type, e.x)
    arg = e.type if wrong else e.prop
    for _ in range(depth):
        arg = e.app(identity, arg)
    e.decl("deep", e.type, arg)
    return e.bytes()


class StackChecks(unittest.TestCase):
    def test_deep_right_argument(self):
        self.assertEqual(decide(BytesIO(chain(2400)))[0], 0)

    def test_error_at_deepest_argument(self):
        self.assertEqual(decide(BytesIO(chain(2400, True)))[0], 1)

    def test_budget_cannot_be_bypassed(self):
        for wrong in [True, False]:
            code, msg = decide(BytesIO(chain(2400, wrong)), limit=1000)
            self.assertEqual(code, 2, msg)
            self.assertIn("work budget", msg)

    def test_explicit_structural_bound(self):
        for bad in [False, True]:
            code, msg = decide(BytesIO(chain(17000, bad)))
            self.assertEqual(code, 2)
            self.assertIn("depth budget", msg)

    def test_shift_and_restore_deep_neutral(self):
        nf = Normal(Budget())
        leaf = head = nf.make("V", 0)
        t = leaf
        for _ in range(2500):
            t = nf.apply(head, t)
        raised = nf.lift(t, 2)
        self.assertEqual(nf.need[raised], 3)
        once = nf.instantiate(raised, leaf)
        twice = nf.instantiate(once, leaf)
        self.assertEqual(nf.need[once], 2)
        self.assertEqual(twice, t)

    def test_recursive_branch_and_base_do_not_alias(self):
        b, t, z, _ = numbers()
        e = install(b)
        for i in (512, 0, 319):
            arg = e.expr("natVal", str(i))
            motive = lam("n", t, e.type)
            step = lam("n", t, lam("ih", e.type, t))
            ty = translate(e, app(e.const(b.rec_name, e.level("succ", e.one)),
                                  motive, e.prop, step, arg))
            e.decl("proof"+str(i), ty, z if i else e.pi(e.prop, e.x))
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 0)
        e.decl("wrong", ty, e.prop)
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 1)
