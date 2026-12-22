"""Independent generated tests for application spines and replay."""
from io import BytesIO
import unittest
from kernel import Budget, Normal
from stream import Decline
from sprigpi import decide
from test_sprigpi import Example
from test_recursor import choice, app, lam, translate
from test_families import install


def nested_id(count, wrong=False):
    """Every second binder depends on the immediately preceding type."""
    e = Example()
    form = e.lam(e.type, e.lam(e.x, e.x))
    ty = e.pi(e.type, e.pi(e.x, e.y))
    for _ in range(count-1):
        form = e.lam(e.type, e.lam(e.x, form))
        ty = e.pi(e.type, e.pi(e.x, ty))
    ref = e.decl("last", ty, form)
    term = e.const(ref)
    for i in range(count):
        term = e.app(e.app(term, e.prop), e.prop if wrong and i == count//2 else e.pi(e.prop, e.x))
    e.decl("use", e.prop, term)
    return e


class Lift(unittest.TestCase):
    def test_pi_windows(self):
        for size in (1, 2, 5, 6, 7, 15, 33, 46):
            for wrong in (True, False):
                e = nested_id(size, wrong)
                code, msg = decide(BytesIO(e.bytes()))
                self.assertEqual(code, int(wrong), msg)

    def test_no_missing_live_slot(self):
        nf = Normal(Budget())
        for index in (0, 1, 2, 6, 11):
            live = nf.make("V", index)
            with self.assertRaises(Decline):
                nf.instantiate_many(live, (None,) * (index+1))

    def test_discarded_branch_checked(self):
        b = choice()
        e = install(b)
        t = e.const(b.name)
        ctor = e.const(b.ctors[0]["name"])
        # The major chooses the first case. Its sibling is ill-typed.
        node = app(e.const(b.rec_name, e.one), lam("k", t, t), ctor, e.type, ctor)
        e.decl("bad", t, translate(e, node))
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 1)

    def test_let_under_lambda_replayed(self):
        for wrong in (True, False):
            e = Example()
            body = e.lam(e.type, e.let(e.type, e.x, e.lam(e.type, e.y)))
            ref = e.decl("first", e.pi(e.type, e.pi(e.type, e.type)), body)
            result = e.app(e.app(e.const(ref), e.prop), e.pi(e.prop, e.prop))
            e.decl("use", e.pi(result, e.pi(e.prop, e.prop) if wrong else e.prop),
                   e.lam(result, e.x))
            code, msg = decide(BytesIO(e.bytes()))
            self.assertEqual(code, int(wrong), msg)

    def test_missing_literal_carrier(self):
        e = Example()
        e.decl("bytes", e.type, e.expr("byteArrayVal", "00ff"))
        code, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(code, 2, msg)
        self.assertIn("missing byte literal family", msg)

    def test_duplicate_spine_argument(self):
        nf = Normal(Budget())
        value = nf.make("V", 0)
        for depth in (0, 1, 8, 130):
            v = nf.make("V", depth+1)
            node = nf.make("App", v, v)
            for _ in range(depth):
                node = nf.make("Pi", value, node)
            actual = nf.instantiate_many(node, (value, value))
            expected = nf.instantiate(nf.instantiate(node, value), value)
            self.assertEqual(actual, expected)
