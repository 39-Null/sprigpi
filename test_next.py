"""Standalone controls for countdown comparison, weakening and dependencies."""
from io import BytesIO
import unittest
from unittest.mock import patch

from kernel import Budget, Normal
from sprigpi import decide
from test_folds import paired_numbers
from test_sprigpi import Example
from test_recursor import app, lam, pi, translate


def compare_program(n, x, answer, *, forged=False, open_count=False, constant=False):
    """Build F (n+1) (m+1) = F n m, with F 0 m = m+1 or 7."""
    e, t, z, s, rec, pair, f, mk = paired_numbers()
    literal = lambda k: e.expr("natVal", str(k))

    def proj(obj):
        return e.expr("proj", dict(typeName=pair, idx=0, struct=obj))

    first = lam("a", t, literal(7) if constant else app(s, "a"))
    zero = lam("record", f, literal(4))
    # A forged branch passes the entire successor, not its predecessor.
    previous = app(proj(e.x), app(s, "pred") if forged else "pred")
    branch = lam("pred", t, lam("ih", pi("obj", f, t), lam("record", f, previous)))
    case = app(rec, lam("i", t, pi("obj", f, t)), zero, branch, "a", "prev")
    step = lam("k", t, lam("prev", f, app(mk, lam("a", t, case), "k")))
    count = literal(n)
    if open_count:
        count = e.x
        for _ in range(n):
            count = e.app(s, count)
    record = translate(e, app(rec, lam("k", t, f), app(mk, first, z), step, count))
    fn = proj(record)
    if open_count:
        fn = e.app(e.lam(t, fn), literal(2))
    term = e.app(fn, literal(x))

    def axiom(name, ty):
        ref = e.name(name)
        e.rows.append(dict(axiom=dict(name=ref, type=ty, levelParams=[], isUnsafe=False)))
        return e.const(ref)

    pred = axiom("Predicate", e.pi(t, e.prop))
    given = axiom("premise", e.app(pred, literal(answer)))
    e.decl("use", e.app(pred, term), given)
    return e.bytes()


class Next(unittest.TestCase):
    def test_both_sides_of_boundary(self):
        for n in (32, 33, 38):
            for x in (n-1, n, n+1):
                for wrong in (0, 1):
                    y = 4 if n > x else x-n+1
                    raw = compare_program(n, x, y + wrong)
                    fast = decide(BytesIO(raw))
                    with patch("folds.countdown", return_value=None):
                        slow = decide(BytesIO(raw))
                    self.assertEqual(fast[0], wrong, fast)
                    self.assertEqual(slow[0], wrong, slow)

    def test_open_tail_instantiates(self):
        for x in (0, 33, 34, 35, 40):
            expected = 4 if x < 35 else x-35+1
            for wrong in (0, 1):
                code, msg = decide(BytesIO(compare_program(33, x, expected + wrong, open_count=True)))
                self.assertEqual(code, wrong, msg)

    def test_forged_successor_argument(self):
        for answer, wanted in ((6, 0), (4, 1)):
            code, msg = decide(BytesIO(compare_program(37, 5, answer, forged=True)))
            self.assertEqual(code, wanted, msg)

    def test_large_tail(self):
        n = 10**60
        for x, expected in [(n-1, 4), (n, 7), (n+17, 7)]:
            for wrong in (0, 1):
                raw = compare_program(n, x, expected + wrong, constant=True)
                code, msg = decide(BytesIO(raw))
                self.assertEqual(code, wrong, msg)

    def test_weakening_composition(self):
        nf = Normal(Budget())
        for idx in (0, 1, 3, 64, 127, 128, 250):
            for a, b in [(1, 1), (2, 7), (96, 47)]:
                raw = nf.make("V", idx)
                up = nf.lift(nf.lift(raw, a), b)
                self.assertEqual(nf.nodes[up], ("V", idx+a+b))
                self.assertEqual(nf.instantiate(up, raw), nf.lift(raw, a+b-1))

    def test_partial_dependency(self):
        for mode in ("partial", "unsafe"):
            e = Example()
            hidden = e.decl("shadow", e.type, e.prop)
            e.rows[-1]["def"]["safety"] = mode
            self.assertEqual(decide(BytesIO(e.bytes()))[0], 2)
            e.decl("use", e.type, e.const(hidden))
            self.assertEqual(decide(BytesIO(e.bytes()))[0], 1)

    def test_literal_requires_real_family(self):
        e = Example()
        text = e.expr("strVal", "abc")
        e.decl("test", e.type, text)
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 1)

    def test_unused_local_still_checks_argument(self):
        for error in (False, True):
            e = Example()
            # Under A, x : A the inner function returns x. Its type
            # refers to the outer A but does not depend on its argument.
            term = e.lam(e.type, e.lam(e.x, e.app(e.lam(e.type, e.y), e.type if error else e.prop)))
            e.decl("use", e.pi(e.type, e.pi(e.x, e.y)), term)
            code, msg = decide(BytesIO(e.bytes()))
            self.assertEqual(code, int(error), msg)
