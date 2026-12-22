"""Independent visible-prefix and compact-countdown conversion controls."""
from io import BytesIO
from unittest import TestCase
from unittest.mock import patch

from sprigpi import decide
from test_conversion import app, lam, pi, translate, transport
from test_folds import paired_numbers
from test_wire import assume


def example(n, skip=0, *, explicit=False, alter=None, reverse=False):
    e, t, z, s, rec, pair, frame, mk = paired_numbers()
    lit = lambda k: e.expr("natVal", str(k))

    def field(value):
        return e.expr("proj", dict(typeName=pair, idx=0, struct=value))

    def layer(x, r, changed=None):
        out = pi("r", frame, t)
        stop = lam("r", frame, lit(3 if changed == "zero" else 2))
        pred = app(s, "i") if changed == "step" else "i"
        next_fn = lam("i", t, lam("ih", out, lam("r", frame, app(field(e.x), pred))))
        return app(rec, lam("i", t, out), stop, next_fn, x, r)

    def fold(size, changed=None):
        initial = lam("x", t, app(s, "x") if changed == "seed" else "x")
        first = app(mk, initial, z)
        fn = lam("x", t, layer("x", "old"))
        step = lam("i", t, lam("old", frame, app(mk, fn, "i")))
        return translate(e, app(rec, lam("i", t, frame), first, step, lit(size)))

    arg = "x"
    for _ in range(skip):
        arg = app(s, arg)
    left = app(field(fold(n)), arg)
    if explicit:
        previous = fold(n-1, alter)
        if alter == "field":
            previous = app(mk, field(previous), lit(n+7))
        right = layer(arg, previous, alter)
    else:
        remaining = n-skip+int(alter == "depth")
        right = app(field(fold(remaining, alter)), "y" if alter == "variable" else "x")
    if reverse:
        left, right = right, left
    observe = assume(e, "CheckResult", e.pi(t, e.prop))
    transport(e, [("x", t), ("y", t)], app(observe, left), app(observe, right))
    return e.bytes()


class CountdownConversion(TestCase):
    def check(self, raw, expected, **opts):
        status, text = decide(BytesIO(raw), **opts)
        self.assertIn(status, expected, text)
        return text

    def test_first_step(self):
        for n in (32, 33, 34, 67, 10**80):
            for rev in (False, True):
                self.check(example(n, explicit=True, reverse=rev), {0})

    def test_partial_open_cancellation(self):
        for n, k in ((33, 1), (35, 2), (65, 33), (66, 33), (10**80, 17)):
            for rev in (False, True):
                self.check(example(n, k, reverse=rev), {0})

    def test_do_not_erase_record_under_local_split(self):
        for change in ("zero", "step", "seed", "field"):
            for n in (33, 34, 67):
                self.check(example(n, explicit=True, alter=change), {1, 2})

    def test_concrete_branch_can_discard_unused_field(self):
        for n in (33, 34, 10**80):
            for change in ("zero", "field"):
                self.check(example(n, 1, explicit=True, alter=change), {0})

    def test_keep_residual_call(self):
        for change in ("depth", "seed", "variable"):
            for n, k in ((33, 1), (68, 34), (10**80, 15)):
                self.check(example(n, k, alter=change), {1, 2})

    def test_compare_to_small_eager_terms(self):
        for n in (31, 32, 33, 34, 41):
            for k in (0, 1, 4):
                raw = example(n, k, explicit=(k==0))
                self.check(raw, {0})
                with patch("folds.countdown", return_value=None):
                    self.check(raw, {0})

    def test_budget_still_applies(self):
        raw = example(10**80, 3)
        self.assertIn("work budget", self.check(raw, {2}, limit=100))
