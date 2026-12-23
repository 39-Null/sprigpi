"""Generated open folds and equality casts, without external exports."""
from io import BytesIO
import unittest
from unittest.mock import patch

from kernel import Budget
from sprigpi import decide
from test_families import install
from test_literals_indices import numbers
from test_recursor import app, bind, choice, lam, pi, relation, translate


def calculation(n, expected, indexed=False):
    nat, t, zero, succ = numbers()
    e = install(nat)
    rec = e.const(nat.rec_name, e.one)
    num = lambda i: e.expr("natVal", str(i))
    def assume(s, ty):
        key = e.name(s)
        e.rows.append(dict(axiom=dict(name=key, type=ty, levelParams=[], isUnsafe=False)))
        return e.const(key)
    pred = assume("Predicate", e.pi(t, e.prop))
    witness = assume("Witness", e.app(pred, num(expected)))
    step = lam("k", t, lam("v", t, app(succ, "v") if not indexed else
               app(rec, lam("m", t, t), "k", lam("m", t, lam("w", t, app(succ, "k"))), "v")))
    fold = app(rec, lam("k", t, t), "start", step, num(n))
    got = translate(e, app(lam("start", t, fold), num(3)))
    e.decl("answer", e.app(pred, got), witness)
    return e.bytes()


def cast_chain(n, same=False, constant=False):
    eq = relation(True)
    e = install(eq)
    with patch("test_recursor.Example", return_value=e):
        d = choice()
    install(d)
    t = e.const(d.name)
    a, b = [e.const(c["name"]) for c in d.ctors]
    fn = pi("x", t, t)
    ident = lam("x", t, "x")
    capture = lam("x", t, "x" if same else "c")
    rel = e.const(eq.name, e.one)
    htype = pi("c", t, app(rel, fn, capture, ident))
    inner_motive = lam("f", fn, lam("r", app(rel, fn, capture, "f"), t))
    term = app(e.const(eq.rec_name, e.one, e.one), fn, capture, inner_motive,
               a, ident, app("h", "c"))
    for _ in range(n):
        term = app(e.const(d.rec_name, e.one), lam("u", t, t), a, b, term)
    x, y = lam("c", t, term), lam("c", t, a)
    if constant:
        x = y
    claim = app(rel, t, a, a)
    motive = lam("f", fn, lam("r", app(rel, fn, x, "f"), e.prop))
    cast = app(e.const(eq.rec_name, e.one, e.one), fn, x, motive,
               pi("i", t, claim), y, "p")
    prefix = [("h", htype), ("p", app(rel, fn, x, y)), ("v", cast)]
    e.decl("nested", translate(e, bind(prefix, claim)),
           translate(e, bind(prefix, app("v", a), lam)), tag="thm")
    return e.bytes()


class OpenRuns(unittest.TestCase):
    def test_arithmetic(self):
        for n in (4095, 4096, 9000):
            for offset in (0, 1):
                code, msg = decide(BytesIO(calculation(n, n+3+offset)))
                self.assertEqual(code, offset, msg)

    def test_step_reads_predecessor(self):
        for offset in (0, 1):
            code, msg = decide(BytesIO(calculation(4096, 4096+offset, True)))
            self.assertEqual(code, offset, msg)

    def test_budget_high_water(self):
        adaptive, fixed = Budget(None), Budget(12)
        for size in [4096, 4096, 8000, 4096]:
            adaptive.completed_run(size)
            fixed.completed_run(size)
        self.assertEqual(adaptive.limit, 8000*256)
        self.assertEqual(fixed.limit, 12)
        adaptive.completed_run(65536)
        self.assertEqual(adaptive.limit, 4_000_000)

    def test_explicit_limit(self):
        code, msg = decide(BytesIO(calculation(9000, 9003)), 3000)
        self.assertEqual(code, 2)
        self.assertIn("work budget", msg)

    def test_stuck_chain(self):
        for n in (0, 1, 13):
            wire = cast_chain(n)
            code, msg = decide(BytesIO(wire))
            self.assertEqual(code, 1, msg)
            self.assertIn("certified disjoint", msg)
            with patch("apart.replay", return_value=False):
                self.assertEqual(decide(BytesIO(wire))[0], 2)

    def test_equal_indices(self):
        for same, constant in ((True, False), (False, True)):
            code, msg = decide(BytesIO(cast_chain(3, same, constant)))
            self.assertEqual(code, 0, msg)
