"""Synthetic comparisons on two records and a genuine countdown recursor."""
from io import BytesIO
from unittest import TestCase
from unittest.mock import patch

from folds import stuck_countdown
from sprigpi import decide
from test_families import install
from test_folds import paired_numbers
from test_recursor import Block, app, bind, lam, pi, translate
from test_wire import assume


def second_record(e, t):
    b = Block("Container")
    b.e = e
    b.name = e.name("Container")
    b.rec_name = b.child("rec")
    b.motive = e.name("containerUniverse")
    b.w = e.level("param", b.motive)
    b.out = e.expr("sort", b.w)
    b.spec.update(name=b.name, all=[b.name], type=e.type, hasProjections=True, hasEta=True)
    b.rec.update(name=b.rec_name, all=[b.name], levelParams=[b.motive])
    g = e.const(b.name)
    fields = [("operation", pi("v", t, t))]
    make = e.const(b.constructor("box", [], fields, g))
    case = [("P", pi("obj", g, b.out)),
            ("minor", bind(fields, app("P", app(make, "operation"))))]
    b.rec["type"] = translate(e, bind(case + [("obj", g)], app("P", "obj")))
    b.rule(0, bind(case + fields, app("minor", "operation"), lam))
    install(b)
    return b.name, g, make


def witness(count, mode, *, closed=None, constant=False, forged=False):
    e, t, z, s, rec, pair, f, mk = paired_numbers()
    other, g, box = second_record(e, t)

    def field(family, obj):
        return e.expr("proj", dict(typeName=family, idx=0, struct=obj))

    # F 0 x = x. F (n+1) 0 = 0. F (n+1) (x+1) = F n x.
    ident = lam("x", t, "x")
    n = e.expr("natVal", str(count))
    zero = lam("r", f, z)
    prev = app(field(pair, e.x), app(s, "x") if forged else "x")
    step = lam("x", t, lam("ih", pi("r", f, t), lam("r", f, prev)))
    body = app(rec, lam("i", t, pi("r", f, t)), zero, step, "a", "prev")
    grow = lam("k", t, lam("prev", f, app(mk, lam("a", t, body), "k")))
    history = translate(e, app(rec, lam("i", t, f), app(mk, ident, z), grow, n))
    countdown = field(pair, history)
    # Under the binder the major is stuck. Once instantiated it must
    # reduce, even if both projections have different record types.
    fn = lam("x", t, z) if constant else ident
    obj = app(rec, lam("k", t, f), app(mk, fn, z),
              lam("k", t, lam("old", f, app(mk, fn, "k"))), app(countdown, "n"))
    foreign = app(rec, lam("k", t, g), app(box, fn),
                  lam("k", t, lam("old", g, app(box, fn))), "n")
    lhs = field(pair, translate(e, obj, ("n", "v")))
    rhs = field(other, translate(e, foreign, ("n", "v"))) if "other" in mode else lhs
    left = e.app(lhs, e.x)
    right = e.app(rhs, e.app(s, e.x) if "argument" in mode else e.x)
    pred = assume(e, "Observed", e.pi(t, e.prop))
    # Both expressions bind n, then v. The target also has the proof
    # in scope. Use the same closed functions at the shifted variables.
    def at(expr, n, v):
        return e.app(pred, e.app(e.app(e.lam(t, e.lam(t, expr)), n), v))

    a = e.y
    b = e.expr("bvar", 2)
    if closed is not None:
        a = b = e.expr("natVal", str(closed))
    source, target = at(left, a, e.x), at(right, b, e.y)
    goal = e.pi(t, e.pi(source, target))
    proof = e.lam(t, e.lam(source, e.x))
    if closed is None:
        goal = e.pi(t, goal)
        proof = e.lam(t, proof)
    e.decl("exchange", goal, proof, tag="thm")
    return e.bytes()


class Projections(TestCase):
    def check(self, data, expected, reason=""):
        code, text = decide(BytesIO(data))
        self.assertEqual(expected, code, text)
        self.assertIn(reason, text)

    def test_positive_and_negative(self):
        for k in (34, 524288, 10**67):
            self.check(witness(k, "same"), 0)
            self.check(witness(k, "other"), 1, "distinct blocked projection functions")
            self.check(witness(k, "argument"), 1, "different neutral heads")
            self.check(witness(k, "other argument"), 2)

    def test_closed_substitution(self):
        for count in (34, 100000):
            for n in (0, 5, count+1):
                self.check(witness(count, "other", closed=n), 0)
                self.check(witness(count, "argument", closed=n, constant=True), 0)
                self.check(witness(count, "other argument", closed=n, constant=True), 0)
                self.check(witness(count, "argument", closed=n), 1)

    def test_guard_is_still_authoritative(self):
        def sticky(nf, term):
            nf.budget.pending_application = True
            return stuck_countdown(nf, term)
        with patch("folds.stuck_countdown", side_effect=sticky):
            for mode in ("other", "argument"):
                self.check(witness(51, mode), 2)

    def test_fallback(self):
        with patch("folds.stuck_countdown", return_value=False):
            self.check(witness(41000, "other"), 2)
            self.check(witness(41000, "argument"), 2)

    def test_bad_successor_branch(self):
        for mode in ("other", "argument"):
            self.check(witness(100000, mode, forged=True), 2)

    def test_small_against_eager_reduction(self):
        for n in (4, 32, 33, 34, 52):
            for mode, expected in (("same", 0), ("argument", 1)):
                raw = witness(n, mode)
                self.check(raw, expected)
                with patch("folds.countdown", return_value=None):
                    self.check(raw, expected)

    def test_local_vs_noncanonical(self):
        # The same distinct-record comparison also holds when no
        # countdown is present and the major is a local variable.
        self.check(witness(0, "other"), 1, "distinct blocked projection functions")
        self.check(witness(34, "other", forged=True), 2)
