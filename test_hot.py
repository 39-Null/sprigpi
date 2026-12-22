"""Scope slicing and private higher-kinded proof checks on synthetic exports."""
from io import BytesIO
import random
import unittest
from unittest.mock import patch

from kernel import Budget, Pass
from levels import regions
from sprigpi import decide
from stream import Reader, Reject
from test_recursor import app, bind, lam, pi, translate
from test_sprigpi import Example


def assume(e, name, ty):
    i = e.name(name)
    e.rows.append({"axiom": dict(name=i, type=ty, levelParams=[], isUnsafe=False)})
    return e.const(i)


def transform(mode="id", wrong=False, opaque=False):
    """F, (forall A, C A -> F A), A, C A |-> F A. No injectivity assumed."""
    e = Example()
    kind = e.pi(e.type, e.type)
    c = assume(e, "Container", kind)
    t = e.app(c, e.prop)
    q = assume(e, "left", t)
    r = assume(e, "right", t)
    pred = assume(e, "Predicate", e.pi(t, e.prop))
    h = assume(e, "evidence", e.app(pred, q))
    k = assume(e, "point", e.pi(e.type, e.app(c, e.x)))
    eta = pi("A", e.type, pi("x", app(c, "A"), app("F", "A")))
    ctx = [("F", kind), ("f", eta), ("A", e.type), ("x", app(c, "A"))]
    rhs = app("f", "A", "x" if mode == "id" else app(k, "A"))
    signature = translate(e, bind(ctx, app("F", "A")))
    body = translate(e, bind(ctx, rhs, lam))
    name = e.decl("transfer", signature, body, tag="opaque" if opaque else "def")
    ident = lam("A", e.type, lam("y", app(c, "A"), "y"))

    def test(x):
        return translate(e, app(pred, app(e.const(name), c, ident, e.prop, x)))

    lhs, other = test(q), test(r)
    e.decl("shared", e.pi(lhs, lhs), e.lam(lhs, e.x), tag="thm")
    e.decl("again", e.pi(other, other), e.lam(other, e.x), tag="thm")
    if mode == "id" and not wrong:
        proof = e.decl("force", lhs, h, tag="thm")
        e.decl("after", e.app(pred, q), e.const(proof))
    else:
        e.decl("force", e.pi(lhs, other), e.lam(lhs, e.x), tag="thm")
    return e


def let_descriptor(wrong):
    e = Example()
    q = assume(e, "P", e.prop)
    r = assume(e, "Q", e.prop)
    p = assume(e, "p", q)
    # The *same* raw Pi and #1 nodes are used below two different lets.
    shared = e.pi(e.prop, e.y)
    val = e.lam(e.prop, p)
    e.decl("left", e.let(e.prop, q, shared), val, tag="thm")
    e.decl("right", e.let(e.prop, r if wrong else q, shared), val, tag="thm")
    return e


class ScopedReuse(unittest.TestCase):
    def test_let_assignments_distinguished(self):
        for wrong in (False, True):
            code, msg = decide(BytesIO(let_descriptor(wrong).bytes()))
            self.assertEqual(code, int(wrong), msg)

    def test_mask_through_binders(self):
        e = Example()
        term = e.let(e.prop, e.y, e.lam(e.prop, e.app(e.x, e.expr("bvar", 5))))
        e.decl("dummy", e.type, e.prop)
        reader = Reader()
        list(reader.read(BytesIO(e.bytes())))
        run = Pass(reader, {}, Budget(), next(iter(regions(0)))[0])
        nf = run.nf
        anchor = nf.make("V", 0)
        closed = nf.make("Sort", run.zero)
        plain = ((closed, None),) * 6
        self.assertEqual(run._scope(term, plain)[0], (1 << 1) | (1 << 3))
        # The domain at #1 reads #2. Its assignment there reads #4.
        ctx = list(plain)
        ctx[-2] = anchor, None
        ctx[-3] = closed, nf.make("V", 1)
        key = run._scope(term, tuple(ctx))
        self.assertEqual(key[0], 30)
        ctx[-6] = closed, closed
        self.assertEqual(run._scope(term, tuple(ctx)), key)
        ctx[-5] = closed, closed
        self.assertNotEqual(run._scope(term, tuple(ctx)), key)

    def test_dependency_closure(self):
        rng = random.Random(7745)
        e = Example()
        exprs = [e.expr("bvar", i) for i in range(33)]
        e.decl("dummy", e.type, e.prop)
        reader = Reader()
        list(reader.read(BytesIO(e.bytes())))
        run = Pass(reader, {}, Budget(), next(iter(regions(0)))[0])
        nf = run.nf
        closed = nf.make("Sort", run.zero)
        for _ in range(100):
            width = rng.randrange(3, 33)
            slots, links = [], []
            for j in range(width):
                parents = [rng.randrange(j+1) for _ in range(2)]
                links.append({k for k in parents if k < j})
                slots.append(tuple(nf.make("V", j-1-k) if k < j else closed for k in parents))
            start = rng.randrange(width)
            live = {start}
            for j in range(start, -1, -1):
                if j in live:
                    live.update(links[j])
            key = run._scope(exprs[width-1-start], tuple(slots))
            self.assertEqual(key[0], sum(1 << (width-1-j) for j in live))
        wide = ((closed, None),) * 33
        self.assertEqual(run._scope(exprs[32], wide), wide)


class PrivateMaps(unittest.TestCase):
    def test_private_and_retry(self):
        calls = []
        original = Pass.check

        def trace(run, decl, values):
            if decl.tag == "thm":
                calls.append((decl.name[-1], run.keep_maps, run))
            return original(run, decl, values)

        with patch.object(Pass, "check", trace):
            code, msg = decide(BytesIO(transform().bytes()))
        self.assertEqual(code, 0, msg)
        self.assertEqual([(n, flag) for n, flag, _ in calls],
                         [("shared", True), ("again", True), ("force", True), ("force", False)])
        self.assertIs(calls[0][2], calls[1][2])
        self.assertIsNot(calls[0][2], calls[-1][2])

    def test_noninjective_and_wrong_terms(self):
        for e, expected in ((transform("constant"), 0), (transform(wrong=True), 1),
                            (transform(opaque=True), 1)):
            code, msg = decide(BytesIO(e.bytes()))
            self.assertEqual(code, expected, msg)

    def test_failed_private_guard_discarded(self):
        original = Pass.check
        records = []

        def fail(run, decl, values):
            if decl.name[-1] == "force":
                budget = run.budget
                if run.keep_maps:
                    budget.tick()
                    budget.pending_application = budget.pending_k = True
                    records.append((run, budget.steps))
                    raise Reject("uncertain without unfolding")
                self.assertFalse(budget.pending_application or budget.pending_k)
                self.assertEqual(budget.steps, records[-1][1])
                self.assertIsNot(run, records[-1][0])
            return original(run, decl, values)

        with patch.object(Pass, "check", fail):
            code, msg = decide(BytesIO(transform(wrong=True).bytes()))
        self.assertEqual(code, 1, msg)
        self.assertEqual(len(records), 1)


if __name__ == "__main__":
    unittest.main()

