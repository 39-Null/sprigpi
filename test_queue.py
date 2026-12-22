"""Regression tests for guarded passes, level partitions and branching folds."""
import unittest
from io import BytesIO
from unittest.mock import patch
from kernel import Budget, Pass, PassCache, check
from levels import regions, Spectrum
from sprigpi import decide
from stream import Reader, Reject, Decline
from test_sprigpi import Example
from test_families import install
from test_literals_indices import numbers
from test_recursor import app, lam, translate
from test_scope import suspended


def separate(self, reader, known, budget, zero, decl, values):
    """Request a fallback to individual regions, using a fresh ordinary pass."""
    if isinstance(zero, Spectrum):
        raise Reject("independent region control")
    run = Pass(reader, known, budget, zero)
    run.check(decl, values)
    return run


def chain(depth, mode, nested=True):
    """Binary fold over fresh opaque data, with a matching or different claim."""
    b, t, z, s = numbers()
    e = install(b)

    def assume(name, ty):
        x = e.name(name)
        e.rows.append({"axiom": dict(name=x, levelParams=[], type=ty, isUnsafe=False)})
        return e.const(x)

    op = assume("op", e.pi(t, e.pi(t, t)))
    pred = assume("test", e.pi(t, e.prop))
    func = e.pi(t, t)
    seed = lam("x", t, "x") if mode != "bad" else e.prop
    first = app("ih", "x")
    if nested:
        first = app(e.const(b.rec_name, e.one), lam("arg", t, t),
                    z, lam("u", t, lam("result", t, app(s, "result"))), first)
    branch = app(op, first, app("ih", app(s, "x")))
    step = lam("p", t, lam("ih", func, lam("x", t, branch)))
    expr = app(e.const(b.rec_name, e.one), lam("k", t, func),
               seed, step, e.expr("natVal", str(depth)), z)
    term = translate(e, expr)
    ty = e.app(pred, term)
    witness = assume("witness", ty)
    for j in range(3):
        e.decl("clean%d" % j, t, z)
    e.decl("check", ty if mode == "same" else e.app(pred, z), witness)
    return e


def guarded(count, mode):
    e, body, good, bad = suspended()
    for i in range(count):
        e.decl("plain" + str(i), e.type, e.prop)
        alias = e.decl("guarded" + str(i), good, body)
    if mode == "unrelated":
        e.decl("bad", e.prop, e.prop)
    else:
        e.decl("dependent", good if mode == "same" else bad, e.const(alias))
    return e


class Queue(unittest.TestCase):
    def test_interned_nodes_after_rollback(self):
        zero, _ = next(regions(0))
        budget = Budget()
        run = Pass(Reader(), {}, budget, zero)
        nf = run.nf
        previous = nf.make("V", 0)
        run.typed[1] = previous
        nf.lifts[previous] = (previous, 0)
        mark = run.checkpoint()
        x = nf.make("V", 1)
        for d, size in mark[0]:
            d[("fresh",)] = x
        run.numerals.append(x)
        run.nat_type = run.successor = x
        run.byte_encoding = (x, x)
        budget.pending_k = budget.pending_application = nf.proof_step = True
        steps = budget.steps
        run.rewind(mark)
        self.assertTrue(all(len(d) == size for d, size in mark[0]))
        self.assertEqual(nf.nodes, [("V", 0)])
        self.assertEqual(nf.make("V", 3), x)
        self.assertEqual(nf.nodes[x], ("V", 3))
        self.assertEqual(run.typed, {1: previous})
        self.assertEqual(nf.lifts[previous], (previous, 0))
        self.assertTrue(budget.pending_k and budget.pending_application)
        self.assertEqual(budget.steps, steps + 1)
        self.assertEqual(budget.peak_nodes, 2)
        self.assertFalse(nf.proof_step or run.numerals)
        self.assertIsNone(run.byte_encoding)
        self.assertFalse(hasattr(run, "successor"))

    def test_repeated_guarded_declarations(self):
        for count in (1, 2, 11):
            for mode, expected in [("same", 0), ("unrelated", 1), ("unknown", 2)]:
                raw = guarded(count, mode).bytes()
                code, msg = decide(BytesIO(raw))
                self.assertEqual(code, expected, msg)
                with patch.object(PassCache, "keep", lambda *args: None):
                    self.assertEqual(decide(BytesIO(raw))[0], expected)

    def test_branching_closed_function(self):
        for depth in (1, 2, 8, 18, 35, 10**40):
            for mode in ("same", "bad", "other"):
                e = chain(depth, mode)
                code, msg = decide(BytesIO(e.bytes()))
                expected = 0 if mode == "same" else 1 if mode == "bad" or depth < 16 else 2
                self.assertEqual(code, expected, (depth, mode, msg))
                if expected == 2:
                    budget = Budget()
                    with self.assertRaisesRegex(Decline, "unsupported neutral head"):
                        check(Reader(), BytesIO(e.bytes()), budget)
                    self.assertTrue(budget.pending_application)

    def test_shareable_neutral_branch(self):
        for depth in (16, 17, 28, 36):
            for mode, expected in [("other", 1), ("same", 0)]:
                raw = chain(depth, mode, nested=False).bytes()
                code, msg = decide(BytesIO(raw))
                self.assertEqual(code, expected, (depth, mode, msg))

    def test_uniform_nontrivial_level(self):
        for width in (1, 2, 3, 4):
            e = Example()
            params = [e.name("u"+str(i)) for i in range(width)]
            u = e.level("param", params[-1])
            a = e.expr("sort", e.level("imax", [e.one, u]))
            b = e.expr("sort", e.level("max", [e.one, u]))
            e.decl("wrong", e.pi(a, b), e.lam(a, e.x), params)
            raw = e.bytes()
            code, msg = decide(BytesIO(raw))
            self.assertEqual(code, 1, msg)
            with patch.object(PassCache, "checked", separate):
                self.assertEqual(decide(BytesIO(raw))[0], code)

