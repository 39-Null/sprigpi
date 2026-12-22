"""On-demand lets, scoped callbacks, and separately checked applications."""
from io import BytesIO
from unittest.mock import patch
import unittest

from kernel import Budget, Pass, PassCache, check
from sprigpi import decide
from stream import Reader
from test_families import install
from test_literals_indices import numbers
from test_sprigpi import Example
from test_recursor import Block, app, bind, lam, pi, translate


def assume(e, name, ty):
    ref = e.name(name)
    e.rows.append({"axiom": dict(name=ref, levelParams=[], type=ty, isUnsafe=False)})
    return e.const(ref)


def let_case(depth, variant):
    e = Example()
    # A dependent identity whose domain refers to the nearest assignment.
    inner = e.lam(e.x, e.x)
    if variant == "bad_body":
        inner = e.app(e.prop, e.x)
    for i in range(depth):
        x = e.type if variant == "bad_rhs" and i == depth//2 else e.prop
        inner = e.let(e.type, x, inner)
    target = e.pi(e.prop, e.type if variant == "bad_target" else e.prop)
    e.decl("dependent", target, inner)
    return e


def prelude(size, malformed=False, wrong=False):
    b, t, z, s = numbers()
    e = install(b)
    a = e.expr("natVal", str(size))
    f = e.pi(t, t)

    def build(label, body):
        fn = e.lam(t, e.let(t, a, body))
        return e.const(e.decl(label, f, fn))
    one = build("project", e.type if malformed else e.y)
    two = build("successor", e.app(s, e.y))
    consumer = assume(e, "consume", e.pi(e.pi(t, e.prop) if wrong else f, f))
    pred = assume(e, "pred", e.pi(t, e.prop))
    return e, t, z, s, one, two, consumer, pred


def expensive(size, malformed=False, wrong=False):
    b, t, z, s = numbers()
    e = install(b)
    a = e.expr("natVal", str(size))
    f = e.pi(t, t)
    def build(label, width):
        out = "acc"
        for _ in range(width):
            out = app(s, out)
        step = lam("k", t, lam("acc", t, out))
        body = app(e.const(b.rec_name, e.one), lam("k", t, t), e.x, step, a)
        fn = e.lam(t, e.let(t, e.x, e.type if malformed else translate(e, body)))
        return e.const(e.decl(label, f, fn))
    one = build("project", 1)
    two = build("successor", 2)
    consumer = assume(e, "consume", e.pi(e.pi(t, e.prop) if wrong else f, f))
    pred = assume(e, "pred", e.pi(t, e.prop))
    return e, t, z, s, one, two, consumer, pred


def callback(size, variant):
    e, t, z, s, f, g, op, pred = prelude(size, variant == "bad_body", variant == "bad_domain")

    def goal(h):
        return e.pi(t, e.app(pred, e.app(e.app(op, h), e.x)))

    proof = assume(e, "witness", goal(f))
    if variant == "unrelated":
        e.decl("other", e.prop, e.prop)
    elif variant in ("direct", "direct_mismatch"):
        witness = assume(e, "closed", e.app(pred, z))
        arg = e.app(s, z) if variant == "direct_mismatch" else z
        e.decl("value", e.app(pred, e.app(f, arg)), witness)
    else:
        e.decl("result", goal(g if variant == "different" else f), proof)
    return e


def block_case(size, variant):
    e, t, z, s, f, g, op, pred = prelude(size, wrong=variant == "bad_domain")
    b = Block("Evidence")
    b.e = e
    b.name = e.name("Evidence")
    b.rec_name = b.child("rec")
    b.motive = e.name("fresh")
    b.w = e.level("param", b.motive)
    b.out = e.expr("sort", b.w)
    b.spec.update(type=e.type, name=b.name, all=[b.name], hasEta=True, hasProjections=True)
    b.rec.update(name=b.rec_name, all=[b.name], levelParams=[b.motive])
    obj = e.const(b.name)
    prop = app(pred, app(op, f, "x"))
    fields = [("x", t), ("proof", prop)]
    mk = e.const(b.constructor("intro", [], fields, obj))
    if variant == "mismatch":
        fields = [("x", t), ("proof", app(pred, app(op, g, "x")))]
    prefix = [("P", pi("obj", obj, b.out)),
              ("step", bind(fields, app("P", app(mk, "x", "proof"))))]
    b.rec["type"] = translate(e, bind(prefix + [("obj", obj)], app("P", "obj")))
    b.rule(0, bind(prefix + fields, app("step", "x", "proof"), lam))
    if variant == "malformed":
        b.ctors[0]["numFields"] += 1
    install(b)
    if variant == "unrelated":
        e.decl("ill", t, e.type)
    return e


class Relay(unittest.TestCase):
    def test_dependent_lets(self):
        for depth in (1, 2, 7, 24, 55):
            for mode in ("valid", "bad_body", "bad_rhs", "bad_target"):
                code, msg = decide(BytesIO(let_case(depth, mode).bytes()))
                self.assertEqual(code, int(mode != "valid"), (depth, mode, msg))

    def test_non_dependent_constant_argument(self):
        for variant in ("valid", "missing", "arity", "type"):
            e = Example()
            f = e.decl("first", e.pi(e.type, e.type), e.lam(e.type, e.x))
            arg = e.name("future") if variant == "missing" else e.decl("arg", e.type, e.prop)
            term = e.const(f) if variant == "type" else e.const(arg, *([e.one] if variant == "arity" else []))
            e.decl("test", e.type, e.app(e.const(f), term))
            code, msg = decide(BytesIO(e.bytes()))
            self.assertEqual(code, int(variant != "valid"), msg)

    def test_no_callback_conflation(self):
        for mode, expected in [("valid", 0), ("unrelated", 1), ("direct", 0),
                               ("direct_mismatch", 1), ("different", 1), ("bad_body", 1),
                               ("bad_domain", 1)]:
            raw = callback(20000, mode).bytes()
            code, msg = decide(BytesIO(raw))
            self.assertEqual(code, expected, (mode, msg))
            with patch.object(PassCache, "keep", lambda *a: None):
                self.assertEqual(decide(BytesIO(raw))[0], code)

    def test_open_recursive_callback(self):
        with patch.dict(globals(), {"prelude": expensive}):
            for build in (block_case, callback):
                raw = build(100000, "valid").bytes()
                code, msg = decide(BytesIO(raw))
                self.assertEqual(code, 0, msg)
                with patch.object(Pass, "_callback", lambda *args: None):
                    code, msg = decide(BytesIO(raw))
                self.assertEqual(code, 2, msg)
                self.assertIn("structural depth", msg)
                for mode in ("bad_domain", "unrelated"):
                    self.assertNotEqual(decide(BytesIO(build(100000, mode).bytes()))[0], 0)
            for build, mode in [(block_case, "mismatch"), (callback, "different")]:
                self.assertEqual(decide(BytesIO(build(100000, mode).bytes()))[0], 2)

    def test_private_family_validation(self):
        for mode in ("valid", "mismatch", "bad_domain", "malformed", "unrelated"):
            data = block_case(23000, mode).bytes()
            code, msg = decide(BytesIO(data))
            if mode == "valid":
                self.assertEqual(code, 0, msg)
                budget = Budget()
                real, delayed = Pass._callback, []

                def record(run, expr):
                    out = real(run, expr)
                    if out is not None:
                        delayed.append(run.nf.allow_suspension)
                    return out
                with patch.object(Pass, "_callback", record):
                    check(Reader(), BytesIO(data), budget)
                self.assertFalse(delayed)
                self.assertFalse(budget.abstracted or budget.pending_application)
            elif mode == "unrelated":
                self.assertEqual(code, 1, msg)
            else:
                self.assertIn(code, (1, 2), (mode, msg))

