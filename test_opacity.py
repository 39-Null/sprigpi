"""Scoped opacity for data and indexed callbacks. No competition input."""
from io import BytesIO
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

from kernel import Budget, Normal, Pass, PassCache, _NormalLimit
from levels import regions
from sprigpi import decide
from stream import Reader, Decline, Reject
from test_sprigpi import Example


def build(kind, depth, variant, *, prefix=True):
    """Two closed terms of one indexed type, either equal or distinct."""
    e = Example()

    def axiom(label, annotation):
        name = e.name(label)
        e.rows.append(dict(axiom=dict(name=name, type=annotation,
                                      levelParams=[], isUnsafe=False)))
        return e.const(name)

    typ = axiom("Index", e.type)
    a = axiom("a", typ)
    family = axiom("Data", e.pi(typ, e.type))
    data = e.app(family, a)
    pred = axiom("P", e.pi(data, e.prop))
    intro = axiom("allP", e.pi(data, e.app(pred, e.x)))
    seed = axiom("zero", e.pi(typ, e.app(family, e.x)))
    alt = axiom("one", e.pi(typ, e.app(family, e.x)))
    if kind == "data":
        step = axiom("advance", e.pi(data, data))

        def mk(name, initial):
            value = e.app(initial, a)
            for _ in range(depth):
                value = e.app(step, value)
            return e.const(e.decl(name, data, value))
    else:
        domain = e.app(family, e.x)
        shifted = e.app(family, e.y)
        callback = e.pi(domain, shifted)
        annotation = e.pi(typ, e.pi(callback, shifted))

        def mk(name, initial):
            body = e.app(initial, e.y)
            for _ in range(depth):
                body = e.app(e.x, body)
            value = e.lam(typ, e.lam(callback, body))
            fn = e.const(e.decl(name, annotation, value))
            return e.app(e.app(fn, a), e.lam(data, e.x))

    x = mk("origin", seed)
    y = x if variant == "same" else mk("other", seed if variant == "equal" else alt)
    claim = e.app(pred, x)
    evidence = e.app(intro, x)
    if prefix:
        e.decl("first", claim, evidence, tag="thm")
    if variant == "type":
        y = a
    e.decl("second", e.app(pred, y), evidence, tag="thm")
    return e.bytes()


def run(data, cap=65536, *, disable=False, limit=None):
    with patch.object(Normal, "node_limit", cap):
        if disable:
            with patch.object(PassCache, "_data_trial", return_value=None):
                return decide(BytesIO(data), limit=limit)
        return decide(BytesIO(data), limit=limit)

class DataTrial(TestCase):
    def test_receives_only_a_successful_derivation(self):
        for kind in ("data", "callback"):
            for v, exact in (("same", 0), ("equal", 0), ("other", 1), ("type", 1)):
                buf = build(kind, 125, v)
                with self.subTest(kind=kind, variant=v):
                    self.assertEqual(run(buf)[0], exact)
                    self.assertEqual(run(buf, 96, disable=True)[0], 2)
                    self.assertEqual(run(buf, 96)[0],
                                     {"same": 0, "equal": 2, "other": 2, "type": 1}[v])

    def test_failed_trial_cannot_reject_an_alias(self):
        init = PassCache.__init__
        def prefer(cache):
            init(cache)
            cache.prefer_data = True
        for kind in ("data", "callback"):
            buf = build(kind, 17, "equal", prefix=False)
            with patch.object(PassCache, "__init__", prefer):
                code, detail = run(buf)
            self.assertEqual(code, 0, detail)

    def test_abort_retains_ticks_high_water_and_exact_guards(self):
        zero, vals = next(regions(0))
        for k, app in ((False, False), (False, True), (True, False), (True, True)):
            for exc in (Reject("unverified"), Decline("residual")):
                reader, known, budget, cache = Reader(), {}, Budget(), PassCache()
                budget.pending_k, budget.pending_application = k, app
                decl = SimpleNamespace(tag="thm", params=())
                calls = []
                def failing(region, item, assignment):
                    calls.append(region)
                    self.assertEqual((budget.pending_k, budget.pending_application), (k, app))
                    budget.pending_k, budget.pending_application = not k, not app
                    region.nf.make("V", 0)
                    if not region.keep_data:
                        raise _NormalLimit("normal term budget")
                    region.nf.make("V", 1)
                    raise exc
                with patch.object(Pass, "check", failing):
                    with self.assertRaises(_NormalLimit):
                        cache.checked(reader, known, budget, zero, decl, vals)
                self.assertEqual([p.keep_data for p in calls], [False, True])
                self.assertEqual((budget.pending_k, budget.pending_application), (k, app))
                self.assertEqual((budget.steps, budget.peak_nodes), (3, 2))
                self.assertFalse(cache.prefer_data)
                self.assertFalse(cache.slots)

    def test_success_does_not_publish_an_opaque_cache(self):
        zero, vals = next(regions(0))
        decl = SimpleNamespace(tag="thm", params=())
        reader, known, budget, cache = Reader(), {}, Budget(), PassCache()
        calls = []
        def record(region, item, assignment):
            calls.append(region)
            if not region.keep_data:
                raise _NormalLimit("normal term budget")
        with patch.object(Pass, "check", record):
            for _ in range(2):
                result = cache.checked(reader, known, budget, zero, decl, vals)
                cache.keep(result)
                self.assertTrue(result.keep_data)
                self.assertTrue(cache.prefer_data)
                self.assertFalse(cache.slots)
            self.assertEqual([p.keep_data for p in calls], [False, True, True])
            self.assertIsNot(calls[1], calls[2])
            cache.clear()
            self.assertFalse(cache.prefer_data)

    def test_no_trials_for_values_or_polymorphic_proofs(self):
        zero, vals = next(regions(0))
        for tag, params in (("def", ()), ("thm", ("u",))):
            decl = SimpleNamespace(tag=tag, params=params)
            with patch.object(Pass, "check", side_effect=_NormalLimit("normal term budget")) as chk:
                with self.assertRaises(_NormalLimit):
                    PassCache().checked(Reader(), {}, Budget(), zero, decl, vals)
                self.assertEqual(chk.call_count, 1)

    def test_ticks_are_charged(self):
        for kind in ("data", "callback"):
            buf = build(kind, 125, "same")
            code, detail = run(buf, 96)
            self.assertEqual(code, 0)
            steps = int(detail.split(" steps")[0].split()[-1])
            self.assertEqual(run(buf, 96, limit=steps-1)[0], 2)
            self.assertEqual(run(buf, 96, limit=steps)[0], 0)
