"""Value-only replay of already validated transparent definitions."""
from io import BytesIO
from unittest import TestCase

from kernel import Budget, Pass, _drive
from levels import Level
from sprigpi import decide
from stream import Reader, Reject
from test_sprigpi import Example


def fixture(kind="def", done=256, limit=None):
    e = Example()
    u = e.name("u")
    i = e.level("param", u)
    atom = e.expr("sort", i)
    sig = e.expr("sort", e.level("succ", i))
    k = e.decl("Box", sig, atom, (u,), tag=kind)
    expr = e.const(k, i)
    bad = e.const(k)
    raw = Reader()
    decl, = raw.read(BytesIO(e.bytes()))
    budget = Budget(limit)
    budget.declarations = done
    run = Pass(raw, {decl.name: decl}, budget, Level(0, ()))
    run.nf.allow_suspension = True
    return run, decl, expr, bad


class ValueReplay(TestCase):
    def test_scopes_and_type_demand(self):
        run, d, x, _ = fixture()
        for lev in (run.zero, run.zero.succ(), run.zero.succ().succ()):
            env = ((d.params[0], lev),)
            result = _drive(run._replay(x, env))
            self.assertEqual(run.nf.nodes[result], ("Sort", lev))
            self.assertNotIn((d.name, (lev,)), run.constants)
            self.assertNotIn((d.annotation, env), run.replayed)
            self.assertFalse(run.typed)
            value, ty = run.constant(d.name, (lev,))
            self.assertEqual(value, result)
            self.assertEqual(run.nf.nodes[ty], ("Sort", lev.succ()))

    def test_incorrect_arity_still_rejected(self):
        run, _, _, bad = fixture()
        with self.assertRaisesRegex(Reject, "universe arity"):
            _drive(run._replay(bad, ()))

    def test_opaque_body_stays_hidden(self):
        run, d, expr, _ = fixture("opaque")
        env = ((d.params[0], run.zero),)
        value = _drive(run._replay(expr, env))
        self.assertEqual(run.nf.nodes[value], ("Rigid", d.name, (run.zero,)))
        self.assertNotIn((d.value, env), run.replayed)

    def test_special_passes_and_limits(self):
        for mode in ("keep_maps", "expand_strings", "keep_data", "fixed", "early"):
            run, d, expr, _ = fixture(done=255 if mode=="early" else 256,
                                      limit=1000 if mode=="fixed" else None)
            if mode not in ("fixed", "early"):
                setattr(run, mode, True)
            _drive(run._replay(expr, ((d.params[0], run.zero),)))
            self.assertIn((d.name, (run.zero,)), run.constants)

    def test_rewind_discards_value(self):
        run, d, expr, _ = fixture()
        checkpoint = run.checkpoint()
        _drive(run._replay(expr, ((d.params[0], run.zero),)))
        self.assertTrue(run.replayed)
        run.rewind(checkpoint)
        self.assertFalse(run.replayed)
        self.assertFalse(run.constants)

    def test_definition_itself_is_checked(self):
        for wrong in (False, True):
            e = Example()
            for n in range(257):
                e.decl("prefix"+str(n), e.type, e.prop)
            d = e.decl("new", e.type, e.type if wrong else e.prop)
            e.decl("use", e.type, e.const(d))
            code, msg = decide(BytesIO(e.bytes()))
            self.assertEqual(code, int(wrong), msg)
