"""Small, self-contained obligations for guarded literal reduction."""
from types import SimpleNamespace as NS
from unittest import TestCase
from unittest.mock import patch

from folds import lazy_projection
from kernel import Budget, Normal, Pass, PassCache, _drive
from stream import Decline, Reject
from string_literals import _closed, force_callback


def fold_fixture():
    """First field of a two-argument function returns the predecessor."""
    nf = Normal(Budget())
    z, s, r = ("Nat", "zero"), ("Nat", "succ"), ("Nat", "rec")
    pair, ctor = ("Store",), ("Store", "mk")
    nf.raw = NS(recursors={r: (dict(hasLargeElim=True, numParams=0, numIndices=0),
                                [NS(name=z), NS(name=s)])},
                widths={z: 0, s: 1, ctor: 1}, recursive_fields={s: (0,)},
                families={pair: (dict(numParams=0, hasProjections=True),
                                 [NS(name=ctor)])},
                constructors={ctor: (pair, 0)}, function_fields={}, mutual={})
    make = nf.make
    rigid = lambda name: make("Rigid", name, ())
    nat = rigid(("Nat",))
    lam = lambda x: make("Lam", nat, x)
    app = lambda f, x: make("App", f, x)
    zero, succ = rigid(z), rigid(s)
    field = lam(lam(make("V", 3)))
    initial = app(rigid(ctor), lam(lam(zero)))
    step = lam(lam(app(rigid(ctor), field)))
    rec = app(app(app(rigid(r), nat), initial), step)
    return nf, pair, rec, zero, succ


class LazyRecordTests(TestCase):
    def test_numeral_predecessor_is_substituted_under_two_binders(self):
        for k in (1, 2, 72, 4537, 1000000):
            nf, pair, rec, zero, succ = fold_fixture()
            arg = nf.numeral(succ, zero, k)
            obj = _drive(lazy_projection(nf, rec, arg))
            self.assertEqual(nf.nodes[obj], ("App", rec, arg))
            self.assertTrue(nf.budget.pending_application)
            fn = nf.make("Proj", pair, 0, obj)
            result = _drive(lazy_projection(nf, fn, zero))
            self.assertEqual(nf.nodes[result][0], "Lam")
            self.assertEqual(nf.nodes[result][2], nf.numeral(succ, zero, k-1))
            self.assertLess(nf.budget.steps, 120)

    def test_wrong_field_or_family_does_not_reduce(self):
        nf, pair, rec, zero, succ = fold_fixture()
        arg = nf.numeral(succ, zero, 759)
        obj = nf.make("App", rec, arg)
        for name, slot in ((pair, 1), (("Other",), 0)):
            fn = nf.make("Proj", name, slot, obj)
            self.assertIsNone(_drive(lazy_projection(nf, fn, zero)))
        self.assertFalse(nf.budget.pending_application)

    def test_only_verified_ordinary_nat_recursor(self):
        for mode in range(6):
            nf, pair, rec, zero, succ = fold_fixture()
            arg = nf.numeral(succ, zero, 22)
            if mode == 0:
                nf.raw.recursive_fields[("Nat","succ")] = ()
            elif mode == 1:
                nf.raw.mutual[("Nat","rec")] = True
            elif mode == 2:
                nf.raw.families[pair][0]["hasProjections"] = False
            elif mode == 3:
                nf.raw.widths[("Store","mk")] = 2
            elif mode == 4:
                arg = nf.numeral(succ, nf.make("V", 0), 22)
            else:
                arg = nf.numeral(succ, nf.make("Rigid", ("other",), ()), 22)
            self.assertIsNone(_drive(lazy_projection(nf, rec, arg)))
            self.assertFalse(nf.budget.pending_application)


class CallbackTests(TestCase):
    def test_selected_variable_follows_lambda_not_name(self):
        for pick in (0,1):
            b = Budget()
            run = NS(budget=b, nf=Normal(b))
            m = run.nf.make
            ty = m("Rigid", ("A",), ())
            a, b = m("Rigid", ("a",), ()), m("Rigid", ("b",), ())
            fn = m("Lam", ty, m("Lam", ty, m("V", pick)))
            run.raw = NS(exprs=[("bvar",2),("bvar",1),("bvar",0),
                                ("app",0,1),("app",3,2)],widths_expr=[3,2,1,3,3])
            self.assertEqual(_drive(_closed(run, 4, (fn,a,b))), (b,a)[pick])

    def test_closed_callback_rejects_bad_scope_or_untrusted_definition(self):
        budget = Budget()
        run = NS(budget=budget, nf=Normal(budget), known={},
                 raw=NS(exprs=[("bvar", 2)],widths_expr=[3]))
        with self.assertRaises(Decline):
            _drive(_closed(run, 0, (1,)))
        with self.assertRaises(Decline):
            _drive(force_callback(run, ("SuspendedFn",("g",),()), 0))

    def test_failed_trial_preserves_initial_decline_and_guards(self):
        cache, budget = PassCache(), Budget()
        def previous(*args):
            budget.saw_short_string = True
            budget.pending_application = True
            raise Decline("first")
        def failed(*args):
            budget.tick()
            budget.pending_k = True
            raise Reject("second")
        with patch.object(cache, "_ordinary", previous), patch.object(Pass, "check", failed):
            with self.assertRaisesRegex(Decline, "first"):
                cache.checked(None, {}, budget, None, NS(tag="thm", params=()), ())
        self.assertEqual(budget.steps, 1)
        self.assertEqual((budget.pending_application, budget.pending_k), (True, False))

    def test_private_success_never_reused(self):
        cache, budget = PassCache(), Budget()
        def previous(*args):
            budget.saw_short_string = True
            raise Decline("first")
        with patch.object(cache, "_ordinary", previous), patch.object(Pass, "check", lambda *x: None):
            run = cache.checked(None, {}, budget, None, NS(tag="thm", params=()), ())
        self.assertTrue(run.expand_strings)
        self.assertIsNone(run.nf.constant)
        cache.keep(run)
        self.assertEqual(cache.slots, {})
