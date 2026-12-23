"""Weak heads never decide a guarded or incomplete data elimination."""
from types import SimpleNamespace as NS
from unittest import TestCase
from stream import Decline
from kernel import Budget, _drive
from circuit import _Cell, _Force, different_heads


class Heads(TestCase):
    def setUp(self):
        self.b = Budget(None)
        self.spec = dict(name="D", numParams=0, numIndices=0, hasEta=False,
                         isK=False, hasLargeElim=True)
        self.rec = ("fold",)
        names = [("zero",), ("one",)]
        self.r = NS(exprs=[], widths_expr=[], mutual={}, function_fields={},
                    recursors={self.rec:(self.spec,[NS(name=n) for n in names])},
                    constructors={n:("D",i) for i,n in enumerate(names)},
                    recursive_fields={n:() for n in names}, widths={n:0 for n in names},
                    families={}, name=lambda n:n)
        self.f = _Force(self.r, {}, self.b, 1024)
        self.local = _Cell(self.f.cells, ("local",0))
        self.first = _Cell(self.f.cells, ("rigid", names[0]))
        self.second = _Cell(self.f.cells, ("rigid", names[1]))

    def fold(self, major):
        cell = _Cell(self.f.cells, ("rigid",self.rec), (),
                     (major, self.first, self.second, self.local))
        return _drive(self.f.force(cell))[0]

    def test_neutral_and_demanded_branch(self):
        self.assertEqual(self.fold(self.local), ("recursor",self.rec))
        self.assertEqual(self.fold(self.first), self.second.expr)
        self.assertEqual(self.fold(self.second), self.first.expr)

    def test_no_eta_or_k(self):
        for field, value in (("hasEta",True),("isK",True),("hasLargeElim",False),
                             ("numIndices",1)):
            old = self.spec[field]
            self.spec[field] = value
            with self.assertRaises(Decline):
                self.fold(self.local)
            self.spec[field] = old
        self.r.mutual[self.rec] = (3,)
        with self.assertRaises(Decline):
            self.fold(self.local)

    def test_projection_requires_source(self):
        name = ("R",)
        spec = dict(hasProjections=True,numParams=0,numIndices=0,hasEta=True)
        self.r.families[name] = (spec,[NS(name=("pack",))])
        self.r.widths[("pack",)] = 1
        self.r.exprs = [("bvar",0),("proj",name,0,0)]
        self.r.widths_expr = [1,1]
        def project(subject):
            return _drive(self.f.force(self.f.thunk(1,(subject,))))[0]
        field = _Cell(self.f.cells, ("rigid", ("pack",)), (), (self.second,))
        self.assertEqual(project(field), self.second.expr)
        self.assertEqual(project(self.local), ("projection",name,0))
        with self.assertRaises(Decline):
            project(self.first)
        spec["numIndices"] = 1
        with self.assertRaises(Decline):
            project(self.local)
        spec["numIndices"] = 0
        spec["hasProjections"] = False
        with self.assertRaises(Decline):
            project(self.local)

    def test_no_guard_clearing(self):
        for name in ("pending_k","pending_application","abstracted"):
            setattr(self.b,name,True)
            self.assertFalse(different_heads(None,None,self.b,None,None))
            self.assertTrue(getattr(self.b,name))
            setattr(self.b,name,False)
        self.assertFalse(different_heads(None,None,Budget(100000),None,None))

    def test_budget_exhaustion_never_memoizes(self):
        self.f.budget = Budget(1)
        with self.assertRaisesRegex(Decline,"work budget"):
            _drive(self.f.force(self.local))
        self.assertEqual(self.f.budget.steps,2)
        self.assertIsNone(self.local.cached)
        with self.assertRaisesRegex(Decline,"weak head space"):
            _Cell([0,0,0],("local",0))

    def test_unselected_malformed_code_is_not_forced(self):
        self.r.exprs = [("undefined",)]
        self.r.widths_expr = [0]
        self.first = self.f.thunk(0,())
        good = _Cell(self.f.cells, ("rigid",("zero",)))
        self.assertEqual(self.fold(good), self.second.expr)
        self.assertIsNone(self.first.cached)
        with self.assertRaises(Decline):
            self.fold(self.second)
