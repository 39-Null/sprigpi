"""Independent controls for the first-field implication."""
from itertools import product
from types import SimpleNamespace
from unittest import TestCase
from branches import _View, _Cell, _drive, different_front, MK, CONS
from kernel import Budget
from stream import Decline


class Front(TestCase):
    def setUp(self):
        self.b=Budget(None)
        self.f=_View(SimpleNamespace(recursors={}),{},self.b,1024)
        self.filler=_Cell(self.f.cells,("unavailable",))

    def num(self,n):
        return _Cell(self.f.cells,("number",n))

    def array(self,n):
        node=_Cell(self.f.cells,("rigid",CONS),(),
                   (self.filler,self.num(n),self.filler))
        return _Cell(self.f.cells,("rigid",MK),(),(node,self.filler))

    def write(self,base,index,value):
        return _Cell(self.f.cells,("update",),(),
                     (self.num(value), index, base, self.filler))

    def test_all_branch_outcomes(self):
        # Regardless of each Boolean guard, a definite negative must
        # exclude every concrete possible head.
        checked=0
        for target,base,i,j,v,w in product(range(3),repeat=6):
            root=self.array(base)
            right=self.write(self.write(root,self.num(i),v),self.num(j),w)
            answer=self.f.excludes(self.array(target),right)
            concrete=[]
            for first,second in product((False,True),repeat=2):
                x=v if first and i==0 else base
                concrete.append(w if second and j==0 else x)
            self.assertEqual(answer,target not in concrete)
            checked+=1
            self.f.numbers.clear()
        self.assertEqual(checked,729)

    def test_matching_value_demands_index(self):
        t=self.write(self.array(0),self.filler,1)
        with self.assertRaises(Decline):
            self.f.excludes(self.array(1),t)
        self.assertTrue(self.f.excludes(self.array(2),t))
        self.assertIsNone(self.filler.cached)

    def test_same_origin_and_two_writes(self):
        t=self.array(5)
        self.assertFalse(self.f.excludes(t,t))
        u=self.write(t,self.num(0),4)
        with self.assertRaises(Decline):
            self.f.excludes(u,u)
        self.assertFalse(self.f.excludes(u,self.array(4)))
        self.assertFalse(self.f.excludes(u,self.array(5)))

    def test_unavailable_eta_field(self):
        with self.assertRaisesRegex(Decline,"demanded eta field"):
            _drive(self.f.force(self.filler))
        self.assertFalse(self.filler.cached)

    def test_explicit_and_guarded_are_inactive(self):
        self.assertFalse(different_front(None,None,Budget(4000000),None,None))
        for name in ("pending_k","pending_application","abstracted"):
            setattr(self.b,name,True)
            self.assertFalse(different_front(None,None,self.b,None,None))
            self.assertTrue(getattr(self.b,name))
            setattr(self.b,name,False)
