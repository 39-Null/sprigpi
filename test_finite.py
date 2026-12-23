"""Independent finite observation and substitution tests."""
from itertools import product
from types import SimpleNamespace
from unittest import TestCase
from circuit import _Cell
from finite import _Finite, FIN, TRUE, FALSE, INTRO, retry
from finite_table import Axis, combine, _Table
from kernel import Budget, _drive
from stream import Decline


def run_grid(left,right,fn):
    return combine(Budget(),left,right,fn,lambda _:None)


class Axes(TestCase):
    def test_shared_variable_is_not_independent(self):
        for n in range(1,11):
            i,j=Axis(n),Axis(n)
            x=("grid",(i,),tuple(range(n)))
            y=("grid",(j,),tuple(range(n)))
            fn=lambda a,b:10*a+b
            self.assertEqual(run_grid(x,x,fn)[2],tuple(11*a for a in range(n)))
            expected=tuple(10*a+b for a,b in product(range(n),repeat=2))
            self.assertEqual(run_grid(x,y,fn),("grid",(i,j),expected))

    def test_reordered_and_scalar(self):
        for n,m in product(range(1,7),repeat=2):
            i,j=Axis(n),Axis(m)
            x=("grid",(i,),tuple(range(n)))
            y=("grid",(j,),tuple(range(m)))
            fn=lambda a,b:10*a+b
            xy=run_grid(x,y,fn)
            yx=run_grid(y,x,fn)
            self.assertEqual(run_grid(xy,yx,fn)[2],
                tuple(101*a+20*b for a,b in product(range(n),range(m))))
            self.assertEqual(run_grid(("grid",(),(5,)),xy,fn)[2],
                             tuple(50+x for x in xy[2]))

    def test_third_axis_declines(self):
        def vector():
            return ("grid",(Axis(2),),(0,1))
        with self.assertRaisesRegex(Decline,"coordinates"):
            run_grid(run_grid(vector(),vector(),min),vector(),max)

    def test_nontrivial_finite_terms(self):
        # Directly interpret unrelated operation tables, including
        # collisions, repeated arguments, and permutations of axes.
        for size in range(2,10):
            i,j=Axis(size),Axis(size)
            x=("grid",(i,),tuple(range(size)))
            y=("grid",(j,),tuple(range(size)))
            for k in range(8):
                def op(a,b):
                    return ((1+k)*a+b*b+k)%size
                result=run_grid(run_grid(x,x,op),run_grid(x,run_grid(y,y,op),op),op)
                self.assertEqual(result[2],tuple(op(op(a,a),op(a,op(b,b)))
                     for a,b in product(range(size),repeat=2)))


class Guarded(TestCase):
    def setUp(self):
        self.b=Budget(None)
        raw=SimpleNamespace(recursors={})
        self.f=_Finite(raw,{},self.b,256)

    def cell(self,term,fields=()):
        return _Cell(self.f.cells,term,(),fields)

    def arg(self,n):
        return self.cell(("rigid",FIN),(self.f.unknown,self.cell(("number",n)),self.f.unknown))

    def test_last_point_and_boundary(self):
        cb=("callback",4,("rigid",TRUE))
        for n in range(4):
            args=[self.arg(n)]
            self.assertEqual(_drive(self.f.callback(cb,args)),("rigid",INTRO))
            self.assertEqual(_drive(self.f.force(args[1]))[0],("rigid",TRUE))
            with self.assertRaises(Decline):
                _drive(self.f.force(args[0]))
        # The tiny test arena cannot represent all 255 successors
        # and the surrounding record at once. Exercise that guard first.
        with self.assertRaisesRegex(Decline,"weak head space"):
            _drive(self.f.callback(cb,[self.arg(255)]))
        self.f=_Finite(self.f.raw,{},self.b,1024)
        for n in (4,5,255):
            with self.assertRaisesRegex(Decline,"outside"):
                _drive(self.f.callback(cb,[self.arg(n)]))

    def test_wrong_constructor_and_unknown(self):
        cb=("callback",4,("rigid",FALSE))
        with self.assertRaises(Decline):
            _drive(self.f.callback(cb,[self.cell(("rigid",INTRO))]))
        for field in (("unavailable",), ("interval",3), ("grid",(),(2,))):
            with self.assertRaises(Decline):
                _drive(self.f.integer(self.cell(field)))

    def test_mask_must_use_own_axis(self):
        self.f=_Table(SimpleNamespace(raw=SimpleNamespace(recursors={}),known={},
                    budget=self.b,nf=SimpleNamespace(node_limit=256,nodes=[])))
        own,other=Axis(2),Axis(2)
        bits=(("rigid",TRUE),("rigid",FALSE))
        t=self.cell(("rigid",INTRO),(self.f.unknown,
                  self.cell(("mask",(own,),bits)),self.f.unknown))
        self.assertEqual(_drive(self.f.vector_bit(t,own)),bits)
        with self.assertRaisesRegex(Decline,"dependent"):
            _drive(self.f.vector_bit(t,other))
        for i in range(2):
            args=[self.arg(i)]
            _drive(self.f.callback(("callback",2,bits),args))
            self.assertEqual(_drive(self.f.force(args[1]))[0],bits[i])

    def test_capacity_and_work_limits(self):
        self.f.reserve(253)
        with self.assertRaisesRegex(Decline,"coordinate capacity"):
            self.f.reserve(3)
        with self.assertRaisesRegex(Decline,"coordinate capacity"):
            combine(self.b,("grid",(Axis(4),),(0,1,2,3)),("grid",(),(0,)),max,self.f.reserve)
        self.f.budget=Budget(1)
        with self.assertRaisesRegex(Decline,"work budget"):
            _drive(self.f.integer(self.cell(("number",1))))
        self.assertEqual(self.f.budget.steps,2)

    def test_retry_cannot_clear_an_existing_guard(self):
        for key in ("pending_k","pending_application","abstracted"):
            setattr(self.b,key,True)
            self.assertIsNone(retry(None,None,self.b,None,None,()))
            self.assertTrue(getattr(self.b,key))
            setattr(self.b,key,False)
        self.assertIsNone(retry(None,None,Budget(9999999),None,None,()))
        self.assertIsNone(retry(None,None,self.b,None,SimpleNamespace(tag="thm"),()))
