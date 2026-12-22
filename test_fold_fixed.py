"""Synthetic binary folds independent of all public test inputs."""
from io import BytesIO
import unittest
from sprigpi import decide
from test_families import install
from test_literals_indices import numbers
from test_wire import assume


def generic(kind="normal", count=8500):
    b,n,z,s=numbers()
    e=install(b)
    pred=assume(e,"Q",e.pi(n,e.type))
    proof=assume(e,"seed",e.app(pred,z))
    lhs=z
    op=e.lam(n,e.lam(n,e.x if kind=="different" else e.y))
    drop=e.lam(n,e.lam(n,e.x if kind=="dependent" else
                       (e.app(s,z) if kind=="different" else z)))
    fn=e.app(drop,e.y)
    for i in range(count):
        rhs=e.expr("natVal",str(i))
        if kind=="type" and i==count//2:
            rhs=e.prop
        arg=e.app(fn,rhs)
        lhs=e.app(e.app(op,lhs),arg)
    target=e.pi(n,e.pi(n,e.app(pred,lhs)))
    e.decl("done",target,e.lam(n,e.lam(n,proof)))
    return e.bytes()


class DeepFolds(unittest.TestCase):
    def test_parametric_step(self):
        code,detail=decide(BytesIO(generic()))
        self.assertEqual(code,0,detail)

    def test_nonuniform_and_nonfixed(self):
        for kind in ("type","dependent","different"):
            code,detail=decide(BytesIO(generic(kind)))
            self.assertNotEqual(code,0,(kind,detail))

    def test_explicit_tight_budget(self):
        code,detail=decide(BytesIO(generic()),10000)
        self.assertEqual(code,2)
        self.assertIn("work budget",detail)
