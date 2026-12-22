"""Differential controls for sparse substitutions and late closed applications."""
from io import BytesIO
from unittest import TestCase
from unittest.mock import patch
from random import Random
from kernel import Normal, Budget
from stream import Decline
from test_literals_indices import numbers
from test_families import install
from test_wire import assume
from test_recursor import app, lam, pi, translate
from sprigpi import decide


def example(n, expected):
    b, t, z, _ = numbers()
    e = install(b)
    rec = e.const(b.rec_name, e.one)
    op = pi("x", t, pi("y", t, t))
    seed = lam("x", t, lam("y", t, "y"))
    # F (k+1) 0 y = k. The nonzero branch genuinely mentions
    # the smaller function, so unconditional erasure is invalid.
    branch = app(rec, lam("v", t, t), "k",
                 lam("l", t, lam("j", t, app("ih", "l", "y"))), "x")
    step = lam("k", t, lam("ih", op, lam("x", t, lam("y", t, branch))))
    major = e.expr("natVal", str(n))
    term = translate(e, app(rec, lam("k", t, op), seed, step, major, z, z))
    family = assume(e, "P", e.pi(t, e.prop))
    proof = assume(e, "h", e.app(family, e.expr("natVal", str(expected))))
    e.decl("demo", e.app(family, term), proof)
    return e.bytes()


class Controls(TestCase):
    def test_large_closed_natural(self):
        n = 1_000_000
        data = example(n,n-1)
        self.assertEqual(decide(BytesIO(data))[0],0)
        self.assertEqual(decide(BytesIO(example(n,n)))[0],2)
        def stay_suspended(*args):
            yield from ()
            return None
        with patch.object(Normal, "_consume_fold", stay_suspended):
            self.assertEqual(decide(BytesIO(data))[0],2)

    def test_crossing_the_suspension_boundary(self):
        for n in (0,1,4,7,9_000,10**40):
            x = max(0,n-1)
            self.assertEqual(decide(BytesIO(example(n,x)))[0],0,n)
            self.assertNotEqual(decide(BytesIO(example(n,x+1)))[0],0,n)

    def test_sparse_substitutions(self):
        # Pure syntax independent of the normalizer. Only neutral heads
        # occur in applications, so no beta reductions are needed.
        rng = Random(729)
        for trial in range(700):
            nf = Normal(Budget())
            n = rng.choice([2,3,4,5,8,12,16,17])
            arg = [rng.choice([None,0,1,2,4,20,135]) for _ in range(n)]
            def argument(x):
                return nf.make("V",x) if x is not None else nf.make("Rigid",("K",),())
            args = [argument(x) for x in reversed(arg)]
            def node(d, var, replace):
                if not replace or var < d:
                    return nf.make("V",var)
                if var >= d+n:
                    return nf.make("V",var-n)
                v = arg[var-d]
                return argument(v+d if v is not None else None)
            def wrap(replace):
                term = nf.make("Rigid",("K",),())
                for var in uses:
                    term = nf.make("App",term,node(depth,var,replace))
                for d in range(depth-1,-1,-1):
                    term = nf.make("Pi",node(d,d+anchor,replace),term)
                return term
            depth=rng.randint(0,6)
            anchor=rng.randrange(n)
            uses=[anchor+depth]*3
            uses.extend(rng.choices([0,depth,depth+n,depth+n+3,140],k=trial%5))
            orig, expected = wrap(False), wrap(True)
            self.assertEqual(nf.instantiate_many(orig,args),expected)
            self.assertEqual(nf.instantiate_many(orig,args),expected)

    def test_alias_charges_budget(self):
        nf = Normal(Budget(1))
        x = nf.make("V",0)
        with self.assertRaisesRegex(Decline,"work budget"):
            nf.instantiate_many(x,(x,x))
