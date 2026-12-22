"""Structural tests of the optional countdown matcher, independent of exports.

The mock nodes exercise the reduction guard only. They are never submitted
to the declaration checker. verification/wide.py exercises the full checker.
"""
import unittest
from types import SimpleNamespace
from kernel import Budget, Normal
from folds import _stride


def probe(divisor, x, fuel, change=None):
    nf = Normal(Budget())
    nf.node_limit = 1024
    make = nf.make
    var = lambda i: make("V", i)
    con = lambda key: make("Rigid", (key,), ())
    pair = ("Data",)
    nat = con("Nat")
    succ, zero = con("Next"), con("Empty")
    lit = lambda n: nf.numeral(succ, zero, n)
    lam = lambda b: make("Lam", nat, b)
    app = lambda f, x: make("App", f, x)
    choose = con("Case")
    left, right = con("Halt"), con("More")
    ctors = [SimpleNamespace(name=(k,)) for k in ("Halt", "More")]
    spec = dict(numParams=int(change == "parameter"), numIndices=int(change == "index"),
                hasLargeElim=change != "small", isK=change == "K", hasEta=change == "eta")
    nf.raw = SimpleNamespace(recursors={("Case",): (spec, ctors)},
        widths={("Halt",): 0, ("More",): int(change == "field")},
        mutual={("Case",)} if change=="mutual" else set(), quotients=set())
    period = lit(divisor)
    compare = make("Shift", choose, period, ("countdown",
                   lam(left if change=="first" else right), right if change=="low" else left))
    test = app(compare, var(0 if change=="test" else 1))
    decrement = make("Shift", choose, lit(divisor+1) if change=="width" else period,
                     0 if change=="delta" else -divisor)
    delta = app(decrement, var(1 if change=="argument" else 2))
    old = make("Proj", ("Other",) if change=="family" else pair,
               int(change=="projection"),var(4 if change=="previous" else 3))
    recursive = app(app(old, delta), var(0))
    step = lam(nf.numeral(succ, recursive, 2 if change=="count" else 1))
    stop = lam(lit(1) if change=="base" else zero)
    rhs = choose
    for a in (nat,stop,step,test,var(0)):
        rhs = app(rhs,a)
    update = lam(lam(rhs))
    proposed = _stride(nf, update, pair, nf.nodes[lit(fuel)], var(0) if change=="open" else lit(x))
    if proposed is None:
        return None
    if proposed == zero:
        return 0
    assert nf.nodes[proposed][:3] == ("NatRun",succ,zero)
    return nf.nodes[proposed][3]


class Stride(unittest.TestCase):
    def test_recurrence(self):
        for d in (33,41,63,64,99,130):
            for n in range(12):
                for rest in (0,1,d-1):
                    x = d*n + rest
                    residual,steps = x,0
                    while residual >= d:
                        residual -= d
                        steps += 1
                    self.assertEqual(probe(d,x,n+1),steps)

    def test_exhausted_seed(self):
        for n in (1,2,32,127,256,1024):
            self.assertIsNone(probe(37,n*37,n))
            self.assertIsNone(probe(37,n*64,n))

    def test_boundaries(self):
        d = 2**159 + 37
        for x,expected in [(d-1,0),(d,1),(3*d+1,3)]:
            self.assertEqual(probe(d,x,5),expected)

    def test_guarded_fallback(self):
        for k in ("parameter", "index", "small", "K", "eta", "field", "mutual",
                  "first", "low", "test", "width", "delta", "argument", "family",
                  "projection", "previous", "count", "base", "open"):
            with self.subTest(mutation=k):
                self.assertIsNone(probe(70,210,10,k))


if __name__ == "__main__":
    unittest.main()
