"""Capture barriers and closed projection recurrences."""
from io import BytesIO
from types import SimpleNamespace
from unittest import TestCase, main
from unittest.mock import patch

from folds import pointwise_body
from kernel import Budget, Normal
from levels import Level
from reductions import separates_binder
from sprigpi import decide
from test_folds import paired_numbers
from test_recursor import app, lam, translate


def example(mode, x, answer, n=10**36):
    e, t, z, s, rec, pair, f, mk = paired_numbers()
    literal = lambda k: e.expr("natVal", str(k))
    def proj(obj):
        return e.expr("proj", dict(typeName=pair, idx=0, struct=obj))
    def transform(value):
        # Constant zero, except for the oscillating or index-dependent tests.
        zero = literal(1) if mode == "toggle" else z
        positive = "k" if mode == "counter" else z
        return app(rec, lam("i", t, t), zero, lam("i", t, lam("h", t, positive)), value)
    prior = app(proj(e.y), app(s, "a") if mode == "shift" else "a")
    if mode == "pre":
        change = app(proj(e.y), transform("a"))
    else:
        change = transform(prior)
    seed = lam("a", t, literal(1) if mode == "seed" else "a")
    step = lam("k", t, lam("prev", f, app(mk, lam("a", t, change), "k")))
    r = translate(e, app(rec, lam("k", t, f), app(mk, seed, z), step, literal(n)))
    term = e.app(proj(r), literal(x))
    def axiom(name, ty):
        ref = e.name(name)
        e.rows.append(dict(axiom=dict(name=ref, type=ty, levelParams=[], isUnsafe=False)))
        return e.const(ref)
    p = axiom("P", e.pi(t, e.prop))
    h = axiom("assumption", e.app(p, literal(answer)))
    e.decl("use", e.app(p, term), h)
    return e.bytes()


class CertifiedProjections(TestCase):
    def test_exact_and_nonfixed(self):
        for mode, x in [("post", 9), ("post", 0), ("pre", 0), ("pre", 3)]:
            raw = example(mode, x, 0)
            with self.subTest(mode=mode, x=x):
                self.assertEqual(decide(BytesIO(raw))[0], 0)
                with patch("folds.fixed_projection", return_value=None):
                    self.assertEqual(decide(BytesIO(raw))[0], 2)
                self.assertEqual(decide(BytesIO(example(mode, x, 1)))[0], 2)
                for answer in [0, 1]:
                    ref = example(mode, x, answer, 4)
                    self.assertEqual(decide(BytesIO(ref))[0], answer)

    def test_guarded_forms(self):
        for mode in ["seed", "counter", "toggle", "shift"]:
            with self.subTest(mode=mode):
                self.assertEqual(decide(BytesIO(example(mode, 3, 0)))[0], 2)

    def test_scoped_extraction(self):
        nf = Normal(Budget())
        nat = nf.make("Rigid", ("Nat",), ())
        v = lambda i: nf.make("V", i)
        field = lambda j: nf.make("Proj", ("R",), j, v(2))
        extract = lambda body: pointwise_body(nf, ("R",), nf.make("Lam", nat, body))
        right = nf.make("App", field(0), v(1))
        self.assertEqual(extract(right), nf.make("Lam", nat, v(1)))
        for wrong in (v(1), v(2), v(3), nf.make("App", field(1), v(1)),
                      nf.make("App", field(0), v(0)), nf.make("App", right, v(1))):
            self.assertIsNone(extract(wrong))

    def test_protected_variable(self):
        nf = Normal(Budget())
        domain = nf.make("Rigid", ("Two",), ())
        kind = nf.make("Sort", Level(1, ()))
        nf.rigid_types[domain] = kind
        spec = dict(hasEta=False, isImpredicative=False, numParams=0, numIndices=0)
        ctors = [0, 1]
        nf.raw = SimpleNamespace(families={("Two",): (spec, ctors)})
        f = lambda i: ("Lam", domain, nf.make("V", i))
        for a, b in [(0, 1), (2, 0)]:
            self.assertTrue(separates_binder(nf, f(a), f(b)))
        for a, b in [(0, 0), (1, 2)]:
            self.assertFalse(separates_binder(nf, f(a), f(b)))
        for key in spec:
            spec[key] = True
            self.assertFalse(separates_binder(nf, f(0), f(1)))
            spec[key] = False
        ctors.pop()
        self.assertFalse(separates_binder(nf, f(0), f(1)))
        ctors.append(1)
        nf.rigid_types[domain] = nf.make("Sort", Level(0, ()))
        self.assertFalse(separates_binder(nf, f(0), f(1)))


if __name__ == "__main__":
    main()
