"""Independent NDJSON checks for compact successors and the fold shortcut."""
from io import BytesIO
from unittest import TestCase, main
from unittest.mock import patch

import folds
from kernel import Budget, Normal
from sprigpi import decide
from stream import Decline
from test_families import install
from test_literals_indices import numbers
from test_recursor import Block, app, bind, lam, pi, translate


def paired_numbers(*, scalar=False):
    nat, t, z, s = numbers()
    e = install(nat)
    # A nondependent pair, deliberately unrelated to any prelude record.
    b = Block("Frame")
    b.e = e
    b.name = e.name("Frame")
    b.rec_name = b.child("rec")
    b.motive = e.name("w2")
    b.w = e.level("param", b.motive)
    b.out = e.expr("sort", b.w)
    b.spec.update(name=b.name, all=[b.name], type=e.type,
                  hasProjections=True, hasEta=True)
    b.rec.update(name=b.rec_name, all=[b.name], levelParams=[b.motive])
    f = e.const(b.name)
    domains = [("map", t if scalar else pi("arg", t, t)), ("index", t)]
    mk = e.const(b.constructor("new", [], domains, f))
    prefix = [("P", pi("obj", f, b.out)),
              ("k", bind(domains, app("P", app(mk, "map", "index"))))]
    b.rec["type"] = translate(e, bind(prefix + [("obj", f)], app("P", "obj")))
    b.rule(0, bind(prefix + domains, app("k", "map", "index"), lam))
    install(b)
    return e, t, z, s, e.const(nat.rec_name, e.one), b.name, f, mk


def program(n, x, answer, kind="inc", *, delayed=False, forged=False):
    e, t, z, s, rec, pair, f, mk = paired_numbers()
    literal = lambda k: e.expr("natVal", str(k))
    def proj(obj):
        return e.expr("proj", dict(typeName=pair, idx=0, struct=obj))
    prior = app(proj(e.y), "a")
    if kind == "inc":
        change = app(s, prior)
    else:
        change = app(rec, lam("k", t, t), z, lam("k", t, lam("h", t, "k")), prior)
    start = lam("a", t, z if forged else "a")
    step = lam("k", t, lam("prev", f, app(mk, lam("a", t, change), "k")))
    r = translate(e, app(rec, lam("k", t, f), app(mk, start, z), step, literal(n)))
    fn = proj(r)
    if delayed:
        fn = e.lam(t, e.app(fn, e.x))
    term = e.app(fn, literal(x))
    def axiom(name, ty):
        ref = e.name(name)
        e.rows.append(dict(axiom=dict(name=ref, type=ty, levelParams=[], isUnsafe=False)))
        return e.const(ref)
    p = axiom("P", e.pi(t, e.prop))
    h = axiom("assumption", e.app(p, literal(answer)))
    e.decl("use", e.app(p, term), h)
    return e.bytes()


class FoldTests(TestCase):
    def test_independent_unrolling(self):
        for kind in ("inc", "dec"):
            for n, x in ((33, 0), (37, 35), (37, 37), (41, 44)):
                y = x+n if kind == "inc" else max(0, x-n)
                for error in (0, 1):
                    raw = program(n, x, y+error, kind, delayed=True)
                    with patch("folds.history", wraps=folds.history) as fast:
                        a = decide(BytesIO(raw))
                        self.assertTrue(fast.called)
                    with patch("folds.history", return_value=None):
                        b = decide(BytesIO(raw))
                    self.assertEqual(a[0], error, a)
                    self.assertEqual(a[0], b[0], (a, b))

    def test_wrong_seed_is_not_identity(self):
        for y, expected in ((36, 0), (39, 1)):
            raw = program(36, 3, y, forged=True)
            self.assertEqual(decide(BytesIO(raw))[0], expected)

    def test_large_literals(self):
        n = 10**70+37
        for op, x, y in [("inc", 12, n+12), ("dec", n+2, 2), ("dec", 41, 0)]:
            for error in (0, 1):
                raw = program(n, x, y+error, op, delayed=True)
                code, message = decide(BytesIO(raw))
                self.assertEqual(code, error, message)

    def test_bound_and_weakening(self):
        nf = Normal(Budget())
        base = nf.make("Rigid", ("Nat", "zero"), ())
        succ = nf.make("Rigid", ("Nat", "succ"), ())
        expr = nf.numeral(succ, nf.make("V", 0), 3100)
        lifted = nf.lift(expr, 1)
        self.assertEqual(nf.need[lifted], 2)
        self.assertEqual(nf.instantiate(lifted, base), expr)
        result = nf.instantiate(expr, nf.numeral(succ, base, 400))
        self.assertEqual(result, nf.numeral(succ, base, 3500))
        with self.assertRaises(Decline):
            nf.numeral(succ, base, 1 << 1024)

    def test_unforced_field_stays_undecided(self):
        nf = Normal(Budget())
        hist = nf.make("History", 0, 1, ("R",), 43)
        for family, index in [(("R",), 1), (("S",), 0)]:
            with self.assertRaises(Decline):
                folds.project_first(nf, hist, family, index)


if __name__ == "__main__":
    main()
