"""Independent typed conversion examples, built as ordinary lean4export records."""
from io import BytesIO
from itertools import product
import unittest

from kernel import Budget, Normal
from levels import regions, simultaneous
from sprigpi import decide
from stream import Decline
from test_sprigpi import Example


def pi(name, domain, body):
    return "pi", name, domain, body


def lam(name, domain, body):
    return "lam", name, domain, body


def app(fn, *args):
    return "app", fn, *args


def translate(e, term, ctx=()):
    """Write a named term using de Bruijn indices. Integers are existing closed nodes."""
    if isinstance(term, int):
        return term
    if isinstance(term, str):
        return e.expr("bvar", ctx[::-1].index(term))
    op, *parts = term
    if op == "app":
        result = translate(e, parts[0], ctx)
        for arg in parts[1:]:
            result = e.app(result, translate(e, arg, ctx))
        return result
    if op == "let":
        name, ty, value, body = parts
        return e.let(translate(e, ty, ctx), translate(e, value, ctx),
                     translate(e, body, ctx + (name,)))
    name, ty, body = parts
    return getattr(e, op)(translate(e, ty, ctx), translate(e, body, ctx + (name,)))


def transport(e, binders, source, target, params=(), body="h"):
    """Identity transport from source to target succeeds only by conversion."""
    ty, val = target, body
    for name, domain in reversed([*binders, ("h", source)]):
        ty, val = pi(name, domain, ty), lam(name, domain, val)
    e.decl("transport", translate(e, ty), translate(e, val), params)
    return e


class Conversion(unittest.TestCase):
    def setUp(self):
        self.e = Example()

    def verdict(self, status, msg=""):
        result, text = decide(BytesIO(self.e.bytes()))
        self.assertEqual(status, result, text)
        self.assertIn(msg, text)

    def test_function_eta_both_orientations_and_nested(self):
        for reverse, partial in product((False, True), repeat=2):
            with self.subTest(reverse=reverse, partial=partial):
                self.e = e = Example()
                fn = pi("x", "A", pi("y", "A", "A"))
                tail = app("f", "x") if partial else lam("y", "A", app("f", "x", "y"))
                binders = [("A", e.type), ("f", fn), ("D", pi("t", fn, e.prop))]
                pair = [app("D", "f"), app("D", lam("x", "A", tail))]
                transport(e, binders, *(pair[::-1] if reverse else pair))
                self.verdict(0)

    def test_dependent_eta(self):
        e = self.e
        fn = pi("x", "A", app("P", "x"))
        binders = [("A", e.type), ("P", pi("x", "A", e.type)), ("f", fn),
                   ("D", pi("t", fn, e.prop))]
        transport(e, binders, app("D", "f"), app("D", lam("x", "A", app("f", "x"))))
        self.verdict(0)

    def test_eta_cannot_capture_an_outer_variable(self):
        e = self.e
        fn = pi("x", "A", "A")
        binders = [("A", e.type), ("z", "A"), ("f", fn), ("D", pi("t", fn, e.prop))]
        transport(e, binders, app("D", "f"), app("D", lam("x", "A", app("f", "z"))))
        self.verdict(1, "different neutral heads")

    def test_distinct_data_variables(self):
        e = self.e
        binders = [("A", e.type), ("x", "A"), ("y", "A"), ("F", pi("t", "A", e.prop))]
        transport(e, binders, app("F", "x"), app("F", "y"))
        self.verdict(1, "different neutral heads")

    def test_distinct_families(self):
        e = self.e
        family = pi("x", "A", e.prop)
        binders = [("A", e.type), ("x", "A"), ("P", family), ("Q", family)]
        transport(e, binders, app("P", "x"), app("Q", "x"))
        self.verdict(1)

    def test_irrelevance_is_for_proofs_not_propositions(self):
        e = self.e
        binders = [("P", e.prop), ("Q", e.prop), ("F", pi("p", e.prop, e.prop))]
        transport(e, binders, app("F", "P"), app("F", "Q"))
        self.verdict(1)

    def test_proofs_in_dependent_argument_in_all_universes(self):
        e = self.e
        u = e.name("u")
        sort = e.expr("sort", e.level("param", u))
        binders = [("A", sort), ("x", "A"), ("P", pi("a", "A", e.prop)),
                   ("p", app("P", "x")), ("q", app("P", "x")),
                   ("F", pi("a", "A", pi("t", app("P", "a"), e.prop)))]
        transport(e, binders, app("F", "x", "p"), app("F", "x", "q"), (u,))
        self.verdict(0)

    def test_proof_function_in_prop(self):
        e = self.e
        proof = pi("x", "A", app("P", "x"))
        binders = [("A", e.type), ("P", pi("x", "A", e.prop)), ("f", proof),
                   ("g", proof), ("F", pi("t", proof, e.prop))]
        transport(e, binders, app("F", "f"), app("F", "g"))
        self.verdict(0)

    def test_let_annotation_and_application_keep_the_local_context(self):
        e = self.e
        binders = [("P", e.prop), ("p", "P"), ("q", "P"), ("F", pi("x", "P", e.prop))]
        left, right = app("F", "p"), app("F", "q")
        body = ("let", "z", right, "h", app(lam("w", left, "w"), "z"))
        transport(e, binders, left, right, body=body)
        self.verdict(0)

    def test_irrelevance_does_not_excuse_mistyped_argument(self):
        e = self.e
        binders = [("P", e.prop), ("Q", e.prop), ("p", "P"), ("q", "Q"),
                   ("F", pi("x", "P", e.prop))]
        transport(e, binders, app("F", "p"), app("F", "q"))
        self.verdict(1)

    def test_rigid_predicate_and_opaque_proofs(self):
        e = self.e
        p = e.pi(e.prop, e.pi(e.x, e.y))
        identity = e.lam(e.prop, e.lam(e.x, e.x))
        x = e.const(e.decl("one", p, identity, tag="thm"))
        y = e.const(e.decl("two", p, identity, tag="thm"))
        family = e.const(e.decl("family", e.pi(p, e.prop), e.lam(p, p), tag="opaque"))
        transport(e, [], app(family, x), app(family, y))
        self.verdict(0)

    def test_opaque_data_cannot_unfold(self):
        e = self.e
        x = e.const(e.decl("first", e.type, e.prop, tag="opaque"))
        y = e.const(e.decl("second", e.type, e.prop, tag="opaque"))
        transport(e, [], x, y)
        self.verdict(1)

    def test_symbolic_type_can_be_positive(self):
        e = self.e
        u = e.name("u")
        sort = e.expr("sort", e.level("param", u))
        binders = [("A", sort), ("p", "A"), ("q", "A"), ("F", pi("x", "A", e.prop))]
        transport(e, binders, app("F", "p"), app("F", "q"), (u,))
        self.verdict(1)

    def test_disjoint_regions_must_not_invent_a_conversion_rule(self):
        # A : Sort u. The two opaque instances coincide if u > 0, and at
        # u = 0 their outputs are proofs. Neither argument holds uniformly.
        e = self.e
        a, b = e.name("u"), e.name("v")
        u = e.level("param", a)
        sort = e.expr("sort", u)
        ty = e.pi(sort, e.pi(e.x, e.y))
        f = e.decl("opaqueId", ty, e.lam(sort, e.lam(e.x, e.x)), (a, b), tag="opaque")
        left = app(e.const(f, u, u), "A", "x")
        right = app(e.const(f, u, e.level("max", [u, e.one])), "A", "x")
        binders = [("A", sort), ("x", "A"), ("F", pi("t", "A", e.prop))]
        transport(e, binders, app("F", left), app("F", right), (a,))
        self.verdict(2, "nonuniform proof conversion")

    def test_missing_context_is_undecided(self):
        nf = Normal(Budget())
        with self.assertRaises(Decline):
            nf.equal_types(nf.make("V", 0), nf.make("V", 1))

    def test_componentwise_spectrum(self):
        z, (x, y) = simultaneous(2)
        self.assertTrue(z.zero)
        self.assertFalse(x.zero)
        self.assertTrue(x.imax(z).zero)
        expr = x.join(z.succ()).imax(y)
        expected = tuple(a.join(zero.succ()).imax(b) for zero, (a, b) in regions(2))
        self.assertEqual(expr.parts, expected)


if __name__ == "__main__":
    unittest.main()
