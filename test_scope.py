"""Generated scope examples, independent of the evaluation archive."""
import unittest
from io import BytesIO

from sprigpi import decide
from test_recursor import relation, bind, app, lam, translate
from test_families import install
from test_sprigpi import Example


def suspended():
    """A neutral At.rec over two unrelated variables triggers the K guard."""
    b = relation(True)
    e = install(b)
    t = e.prop
    eq = app(e.const(b.name, e.one), t, "a")
    prefix = [("a", t), ("b", t), ("p", app(eq, "b"))]
    motive = lam("x", t, lam("h", app(eq, "x"), e.type))
    rec = e.const(b.rec_name, e.level("succ", e.one), e.one)
    rhs = app(rec, t, "a", motive, e.prop, "b", "p")
    body = translate(e, bind(prefix, rhs, lam))
    good = translate(e, bind(prefix, e.type))
    bad = translate(e, bind(prefix, e.prop))
    return e, body, good, bad


class ScopedGuards(unittest.TestCase):
    def test_unrelated_valid(self):
        e, body, good, _ = suspended()
        e.decl("suspended", good, body)
        e.decl("closed", e.type, e.prop)
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 0)

    def test_unrelated_invalid(self):
        e, body, good, _ = suspended()
        e.decl("suspended", good, body)
        e.decl("bad", e.prop, e.prop)
        code, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(code, 1)
        self.assertIn("different universe levels", msg)

    def test_uncertain_conversion_stays_local(self):
        e, body, _, bad = suspended()
        e.decl("suspended", bad, body)
        code, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(code, 2)
        self.assertIn("unresolved reflexive index conversion", msg)

    def test_uncertain_conversion_replayed_through_alias(self):
        e, body, good, bad = suspended()
        n = e.decl("suspended", good, body)
        m = e.decl("alias", good, e.const(n))
        e.decl("bad", bad, e.const(m))
        code, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(code, 2)
        self.assertIn("unresolved reflexive index conversion", msg)


class CompressedContext(unittest.TestCase):
    def test_compare_all_slots_against_tuple(self):
        from kernel import _extend
        flat = ()
        compact = ()
        for i in range(290):
            slot = ((i // 13) % 4, None if i % 42 else i)
            compact = _extend(compact, slot)
            flat += (slot,)
            self.assertEqual(len(compact), len(flat))
            for j in range(len(flat)):
                self.assertEqual(compact[-1-j], flat[-1-j])

    @staticmethod
    def nested(depth, index):
        e = Example()
        body = e.expr("bvar", index)
        for _ in range(depth):
            body = e.let(e.type, e.prop, body)
        e.decl("nested", e.type, body)
        return decide(BytesIO(e.bytes()))

    def test_logical_index_boundaries(self):
        for depth in (95, 96, 97, 500):
            with self.subTest(depth=depth):
                self.assertEqual(self.nested(depth, depth-1)[0], 0)
                code, msg = self.nested(depth, depth)
                self.assertEqual(code, 1)
                self.assertIn("free variable", msg)

    def test_outer_binding_across_mixed_runs(self):
        for index, expected in ((201, 0), (200, 1), (99, 1), (98, 0)):
            with self.subTest(index=index):
                e = Example()
                # Compare the variable at the point of use. A final type
                # mismatch under 202 Pis would hit the separate conversion
                # depth guard before reaching the offending index.
                body = e.let(e.type, e.expr("bvar", index), e.x)
                # Distinct types force a real lookup across both boundaries.
                for count, domain in ((99, e.type), (102, e.prop), (1, e.type)):
                    for _ in range(count):
                        body = e.lam(domain, body)
                ty = e.type
                for count, domain in ((99, e.type), (102, e.prop), (1, e.type)):
                    for _ in range(count):
                        ty = e.pi(domain, ty)
                e.decl("mixed", ty, body)
                code, msg = decide(BytesIO(e.bytes()))
                self.assertEqual(code, expected, msg)

    def test_uncompressible_context_still_declines(self):
        e = Example()
        body = e.expr("bvar", 98)
        for i in range(99):
            body = e.lam(e.prop if i % 2 else e.type, body)
        e.decl("wide", e.type, body)
        code, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(code, 2)
        self.assertIn("binder depth", msg)

    def test_dependent_domain_weakened_by_full_logical_distance(self):
        e = Example()
        body = e.expr("bvar", 141)
        ty = e.expr("bvar", 142)
        for _ in range(141):
            body = e.lam(e.type, body)
            ty = e.pi(e.type, ty)
        body = e.lam(e.type, e.lam(e.x, body))
        ty = e.pi(e.type, e.pi(e.x, ty))
        e.decl("weaken", ty, body)
        code, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(code, 0, msg)


class ClosedSharing(unittest.TestCase):
    def test_unused_rhs_still_checked(self):
        e = Example()
        e.decl("unused", e.type, e.let(e.prop, e.prop, e.prop))
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 1)

    def test_universe_cache_is_not_shared(self):
        e = Example()
        name = e.identity()
        # The same raw identity is used at different universe arguments.
        low = e.const(name, 0)
        high = e.const(name, e.one)
        a = e.pi(e.prop, e.pi(e.x, e.y))
        b = e.pi(e.type, e.pi(e.x, e.y))
        e.decl("together", b, e.let(a, low, high))
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 0)
        e.decl("mismatch", a, e.let(a, low, high))
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 1)
