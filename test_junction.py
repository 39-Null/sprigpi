"""Exact child edits and eviction of a transient declaration."""
from unittest import TestCase
from unittest.mock import patch
from kernel import PassCache, _edit_key
from stream import Declaration, Decline
from test_spines import private


class JunctionTests(TestCase):
    def test_probe_requires_complete_key(self):
        nf = private().nf
        a, b = [nf.make("Rigid", (s,), ()) for s in "AB"]
        self.assertEqual(a, 0)  # zero is an ordinary cached answer
        x, y = nf.make("V", 0), nf.make("V", 1)
        self.assertIsNone(nf._edge(x, 0, -1, a))
        self.assertEqual(nf.instantiate(x, a), a)
        self.assertEqual(nf._edge(x, 0, -1, a), a)
        for key in ((y, 0, -1, a), (x, 1, -1, a), (x, 0, -2, a),
                    (x, 0, -1, b), (x, 0, -1, None)):
            self.assertIsNone(nf._edge(*key))
        self.assertEqual(nf.instantiate(x, b), b)
        self.assertNotEqual(_edit_key(x, 0, -1, a), _edit_key(x + 65536, 0, -1, a))

    def test_nested_variable_is_not_captured(self):
        nf = private().nf
        x, y, z = [nf.make("V", i) for i in range(3)]
        domain = nf.make("Rigid", ("D",), ())
        for tag in ("Lam", "Pi"):
            pair = nf.make("App", y, x)
            expected = nf.make("App", z, x)
            self.assertEqual(nf.edit(pair, 1, -1, y), expected)
            outer = nf.make(tag, domain, pair)
            self.assertEqual(nf.instantiate(outer, y), nf.make(tag, domain, expected))
            self.assertEqual(nf.instantiate(outer, x), outer)

    def test_beta_after_exact_hit(self):
        nf = private().nf
        x = nf.make("V", 0)
        f = nf.make("Rigid", ("F",), ())
        pair = nf.make("App", x, f)
        ident = nf.make("Lam", f, x)
        self.assertEqual(nf.instantiate(x, ident), ident)
        self.assertEqual(nf.instantiate(pair, ident), f)
        self.assertEqual(nf.instantiate(pair, f), nf.make("App", f, f))

    def test_no_effect_for_small_or_fixed_pass(self):
        for adaptive, size, cost in ((True, 255, 1), (False, 300, 1), (True, 256, 0)):
            p = private(adaptive)
            p.budget.declarations = size
            nf = p.nf
            c = nf.make("Rigid", ("C",), ())
            x = nf.make("V", 0)
            nf.instantiate(x, c)
            self.assertEqual(nf._edge(x, 0, -1, c), c if not cost else None)
            before = p.budget.steps
            self.assertEqual(nf.instantiate(c, x), c)
            self.assertEqual(p.budget.steps, before + cost)

    def test_discard_temporary_suffix_keep_prefix(self):
        for adaptive, count, keep in ((True, 256, True), (True, 255, False),
                                     (False, 256, False)):
            p = private(adaptive)
            p.budget.declarations = count
            nf = p.nf
            cache = PassCache()
            a, x = nf.make("Rigid", ("A",), ()), nf.make("V", 0)
            nf.instantiate(x, a)
            cache.keep(p)
            d = Declaration("axiom", ("Late",), (), 0, None)
            def large(*_):
                b = nf.make("Rigid", ("B",), ())
                nf.instantiate(x, b)
                for j in range(24576):
                    nf.make("Rigid", (j,), ())
                nf.proof_step = True
            with patch.object(p, "check", side_effect=large):
                q = cache.checked(p.raw, p.known, p.budget, p.zero, d, ())
            self.assertIs(q, p)
            self.assertTrue(q.nf.proof_step)
            spent = p.budget.steps
            peak = len(nf.nodes)
            cache.keep(q)
            self.assertEqual(p.budget.steps, spent)
            self.assertEqual(bool(cache.slots), keep)
            if keep:
                self.assertEqual(p.budget.peak_nodes, peak)
                self.assertEqual(len(nf.nodes), 2)
                self.assertFalse(q.nf.proof_step)
                self.assertEqual(nf._edge(x, 0, -1, a), a)
                c = nf.make("Rigid", ("C",), ())
                self.assertEqual(c, 2)
                self.assertIsNone(nf._edge(x, 0, -1, c))
                self.assertEqual(nf.instantiate(x, c), c)

    def test_aborted_visit_never_published(self):
        p = private()
        cache = PassCache()
        cache.keep(p)
        d = Declaration("axiom", ("Late",), (), 0, None)
        def fail(*_):
            p.nf.make("V", 0)
            raise Decline("work budget")
        with patch.object(p, "check", side_effect=fail):
            with self.assertRaisesRegex(Decline, "work budget"):
                cache.checked(p.raw, p.known, p.budget, p.zero, d, ())
        self.assertFalse(cache.slots)
