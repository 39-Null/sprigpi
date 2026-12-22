"""Check retention, rollback and lossless encoding independently of archive verdicts."""
import gc
from io import BytesIO
from itertools import product
import sys
import unittest
from unittest.mock import patch
from weakref import ref

from kernel import Budget, Pass, PassCache, _edit_key
from levels import regions
from sprigpi import decide
from stream import Reader, Reject
from test_shortcuts import gate


def arena():
    zero, _ = next(regions(0))
    return Pass(Reader(), {}, Budget(), zero)


class Lifetime(unittest.TestCase):
    def test_callback_live_through_cache(self):
        run = arena()
        cache = PassCache()
        cache.keep(run)
        owner = ref(run)
        fn = run.nf.constant
        del run
        gc.collect()
        self.assertIsNotNone(owner())
        with self.assertRaisesRegex(Reject, "undeclared constant"):
            fn(("unbound",), ())
        cache.clear()
        gc.collect()
        self.assertIsNone(owner())
        with self.assertRaises(ReferenceError):
            fn(("unbound",), ())

    @unittest.skipUnless(sys.implementation.name == "cpython", "requires immediate deallocation")
    def test_detached_pass_needs_no_cyclic_collection(self):
        enabled = gc.isenabled()
        try:
            gc.disable()
            run = arena()
            objects = [ref(obj) for obj in (run, run.raw, run.nf, run.budget)]
            del run
            self.assertTrue(all(handle() is None for handle in objects))
        finally:
            if enabled:
                gc.enable()

    def test_cache_refuses_oversize_without_keeping_callback(self):
        run = arena()
        run.typed.update(dict.fromkeys(range(32769), 0))
        cache = PassCache()
        cache.keep(run)
        self.assertFalse(cache.slots)
        handle = ref(run)
        del run
        gc.collect()
        self.assertIsNone(handle())


class EditMemo(unittest.TestCase):
    def test_disjoint_keys_and_boundaries(self):
        ids = (-1,0,1,255,256,65534,65535,65536,65537,2**40)
        seen = set()
        for args in product(ids, (-1,0,1,2**14,2**35), (-2,-1,0,1), (*ids,None)):
            key = _edit_key(*args)
            self.assertNotIn(key, seen)
            seen.add(key)
            if isinstance(key, int):
                self.assertEqual(args,(key & 65535, key >> 32, -1, key >> 16 & 65535))
            else:
                self.assertEqual(args,key)

    def test_same_binder_different_replacements(self):
        nf = arena().nf
        x = nf.make("V", 0)
        values = [nf.make("Rigid", (str(i),), ()) for i in range(512)]
        for value in [*values, *values[::-1]]:
            self.assertEqual(nf.instantiate(x, value), value)
        self.assertEqual(len(nf.edits), len(values))
        self.assertTrue(all(type(key) is int for key in nf.edits))

    def test_rollback_reuses_term_id_without_stale_edit(self):
        run = arena()
        nf = run.nf
        x = nf.make("V", 0)
        y = nf.make("V", 1)
        self.assertEqual(nf.instantiate(x, y), y)
        original = nf.edits.copy()
        marker = run.checkpoint()
        z = nf.make("V", 2)
        self.assertEqual(nf.instantiate(y, z), x)
        self.assertEqual(nf.instantiate(x, z), z)
        self.assertGreater(len(nf.edits), len(original))
        run.rewind(marker)
        self.assertEqual(nf.edits, original)
        new = nf.make("Rigid", ("B",), ())
        self.assertEqual(new, z)
        self.assertEqual(nf.instantiate(x, new), new)

    def test_independent_unpacked_substitution(self):
        for a,b,c,mode in product((True,False),repeat=4):
            for fault in (None,"free","type","unknown","bad-input","bad-level"):
                data = gate(a,b,c,mode,fault)
                initial = decide(BytesIO(data))
                with patch("kernel._edit_key", lambda *args: args):
                    self.assertEqual(initial, decide(BytesIO(data)))
                if fault:
                    self.assertNotEqual(initial[0],0)
                else:
                    self.assertEqual(initial[0],0 if (a or b)==c else 1)


if __name__ == "__main__":
    unittest.main()
