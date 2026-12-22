"""Closed endomorphism chains, wire validation and hard resource bounds."""
from io import BytesIO
import json
import unittest
from unittest.mock import patch

from kernel import Budget, Normal
from stream import Decline, Reader
from sprigpi import decide
from test_literals_indices import numbers
from test_families import install
from test_recursor import app, lam, translate
from test_sprigpi import Example


def peano(name="Tally"):
    b, T, Z, S = numbers("end", "push")
    for row in b.e.rows:
        if row.get("in") == b.name:
            row["str"]["str"] = name
    return b, install(b), T, Z, S


def repeat(e, s, x, count):
    for i in range(count):
        x = e.app(s, x)
    return x


def assume(e, name, ty):
    slot = e.name(name)
    e.rows.append({"axiom": dict(name=slot, levelParams=[], type=ty, isUnsafe=False)})
    return e.const(slot)


def conversion(m, n, *, split=False, wrong=False, transparent=False):
    _, e, T, Z, S = peano()
    P = assume(e, "P", e.pi(T, e.type))
    x = repeat(e, S, Z, m)
    if transparent:
        x = e.const(e.decl("left", T, x))
    h = assume(e, "proof", e.app(P, x))
    tail = e.prop if wrong else Z
    if split:
        a = repeat(e, S, tail, n // 2)
        # A transparent definition interrupts the raw application chain.
        tail = e.const(e.decl("prefix", T, a))
        n -= n // 2
    y = repeat(e, S, tail, n)
    e.decl("ascribed", e.app(P, y), h)
    return e.bytes()


class Chains(unittest.TestCase):
    def exact(self, raw, code):
        result, message = decide(BytesIO(raw))
        self.assertEqual(result, code, message)

    def test_equal_distinct_and_split(self):
        for split in (False, True):
            for m, n in ((0, 0), (1, 2), (2, 1), (2, 2), (13, 0), (64, 64),
                         (100, 101), (101, 100), (520, 520)):
                self.exact(conversion(m, n, split=split), int(m != n))

    def test_deep_closed_chain(self):
        self.exact(conversion(20000, 20000), 0)
        self.exact(conversion(20000, 19999), 1)
        self.exact(conversion(19000, 19000, transparent=True), 0)

    def test_actual_leaf_must_be_checked(self):
        self.exact(conversion(17, 17, wrong=True), 1)
        self.exact(conversion(21000, 21000, wrong=True), 1)

    def test_type_query_and_replay(self):
        b, e, T, Z, S = peano("Stair")
        c = e.const(e.decl("path", T, repeat(e, S, Z, 19600)))
        motive = lam("n", T, e.type)
        step = lam("n", T, lam("ih", e.type, T))
        annot = translate(e, app(e.const(b.rec_name, e.level("succ", e.one)),
                                 motive, e.prop, step, c))
        e.decl("ok", annot, Z)
        self.exact(e.bytes(), 0)
        e.decl("bad", annot, e.prop)
        self.exact(e.bytes(), 1)

    def test_every_edge_counts(self):
        code, why = decide(BytesIO(conversion(6000, 6000)), 4000)
        self.assertEqual(code, 2)
        self.assertIn("work budget", why)

    def test_open_runs_cannot_be_stored(self):
        n = Normal(Budget())
        f = n.make("Rigid", ("f",), ())
        x = n.make("V", 0)
        with self.assertRaises(Decline):
            n.copies(f, x, 8)
        with self.assertRaises(Decline):
            n.copies(f, f, 262145)


class Wire(unittest.TestCase):
    def test_late_error_precedes_early_unsupported_item(self):
        e = Example()
        e.rows.append(dict(unsupported={}))
        for _ in range(600):
            e.expr("sort", 0)
        for bad in (b'{"ie":900,"strVal":"\\ud800"}', b'{"ie":900,"byteArrayVal":"ab1"}'):
            self.assertEqual(decide(BytesIO(e.bytes()+bad))[0], 1)
        self.assertEqual(decide(BytesIO(e.bytes()+b'{"ie":900,"strVal":"a","strVal":"x"}'))[0], 2)

    def test_no_separator_needed_for_iterable(self):
        e = Example()
        for _ in range(600):
            e.expr("sort", 0)
        e.identity()
        blobs = [json.dumps(x).encode() for x in e.rows]
        self.assertEqual(list(Reader().records(iter(blobs))), [json.loads(b) for b in blobs[1:]])
        self.assertEqual(decide(iter(blobs))[0], 0)

    def test_bounded_file_reads(self):
        class Row(BytesIO):
            def readline(inner, size):
                self.assertGreater(size, 0)
                self.assertLessEqual(size, 1025)
                return super(Row, inner).readline(size)
        with patch("stream.MAX_BYTES", 1024):
            s = Row(b"x" * 10240)
            self.assertEqual(decide(s)[0], 2)
            self.assertEqual(s.tell(), 1025)

    def test_last_byte_and_last_row(self):
        e = Example()
        e.identity()
        src = e.bytes()
        with patch("stream.MAX_BYTES", len(src)), patch("stream.MAX_RECORDS", len(e.rows)):
            self.assertEqual(decide(BytesIO(src))[0], 0)
            self.assertEqual(decide(BytesIO(src+b"\n"))[0], 2)
            self.assertEqual(decide(BytesIO(src[:-1]))[0], 0)
        with patch("stream.MAX_RECORDS", len(e.rows)-1):
            self.assertEqual(decide(BytesIO(src))[0], 2)
