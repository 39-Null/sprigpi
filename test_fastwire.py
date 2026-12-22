"""Differential tests for fixed ASCII records and narrow width storage."""
from io import BytesIO
from itertools import product
import json
from unittest import TestCase
from unittest.mock import patch

from sprigpi import decide
from stream import Decline, Reader, Reject, decode_record, unique
from test_sprigpi import Example


class FastWireTests(TestCase):
    def test_two_orderings_and_whitespace(self):
        # Include integers outside the semantic range. Lexing alone must
        # retain their whole values until a reference is actually required.
        numbers = (0, 1, 20, 2**31-1, 2**31, 9999999999)
        for idx, fn, arg in product(numbers, repeat=3):
            for item in ({"ie": idx, "app": {"fn": fn, "arg": arg}},
                         {"app": {"arg": arg, "fn": fn}, "ie": idx}):
                for separators, suffix in [((",", ":"), ""), ((", ", ": "), "\r\n")]:
                    raw = (json.dumps(item, separators=separators)+suffix).encode()
                    with patch("stream._strict_decode", side_effect=AssertionError("missed path")):
                        self.assertEqual(decode_record(raw), item)

    def test_mutation_against_strict_json(self):
        def reference(raw):
            return json.loads(raw.decode(), object_pairs_hook=unique)
        for base in (b'{"app":{"arg":9,"fn":12},"ie":15}\n',
                     b'{"ie":0,"app":{"fn":2,"arg":3}}'):
            for i, old in enumerate(base):
                for byte in b' 0129+.:,{}[]"\\\r\t\n':
                    raw = base[:i] + bytes([byte]) + base[i+1:]
                    try:
                        expected = reference(raw)
                    except (ValueError, Decline) as err:
                        with self.assertRaises(type(err)):
                            decode_record(raw)
                    else:
                        self.assertEqual(decode_record(raw), expected)

    def test_wire_errors_keep_precedence(self):
        e = Example()
        e.decl("ill", e.prop, e.prop)
        correct = b'{"ie":12,"app":{"fn":0,"arg":1}}\n'
        for malformed, expected in [
                (b'{"ie":1,"app":{"fn":2,"arg":01}}', 2),
                (b'{"ie":1,"app":{"fn":2,"arg":3,"arg":4}}', 2),
                (b'{"ie":1,"app":{"fn":2,"arg":3},"ie":1}', 2),
                (b'{"ie":1,"app":{"fn":2,"arg":"\\ud800"}}', 1),
                (b'{"ie":1,"app":{"fn":2,"arg":3}}\xff', 1)]:
            self.assertEqual(decide(BytesIO(e.bytes() + correct + malformed))[0], expected)
        with self.assertRaises(Reject):
            decode_record(b'{"app":{"arg":"\\udffe","fn":3},"ie":9}')

    def test_bad_reference_order_and_shape(self):
        e = Example()
        i = e.next["ie"]
        for val, msg in [({"fn": i, "arg": False}, "expected a prior node"),
                         ({"fn": 0, "arg": True}, "natural number out of scope"),
                         ({"fn": 0, "arg": 2**31}, "natural number out of scope"),
                         ({"fn": 0, "arg": i}, "expected a prior node"),
                         ({"fn": 0, "extra": 1}, "record shape"),
                         ([0, 1], "record shape")]:
            raw = e.bytes() + json.dumps({"ie": i, "app": val}).encode()
            with self.assertRaisesRegex(Decline, msg):
                list(Reader().read(BytesIO(raw)))

    def test_width_promotes_without_losing_prefix(self):
        for width in (255, 256, 257, 2**31):
            e = Example()
            x = e.expr("bvar", 254)
            for _ in range(4097):
                x = e.app(x, e.prop)
            y = e.expr("bvar", width - 1)
            z = e.app(x, y)
            k = e.lam(e.type, z)
            e.identity()
            r = Reader()
            list(r.read(BytesIO(e.bytes())))
            self.assertEqual(r.widths_expr.itemsize, 1 if width <= 255 else 4)
            self.assertEqual(r.widths_expr[x], 255)
            self.assertEqual(r.widths_expr[y], width)
            self.assertEqual(r.widths_expr[z], width)
            self.assertEqual(r.widths_expr[k], width - 1)
