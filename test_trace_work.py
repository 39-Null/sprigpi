import unittest
from io import BytesIO

from test_sprigpi import Example
from trace_work import trace


class TraceTests(unittest.TestCase):
    def example(self):
        e = Example()
        e.decl("first", e.type, e.prop)
        e.decl("second", e.type, e.prop)
        return e.bytes()

    def test_completed(self):
        rows = []
        result = trace(BytesIO(self.example()), rows.append)
        self.assertIsNone(result["stop"])
        self.assertEqual([x["name"] for x in rows], [("first",), ("second",)])
        self.assertEqual(sum(x["ticks"] for x in rows), result["steps"])
        self.assertEqual(sum(x["installed"] for x in rows), 2)

    def test_interruption(self):
        rows = []
        result = trace(BytesIO(self.example()), rows.append, 1)
        self.assertEqual(result["stop"]["reason"], "work budget")
        self.assertEqual(rows[-1]["state"], "interrupted")
        self.assertEqual(rows[-1]["ticks"], 2)
        self.assertEqual(rows[-1]["installed"], 0)

    def test_format_failure(self):
        rows = []
        result = trace(BytesIO(self.example()+b'\n{"wrong":true}'), rows.append)
        self.assertIsNotNone(result["stop"])
        self.assertEqual(len(rows), 2)
        self.assertTrue(all(row["state"] == "returned" for row in rows))
