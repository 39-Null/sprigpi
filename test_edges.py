"""Boundary and differential checks for storage and independent input guards."""
from io import BytesIO
import json
import random
import unittest
from unittest.mock import patch

from kernel import Budget, check
from sprigpi import decide
from stream import _Expressions, Decline, InputLimits, Reader
from test_sprigpi import Example
from test_wire import conversion


class Edges(unittest.TestCase):
    def test_pair_fields_round_trip(self):
        table = _Expressions()
        table.extend([("sort", 0)]*40000)
        self.assertEqual(table.words.itemsize, 4)
        self.assertEqual(table.wide.itemsize, 8)
        for tag in ("app", "lam", "forallE"):
            for x in (0, 16383, 16384, (1 << 31)-1, -1, -16384, -16385):
                for y in (0, 16383, 16384, (1 << 31)-1, -1, -16384, -16385):
                    pos = len(table)
                    a = x if x >= 0 else pos + x
                    b = y if y >= 0 else pos + y
                    t = (tag, a, b)
                    before = len(table.wide)
                    table.append(t)
                    self.assertEqual(table[pos], t)
                    self.assertEqual(table[-1], t)
                    ok = all(v < 16384 or 1 <= pos-v <= 16384 for v in (a,b))
                    self.assertEqual(len(table.wide), before+int(not ok))
                    self.assertEqual(len(table.other), 0)

    def test_unary_payloads_and_large_indices(self):
        a = _Expressions()
        a.extend([("app",0,0)]*4096)
        for kind in ("sort","bvar"):
            for n in (0,1,32767,2**28-1,2**28,2**31-1):
                before = len(a.other)
                a.append((kind,n))
                self.assertEqual(len(a.other), before+int(n>=1<<28))
                self.assertEqual(a[-1],(kind,n))
        for row in (("const",("a",),()), ("proj",("a",),0,1),("natVal","0"),
                    ("letE",2**30,1,2), ("strVal","xyz"), ("byteArrayVal","ab")):
            a.append(row)
            self.assertEqual(a[-1],row)

    def test_dense_far_reference_fallback(self):
        a = _Expressions()
        a.extend([("sort",0)]*33000)
        for j in range(513):
            a.append(("app",16384,16385))
        self.assertEqual(len(a.wide), 513)
        self.assertEqual(a[-513:], [("app",16384,16385)]*513)

    def test_random_access_against_list(self):
        rng = random.Random(214195)
        truth = []
        table = _Expressions()
        for idx in range(67100):
            if not idx or idx % 41 == 0:
                item = ("bvar",rng.randrange(1<<31))
            elif idx%47 == 0:
                item = ("const",("C",idx),())
            elif idx%23 == 0:
                # Reusing syntax from earlier slots must rebase both fields.
                item = table[rng.randrange(idx)]
            else:
                item = (rng.choice(("app","lam","forallE")),rng.randrange(idx),rng.randrange(idx))
            table.append(item)
            truth.append(item)
            self.assertEqual(table[idx],item)
        self.assertEqual(list(table), truth)
        self.assertEqual(table[-4:1:-7],truth[-4:1:-7])
        self.assertEqual(table[::4095],truth[::4095])
        for pos in (-len(truth)-1,len(truth)):
            with self.assertRaises(IndexError):
                table[pos]

    def test_graph_scope_after_rebased_metadata(self):
        ex = Example()
        for _ in range(17000):
            ex.expr("sort", 0)
        w = ex.expr("bvar", 2**31-1)
        v = ex.expr("bvar", 32)
        a = ex.app(v,w)
        for _ in range(16500):
            ex.expr("sort",0)
        copy = ex.expr("mdata", {"data":{},"expr":a})
        lam = ex.lam(v,copy)
        ex.identity()
        reader = Reader()
        list(reader.read(BytesIO(ex.bytes())))
        self.assertEqual(reader.exprs[copy], ("app",v,w))
        self.assertEqual(reader.exprs[a], reader.exprs[copy])
        self.assertEqual(reader.widths_expr[copy], 2**31)
        self.assertEqual(reader.widths_expr[lam], 2**31-1)
        self.assertGreaterEqual(len(reader.exprs.wide),2)

    def test_contextual_guards_independent_of_file(self):
        ex = Example()
        ex.identity()
        data = ex.bytes()
        general = [row for row in data.splitlines(True)
                   if not {"app","lam","forallE"}.intersection(json.loads(row))]
        n, size = len(general), sum(map(len,general))
        with patch("stream.GENERAL_RECORDS",n),patch("stream.GENERAL_BYTES",size):
            self.assertEqual(decide(BytesIO(data))[0],0)
            x = ex.x
            for _ in range(10000):
                x = ex.pi(ex.prop,ex.lam(ex.prop,ex.app(ex.y,x)))
            more = ex.bytes()
            self.assertEqual(decide(BytesIO(more))[0],0)
            # A definition, metadata or literal cannot borrow the expanded allowance.
            ex.expr("mdata",{"data":{},"expr":x})
            code,msg = decide(BytesIO(ex.bytes()))
            self.assertEqual(code,2)
            self.assertIn("variable record budget",msg)
        for key, limit in (("GENERAL_RECORDS",n-1),("GENERAL_BYTES",size-1)):
            with patch("stream."+key,limit):
                self.assertIn("variable record budget",decide(BytesIO(data))[1])
        for cap in (InputLimits(len(more.splitlines())-1,len(more),len(more)),
                    InputLimits(len(more.splitlines()),len(more)-1,len(more))):
            with self.assertRaisesRegex(Decline,"file budget"):
                check(Reader(cap),BytesIO(more),Budget())

    def test_packed_nodes_do_not_validate_malformed_forms(self):
        ex = Example()
        ex.identity()
        for i in range(4100):
            ex.expr("sort", 0)
        key = ex.next["ie"]
        for data, expected in [
            ({"app":{"fn":ex.x,"arg":key}}, "expected a prior node"),
            ({"app":{"fn":ex.x,"arg":True}}, "natural number out of scope"),
            ({"app":{"fn":0,"arg":0,"body":2}}, "record shape"),
            ({"lam":{"name":0,"type":0,"body":2,"binderInfo":"other"}}, "binder annotation"),
            ({"forallE":{"name":999,"type":0,"body":2,"binderInfo":"implicit"}}, "expected a prior node"),
        ]:
            data["ie"]=key
            code, detail = decide(BytesIO(ex.bytes()+json.dumps(data).encode()))
            self.assertEqual(code,2)
            self.assertIn(expected,detail)

    def test_last_wrong_argument_and_strict_ticks(self):
        good = conversion(20500,20500)
        wrong = conversion(20500,20499)
        code, detail = decide(BytesIO(good))
        self.assertEqual(code,0,detail)
        steps = int(detail.split(" steps")[0].split()[-1])
        self.assertGreater(steps,41000)
        self.assertEqual(decide(BytesIO(good),steps)[0],0)
        self.assertEqual(decide(BytesIO(good),steps-1)[0],2)
        self.assertEqual(decide(BytesIO(wrong))[0],1)
        self.assertIn("invalid UTF-8",decide(BytesIO(wrong+b"\xff"))[1])
