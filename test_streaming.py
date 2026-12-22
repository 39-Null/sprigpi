"""Single-pass wire checking, packed lookups and independent ceilings."""
import json
from io import BytesIO
import unittest
from unittest.mock import patch
import sprigpi
from kernel import Budget, check, _check_declarations
from stream import InputLimits, Reader, Decline, Reject, _Expressions
from test_sprigpi import Example
from test_wire import conversion


def buffered(reader, stream, budget):
    reader.exprs, reader.widths_expr = [], []
    _check_declarations(reader, reader.records(stream), budget)


class Streaming(unittest.TestCase):
    def test_no_data_read_twice(self):
        e = Example()
        for _ in range(4500):
            e.expr("sort", 0)
        e.identity()
        payload = e.bytes()
        from stream import decode_record
        with patch("stream.decode_record", wraps=decode_record) as calls:
            with patch.object(Reader,"records",side_effect=AssertionError("took snapshot")):
                code, why = sprigpi.decide(BytesIO(payload))
            self.assertEqual(code,0,why)
            self.assertEqual(calls.call_count,len(e.rows))

    def test_last_error_precedence(self):
        e = Example()
        e.decl("bad",e.prop,e.prop)
        start = e.bytes()
        for early in [start, start+b'{"unsupported":{}}\n']:
            for suffix in [b'{"ie":7,"strVal":"\\ud800"}', b'{"ie":9,"byteArrayVal":"GG"}',
                           b'{"ie":8,"strVal":"bad","strVal":"good"}', b'\xff',
                           b'{"ie":9,"sort":42}', b'{"ie":100,"sort":33}']:
                raw = early + suffix
                a = sprigpi.decide(BytesIO(raw))
                with patch.object(sprigpi,"check",buffered):
                    self.assertEqual(a,sprigpi.decide(BytesIO(raw)))
        for pending in ("pending_application","pending_k"):
            budget=Budget()
            setattr(budget,pending,True)
            with self.assertRaisesRegex(Reject, "invalid UTF-8"):
                check(Reader(),BytesIO(start+b'\xff'),budget)
            self.assertFalse(getattr(budget,pending))

    def test_early_semantic_line_restored(self):
        e=Example()
        e.decl("wrong",e.prop,e.prop)
        initial=len(e.rows)
        for _ in range(100):
            e.expr("sort",0)
        src=BytesIO(e.bytes())
        code,why=sprigpi.decide(src)
        self.assertEqual(code,1)
        self.assertIn(f"line {initial}:",why)
        self.assertEqual(src.tell(),len(e.bytes()))

    def test_exact_envelopes(self):
        e=Example()
        e.identity()
        raw=e.bytes()
        cap=InputLimits(len(e.rows),len(raw),max(map(len,raw.splitlines(keepends=True))))
        check(Reader(cap),BytesIO(raw),Budget())
        for k in ("records","total","row"):
            tighter=cap._replace(**{k:getattr(cap,k)-1})
            for src in (BytesIO(raw),iter(raw.splitlines(keepends=True))):
                with self.assertRaisesRegex(Decline, "row budget" if k=="row" else "file budget"):
                    check(Reader(tighter),src,Budget())
        for n in (0,-1,True,2**64,3.5):
            with self.assertRaises(ValueError):
                Reader(cap._replace(row=n))
        src=BytesIO(b"x"*10000)
        with self.assertRaisesRegex(Decline,"row budget"):
            check(Reader(InputLimits(300,9000,128)),src,Budget())
        self.assertEqual(src.tell(),129)

    def test_packed_forms(self):
        table=_Expressions()
        rows=[("bvar",i) for i in range(4096)]
        for a in (0,1,2**31-1):
            for b in (0,1,2**31-1):
                for kind in ("app","lam","forallE"):
                    rows.append((kind,a,b))
                rows.append(("letE",a,b,1))
        rows += [("const",("Foreign",1),()),("byteArrayVal","ab"),("proj",("T",),0,2)]
        table.extend(rows)
        self.assertEqual(list(table),rows)
        self.assertEqual(table[-1],rows[-1])
        self.assertEqual(table[4090:4110],rows[4090:4110])
        self.assertEqual(table.index(rows[-1]),len(rows)-1)
        with self.assertRaises(IndexError):
            _=table[-len(rows)-1]
        with self.assertRaises(IndexError):
            _=table[len(rows)]

    def test_wide_variable_and_metadata(self):
        e=Example()
        for _ in range(4100):
            e.expr("sort",0)
        x=e.expr("bvar",2**31-1)
        y=e.expr("mdata",{"expr":x,"data":{}})
        e.identity()
        r=Reader()
        list(r.read(BytesIO(e.bytes())))
        self.assertEqual(r.widths_expr[x],2**31)
        self.assertEqual(r.exprs[x],r.exprs[y])

    def test_closed_run_reuse(self):
        for wrong in (False,True):
            for split in (False,True):
                raw=conversion(6300,6300-int(wrong),split=split)
                code,msg=sprigpi.decide(BytesIO(raw))
                self.assertEqual(code,int(wrong),msg)
                with patch.object(sprigpi,"check",buffered):
                    self.assertEqual((code,msg),sprigpi.decide(BytesIO(raw)))
                self.assertEqual(sprigpi.decide(BytesIO(raw),10000)[0],2)

