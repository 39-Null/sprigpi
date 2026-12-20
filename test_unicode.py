"""Regression tests for Unicode in independently constructed NDJSON records."""
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from sprigpi import decide
from stream import Reject, decode_record
from test_sprigpi import Example


def definition(name, *, version="3.2.0", ascii_only=True):
    data = Example(version)
    data.decl(name, data.type, data.prop)
    return b"".join((json.dumps(row, ensure_ascii=ascii_only) + "\n").encode("utf-8")
                    for row in data.rows)


class UnicodeRecords(unittest.TestCase):
    def test_all_isolated_surrogate_code_units(self):
        for unit in range(0xD800, 0xE000):
            raw = json.dumps({"field": ["left" + chr(unit) + "right"]}).encode("ascii")
            with self.assertRaisesRegex(Reject, "unpaired surrogate"):
                decode_record(raw)

    def test_reject_nonpairs_in_declaration_names(self):
        for invalid in ("\ud800", "\udfff", "a\udbffb", "\udc00\ud800",
                        "\ud800.\udfff", "\ud801\ud802\udc00", "\ud801\udc00\udc01"):
            with self.subTest(invalid=ascii(invalid)):
                status, message = decide(BytesIO(definition(invalid)))
                self.assertEqual(status, 1)
                self.assertIn("unpaired surrogate", message)

    def test_check_object_keys_arrays_and_metadata(self):
        for extra in ({"\ud800": 0}, {"data": [{"key": "\udfff"}]},
                      {"data": ["\ud83d", "\ude00"]}):
            ex = Example()
            ex.identity()
            ex.rows[0]["meta"]["extra"] = extra
            status, message = decide(BytesIO(ex.bytes()))
            self.assertEqual(status, 1)
            self.assertIn("line 1", message)

    def test_accept_utf8_and_escaped_scalars(self):
        for version in ("3.1.0", "3.2.0"):
            for name in ("\ud7ff\ue000", "数λe\u0301", "\U00010000", "\U0010ffff",
                         "x\U0001f680\U0001d7d9", r"literal\ud800"):
                with self.subTest(name=ascii(name), version=version):
                    for mode in (True, False):
                        raw = definition(name, version=version, ascii_only=mode)
                        self.assertEqual(decide(BytesIO(raw))[0], 0)
        self.assertEqual(decode_record(br'{"\uD83D\uDE80":["\uD800\udC00"]}'),
                         {"\U0001f680": ["\U00010000"]})
        # Exercise each legal UTF-16 pair, grouped into small JSON arrays.
        for high in range(0xD800, 0xDC00):
            values = ",".join(f'"\\u{high:04x}\\u{low:04X}"' for low in range(0xDC00, 0xE000))
            start = 0x10000 + ((high - 0xD800) << 10)
            expected = [chr(start + i) for i in range(1024)]
            self.assertEqual(decode_record(("[" + values + "]").encode("ascii")), expected)

    def test_non_utf8_bytes_are_rejected(self):
        raw = definition("marker").replace(b"marker", b"\xed\xa0\x80")
        status, message = decide(BytesIO(raw))
        self.assertEqual(status, 1)
        self.assertIn("UTF-8", message)

    def test_cli_status_and_silent_mode(self):
        here = Path(__file__).resolve().parent
        with TemporaryDirectory(dir=here) as tmp:
            path = Path(tmp) / "trial.ndjson"
            for payload, expected in ((definition("\U0001f680"), 0),
                                      (definition("text\udc00"), 1),
                                      (definition("example", version="unsupported"), 2)):
                path.write_bytes(payload)
                run = subprocess.run([sys.executable, "-B", "sprigpi.py", str(path)],
                                     cwd=here, capture_output=True, timeout=20)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (expected, b"", b""))


if __name__ == "__main__":
    unittest.main()
