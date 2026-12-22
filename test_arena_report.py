import io
import tarfile
import unittest
from unittest.mock import patch

import arena_report


def archive(*rows):
    data = io.BytesIO()
    with tarfile.open(fileobj=data, mode="w:gz") as stream:
        for name, payload in rows:
            item = tarfile.TarInfo(name)
            if payload is None:
                item.type = tarfile.SYMTYPE
                item.linkname = "good/other.ndjson"
                stream.addfile(item)
            else:
                item.size = len(payload)
                stream.addfile(item, io.BytesIO(payload))
    data.seek(0)
    return data


class ReportTests(unittest.TestCase):
    def test_score_and_order(self):
        rows = [("good/x.ndjson", b"a"), ("bad/x.ndjson", b"r"),
                ("good/y.ndjson", b"d"), ("bad/y.ndjson", b"a"),
                ("good/z.ndjson", b"r")]

        def check(stream):
            return b"ard".index(stream.read()), ""

        with patch.object(arena_report, "decide", check):
            first = arena_report.evaluate(archive(*rows))
            self.assertEqual(first, arena_report.evaluate(archive(*reversed(rows))))
            changed = arena_report.evaluate(archive(("good/x.ndjson", b"d")))
            self.assertNotEqual(first["manifest_sha256"], changed["manifest_sha256"])
        self.assertEqual(first["cases"], 5)
        for key in ("valid_accepted", "invalid_rejected", "wrong_accept",
                    "wrong_reject", "declined"):
            self.assertEqual(first[key], 1)

    def test_unsupported_archive_layouts(self):
        case = ("good/x.ndjson", b"")
        for rows in ([], [case, case], [("bad/link.ndjson", None)],
                     [("good/../x.ndjson", b"")], [("bad/y.txt", b"")],
                     [("other/x.ndjson", b"")], [("good/x\\y.ndjson", b"")]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                list(arena_report.labeled_cases(archive(*rows)))

    def test_limits(self):
        inputs = archive(("good/x.ndjson", b"data"))
        for limit in ("MAX_CASE", "MAX_TOTAL", "MAX_CASES"):
            inputs.seek(0)
            with patch.object(arena_report, limit, 0), self.assertRaises(ValueError):
                list(arena_report.labeled_cases(inputs))

    def test_unknown_result_is_an_error(self):
        with patch.object(arena_report, "decide", return_value=(3, "")):
            with self.assertRaises(RuntimeError):
                arena_report.evaluate(archive(("good/x.ndjson", b"")))


if __name__ == "__main__":
    unittest.main()
