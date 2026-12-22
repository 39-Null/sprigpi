"""Measure local coverage on a labeled Arena .tar.gz without extracting files."""
import argparse
import hashlib
import io
import json
import sys
import tarfile

from sprigpi import decide


MAX_CASE = 32 * 1024**2
MAX_TOTAL = 512 * 1024**2
MAX_CASES = 10000


def labeled_cases(archive):
    seen = set()
    total = 0
    with tarfile.open(fileobj=archive, mode="r|gz") as stream:
        for member in stream:
            name = member.name
            parts = name.split("/")
            if (not member.isfile() or len(parts) < 2
                    or parts[0] not in ("good", "bad")
                    or not name.endswith(".ndjson") or "\\" in name
                    or set(parts) & {"", ".", ".."}):
                raise ValueError(f"unexpected archive member {name!r}")
            if name in seen:
                raise ValueError(f"duplicate case {name!r}")
            total += member.size
            if (len(seen) >= MAX_CASES or total > MAX_TOTAL
                    or not 0 <= member.size <= MAX_CASE):
                raise ValueError("archive exceeds evaluation limits")
            seen.add(name)
            with stream.extractfile(member) as source:
                payload = source.read()
            if len(payload) != member.size:
                raise ValueError("truncated case")
            yield name, payload
    if not seen:
        raise ValueError("empty test archive")


def evaluate(archive):
    cases = []
    manifest = hashlib.sha256()
    for name, data in labeled_cases(archive):
        # The checker sees only the export. Paths supply labels for scoring.
        code, _ = decide(io.BytesIO(data))
        if code not in (0, 1, 2):
            raise RuntimeError("unknown checker result")
        expected = 0 if name.startswith("good/") else 1
        digest = hashlib.sha256(data).hexdigest()
        cases.append((name, digest, expected, code))
    report = dict(cases=len(cases), valid_accepted=0, invalid_rejected=0,
                  wrong_accept=0, wrong_reject=0, declined=0)
    for name, digest, expected, code in sorted(cases):
        manifest.update(name.encode("utf-8") + b"\0" + bytes.fromhex(digest))
        if code == 2:
            key = "declined"
        elif code == expected:
            key = "valid_accepted" if code == 0 else "invalid_rejected"
        else:
            key = "wrong_accept" if code == 0 else "wrong_reject"
        report[key] += 1
    report["manifest_sha256"] = manifest.hexdigest()
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        with open(args.archive, "rb") as source:
            report = evaluate(source)
    except (OSError, EOFError, UnicodeError, ValueError, tarfile.TarError) as exc:
        parser.error(str(exc))
    if args.json:
        print(json.dumps(report, sort_keys=True))
    else:
        for key, value in report.items():
            print(f"{key:>17}  {value}")
    return int(bool(report["wrong_accept"] or report["wrong_reject"]))


if __name__ == "__main__":
    sys.exit(main())
