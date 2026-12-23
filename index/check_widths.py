"""Compare Rust scope widths with an independent sequential Python pass.

For trusted exports only. Does not invoke type checking. Run from a checkout
with a built indexer. Errors and the first mismatch fail the comparison.
"""
from array import array
import argparse
import hashlib
import json
import subprocess
import sys
from tempfile import TemporaryFile


def reference(stream):
    widths = array("I")
    for row in stream:
        obj = json.loads(row)
        if "ie" not in obj:
            continue
        if obj.pop("ie") != len(widths):
            raise ValueError("out-of-order expression")
        (tag, v), = obj.items()
        if tag == "app":
            width = max(widths[v["fn"]], widths[v["arg"]])
        elif tag == "bvar":
            width = v + 1
        elif tag in ("lam", "forallE"):
            width = max(widths[v["type"]], widths[v["body"]] - 1)
        elif tag == "letE":
            width = max(widths[v["type"]], widths[v["value"]], widths[v["body"]] - 1)
        elif tag == "proj":
            width = widths[v["struct"]]
        elif tag == "mdata":
            width = widths[v["expr"]]
        elif tag in ("sort", "const", "byteArrayVal", "strVal", "natVal"):
            width = 0
        else:
            raise ValueError("unexpected expression")
        widths.append(width)
    if widths.itemsize != 4:
        raise RuntimeError("requires 32-bit unsigned int")
    if sys.byteorder != "little":
        widths.byteswap()
    return widths


def compare(indexer, source):
    with TemporaryFile() as shadow:
        subprocess.run([indexer, source, "--widths"], stdout=shadow, check=True)
        shadow.seek(0)
        with open(source, "rb") as f:
            data = memoryview(reference(f)).cast("B")
        for i in range(0, len(data), 65536):
            chunk = data[i:i+65536]
            other = shadow.read(len(chunk))
            if chunk != other:
                for j in range(0, len(chunk), 4):
                    if other[j:j+4] != chunk[j:j+4]:
                        raise ValueError(f"scope mismatch at expression {(i+j)//4}")
        if shadow.read(1):
            raise ValueError("extra Rust width")
    return dict(expressions=len(data)//4, widths_sha256=hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indexer")
    parser.add_argument("export")
    args = parser.parse_args()
    print(json.dumps(compare(args.indexer, args.export)))
