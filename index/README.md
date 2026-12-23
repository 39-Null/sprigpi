# Structural index for lean4export

Build from this directory with `cargo build --locked --release`. Run
`cargo test --locked --release` for the index tests. The Python proof
checker works independently and does not load this binary.

```sh
target/release/sprigpi-index ../arithmetic.ndjson
target/release/sprigpi-index ../arithmetic.ndjson expr 0
target/release/sprigpi-index ../arithmetic.ndjson decl 0
python3 check_widths.py target/release/sprigpi-index ../arithmetic.ndjson
```

Pass an immutable, trusted NDJSON file. The default JSON summary describes
a successful structural scan only. Extra arguments select a source row by
byte offset after indexing. Expression IDs and declaration row ordinals
start at zero. Name and level IDs start at one because zero is implicit.
A declaration block counts as one row regardless of the number of installed
constants. The index is in memory and is rebuilt on each invocation.

The index stores a 64-bit offset per non-header row plus one 32-bit scope
width per expression. Width counts ambient binders needed before reduction.
`--widths` writes these widths as little-endian u32 values on stdout.
`check_widths.py` compares this stream against a separate Python
calculation and reports its SHA-256 digest. Allow four bytes of temporary
disk per expression for that comparison.

The scanner checks sequential numbering, references, scope arithmetic,
selected field shapes, literal encodings and duplicate JSON keys. It
does not validate all declaration metadata, check proofs, or certify
the consistency of an environment. An invalid proof may be fully indexed.
The scanner stops at the first structural error. It is bounded to 200
million rows, 16 GiB total and 16 MiB per row. These are input limits,
not a bound on resident memory. Use the checker CLI for proof decisions.

## Local measurements

One Windows x64 release run per file, including file reads. The working
set includes runtime overhead and vector capacity. Both width arrays
matched Python byte for byte. The JSON report's index_bytes counts only
the logical contents of the five vectors.

| File | Rows | Expressions | Declaration rows | Scan seconds | Peak working set |
| --- | ---: | ---: | ---: | ---: | ---: |
| Init | 7,368,427 | 6,958,570 | 68,493 | 5.67 | 88.1 MiB |
| Std | 12,522,321 | 11,739,247 | 120,898 | 10.16 | 169.5 MiB |

Exports use format 3.2.0. The exact input SHA-256 digests are

```text
Init  08ba5bcf28eed731b5861392c6e13b1a35f1ffef94d1f1872230b3f895636883
Std   8eb5251da0805458e36a54e08f2f44404dbe969809aa1dee4bdb1029c7bd1b59
```

With the default work budget the separate Python semantic pass installed
2,184 declarations for Init and 2,222 for Std before stopping. Neither
file was verified to completion. Full Mathlib has not been tested.
