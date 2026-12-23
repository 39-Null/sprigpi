# SprigPi · Arena release 0.2.1

SprigPi is an experimental, independent type checker for a fragment of
Lean 4 with dependent functions and inductive declarations.
It reads **lean4export 3.1.0 and
3.2.0** NDJSON using only the Python 3.10+ standard library. It is incomplete
and has no formal correctness proof.

The main design question is whether a tiny checker can handle universe
polymorphism exactly while keeping conversion simple enough to inspect.
For small declarations SprigPi splits each universe parameter into zero
and positive cases. For larger declarations it works with maxima whose
terms carry explicit conditions on the parameters.

## Arena releases

The Arena version counts submissions. This release follows
[Arena 0.2.0](https://github.com/leanprover/lean-kernel-arena/pull/527)
and includes the intervening development work through
[0.7.0](https://github.com/39-Null/sprigpi/tree/6bbef6daf0757713756eadaca4cdb4bcea2057f1).
The optional Rust indexer has its own package version.

## What changed

- Replaying an earlier transparent definition in a value position can
  defer rebuilding its type. Typed uses still check the full annotation.
- Symbolic guards support wider universe declarations. Selected indexed,
  mutual and nested families now have checked recursor rules.
- Long open natural number folds can run iteratively.
- A private replay can distinguish a stuck chain of eliminators from
  a constructor when checking an application.
- The pass cache prefers retaining more instantiated constants.
- [trace_work.py](trace_work.py) reports work by declaration.
- The optional [Rust indexer](index/README.md) scans full Init and Std
  exports. It has no authority over proof decisions.

[Implementation notes](DESIGN.md) describe the supported fragment,
conversion guards and resource limits.

An accepted export is relative to its declared axioms. SprigPi cannot
check full Mathlib. Treat a decline as no decision, even if the checker
has verified an initial portion of the file.

## Try it

From the repository root, using `python` in place of `python3` on Windows
if needed, run

```sh
python3 -B sprigpi.py --explain arithmetic.ndjson
python3 -B -m unittest -v
```

The bundled example proves two identities using Church encodings. For any
predicate `P` on Church numerals, the proofs transport `P 5` to `P (2 + 3)`
and `P 6` to `P (2 * 3)` using just the identity function. The transport
works because the two numeral expressions reduce to the same term.
SprigPi has no built-in arithmetic rule for these operations.

```text
accept: 8 declarations, 8 regions, 704 steps, peak 77 normal nodes per region
```

To regenerate that file from [test_church.py](test_church.py), run

```sh
python3 -B -c "from test_church import arithmetic; from pathlib import Path; Path('arithmetic.ndjson').write_bytes(arithmetic([(2,3)]))"
```

For the [Lean Kernel Arena](https://arena.lean-lang.org/), use
`python3 -B sprigpi.py "$IN"`. The checker is silent by default.
`--explain` writes a diagnostic to standard error.

| Exit | Meaning |
| --- | --- |
| 0 | Checked all declarations in the stream |
| 1 | Rejected a signature, typing judgment or wire encoding |
| 2 | Unsupported input, undecided conversion, or exceeded a limit |

## Local evaluation

Both Arena revisions were run against the same 483 labeled files.
A separate CLI process per file agreed with the in-process checker
on all verdicts. All 290 prior decisions were preserved.

| Arena release | Valid accepted / 255 | Invalid rejected / 228 | Wrong | Declined |
| --- | ---: | ---: | ---: | ---: |
| [0.2.0](https://github.com/39-Null/sprigpi/tree/615aa033f76b9816c990f8c705f3c7f24ac5417a) | 151 | 139 | 0 | 193 |
| 0.2.1 | 250 | 228 | 0 | 5 |

Two computations exhausted the work budget, two exhausted the normal
term budget and one projection comparison remained unresolved.

These figures describe a local run on the labeled files only.
The [official leaderboard](https://arena.lean-lang.org/) evaluates its
own pinned revision and includes additional inputs. The public test set
has guided development, so the numbers do not estimate performance on
unseen exports or prove soundness.

Download the [public test archive](https://arena.lean-lang.org/lean-arena-tests.tar.gz)
and run the following command from the repository root.

```sh
python3 -B arena_report.py --json lean-arena-tests.tar.gz
```

The report reads the archive in memory, one case at a time. Only the
export bytes reach the checker. The harness scores `good/` and `bad/`
cases separately and exits with status 1 on any incorrect decision.
It expects ordinary NDJSON files of at most 32 MiB each, at most 10,000
cases and at most 512 MiB of case data. Use trusted archives.

The download changes over time. Compare `manifest_sha256` before
comparing runs. It hashes the sequence of case paths in sorted order,
each encoded as UTF-8 followed by a zero byte and the 32-byte SHA-256
of that file. This ignores gzip timestamps and archive order.

```text
0033c72c3559d4f5b476b6ff6bb29001a11595e35ed08c8a9e9686550973bbf5
```

## Tests and provenance

The local tests construct synthetic exports. [test_unicode.py](test_unicode.py)
exercises all 2,048 isolated surrogate code units, valid pairs, UTF-8,
literal backslashes and the three CLI exit statuses.
[test_sprigpi.py](test_sprigpi.py)
checks polymorphic identity, let binding, opaque constants, ordinary type
mismatches, substitution and symbolic levels against direct integer
arithmetic. [test_church.py](test_church.py) constructs 72 proofs for the
36 ordered pairs from 0 through 5 under addition and multiplication.
The expected numeral comes from Python integers. The term representing the
calculation uses only lambda abstraction and application.

The public [export specification](https://github.com/leanprover/lean4export/blob/master/format_ndjson.md),
[exporter](https://github.com/leanprover/lean4export/blob/master/Export.lean)
and [Arena checker interface](https://github.com/leanprover/lean-kernel-arena#contributing-checkers)
describe the external format and conventions. No external kernel runs as
part of checking. The included NDJSON sample is generated by this project.

SprigPi is a DeltaWeave project released under the [MIT License](LICENSE).
