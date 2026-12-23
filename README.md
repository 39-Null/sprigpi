# SprigPi 0.6.0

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

## What changed

- Ordinary declarations can have up to 128 universe parameters.
- Long chains of local definitions can reuse a checked assignment
  while keeping the original binder indices.
- A nested recursive field can be a function whose input type depends
  on earlier constructor fields.
- Some large natural-number computations stop early once the projected
  result has been proved stable.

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

On the same 483 labeled files, 0.6.0 decided four cases left open
by 0.5.0. Three were valid and one was invalid. All 473 earlier
decisions were preserved. For both versions a separate CLI process
per file agreed with the in-process checker on every verdict.

| Version | Valid accepted / 255 | Invalid rejected / 228 | Wrong | Declined |
| --- | ---: | ---: | ---: | ---: |
| [0.5.0](https://github.com/39-Null/sprigpi/tree/cc789d99cf5075aaf0c07ca2eb61e9a213ac9e88) | 247 | 226 | 0 | 10 |
| 0.6.0 | 250 | 227 | 0 | 6 |

The remaining cases include two computations that exhausted the work
budget, two that exhausted the normal term budget, one structural depth
limit and one unresolved projection comparison.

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
