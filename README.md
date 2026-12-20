# SprigPi

SprigPi is an experimental, independent type checker for the axiom-free
dependent-function fragment of Lean 4. It reads **lean4export 3.1.0 and
3.2.0** NDJSON using only the Python 3.10+ standard library. It is incomplete
and has no formal correctness proof.

The main design question is whether a tiny checker can handle universe
polymorphism exactly while keeping conversion simple enough to inspect.
SprigPi splits universe parameters by whether they are zero, retains a
symbolic unbounded variable for each positive parameter, and checks each
region with an interned graph of normal forms.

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
accept: 8 declarations, 8 regions, 1541 steps, peak 68 normal nodes per region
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
| 1 | Found a definite typing error, invalid UTF-8 or an unpaired JSON surrogate |
| 2 | Unsupported input, undecided conversion, or exceeded a limit |

## Scope

Version 0.1.1 checks every JSON string, including keys and nested metadata,
for Unicode scalar values. The reader accepts supplementary characters
written as UTF-8 or escaped surrogate pairs. It rejects unpaired surrogates
and invalid UTF-8. Existing restrictions on Lean names still apply.

Supported terms include `Sort`, bound variables, instantiated earlier
constants, application, lambda, dependent products and lets. Supported
declarations are safe single definitions, theorems and safe opaque
constants. Every declaration needs a body. A theorem also needs a statement
in `Prop`. Prior definitions unfold, while theorem proofs and opaque values
remain rigid after checking.

The reader expects sequential node numbering and earlier dependencies. It
declines axioms, inductives, recursion, quotients, projections, primitive
literals, expression metadata and mutual declarations. The conversion
procedure can decline terms that require function eta or proof irrelevance.
It cannot handle the full Lean prelude or Mathlib. A successful run checks
this fragment only and carries no formal certification.

The per-file limits are 30,000 rows, 4,000,000 bytes and 400,000 work ticks.
Each tick counts one entry into a core operation such as type synthesis,
level evaluation, substitution, construction or comparison. A declaration
has at most six universe parameters, a context at most 96 binders, and a
region at most 65,536 normal nodes. Python's recursion limit also applies.

## Design

### Universes

For `k` declared parameters, [levels.py](levels.py) partitions all assignments
into `2^k` disjoint regions. For each parameter `uᵢ` a region fixes either
`uᵢ = 0` or `uᵢ = 1 + xᵢ` with independent, arbitrary natural `xᵢ`.
Each level in a region is the maximum of a constant floor and a set of
terms `xᵢ + cᵢ`, where all present offsets are strictly positive.

* Successor adds one to the floor and each present offset.
* Maximum takes componentwise maxima.
* `imax a b` is zero if `b` is identically zero, and is `max a b` otherwise.
  In this representation any nonzero floor or present offset makes `b`
  positive throughout the region.
* A floor at most the largest offset is redundant and is erased. Distinct
  surviving offsets can be distinguished by increasing their own variable
  arbitrarily. The remaining floor, if present, can be observed at all-zero
  slack. This gives a canonical representation within each region.

For example, `imax (u + 1) v` is zero on the whole region `v = 0`. When
`v = 1 + y` and `u = 1 + x`, the same expression becomes
`max (x + 2) (y + 1)`. The checker validates all regions. Only the unit
tests sample particular values.

### Terms

[stream.py](stream.py) resolves names as paths and retains a graph of raw
expressions. [kernel.py](kernel.py) synthesizes a pair of normal forms
for every expression, one for the term and one for its type. It checks both
sides of applications and validates let annotations and assignments before
substitution. The range of a product has universe `imax` applied to the
domain and codomain universes.

* Bound variables use de Bruijn indices. The type of a variable is lifted
  from the context in which the binder was introduced.
* Each normal node records the minimum number of ambient binders it needs.
  Substitution skips a node when all its variables are bound inside it.
* Crossing a binder increments the cutoff. Inserting an argument raises
  its free indices by this cutoff. Higher indices drop by one when their
  surrounding binder is removed.
* Rebuilding an application contracts any newly exposed beta redex.
  Definitions and let bindings reduce during synthesis.
* Structural comparison uses interned node IDs within one region. Stuck
  applications of a type family may require stronger conversion rules.
  SprigPi declines undecided comparisons.

Declaration names become available to subsequent declarations only after
every universe region has passed. Caches for normal forms and type
synthesis are local to one region. No decision depends on file names.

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
