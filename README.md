# SprigPi

SprigPi is an experimental, independent type checker for a fragment of
Lean 4 with dependent functions and inductive declarations.
It reads **lean4export 3.1.0 and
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
| 1 | Rejected a signature, typing judgment or wire encoding |
| 2 | Unsupported input, undecided conversion, or exceeded a limit |

## Scope

**Version 0.3.0** checks dependent products, lambdas, applications, lets,
transparent definitions, theorem proofs, opaque constants and safe axioms.
Each assumption must have a well-formed type. Acceptance is relative to
the declared axioms. It does not establish their consistency. Theorems
require a statement in Prop. Definitions unfold during type checking.
Theorems, axioms and opaque constants are rigid.

For **3.2.0** exports the checker also handles a subset of single inductive
families. Examples include enumerations, records with dependent fields,
directly recursive constructors and a subset of indexed families with up to
eight indices. Recursive calls specialize to the indices of each field.
For an unresolved reflexive index, reduction stays suspended and can resume
after substitution. A later rejection in that file falls back to a decline.

Small natural literals (0 through 512) expand to zero and successor after
checking the inductive signature and both constructor types. The checker
never evaluates arithmetic by matching the name of an operation. The reader
checks Unicode scalars and the wire encoding of byte literals. String and
byte-array evaluation are unsupported.

The checker can decline mutual and nested families, general indexed
inductives, indirect recursion, quotients, noncanonical recursor signatures,
unresolved conversions and files exceeding its resource limits. It cannot
check the full Lean prelude or Mathlib. The 3.1.0 reader handles the core
fragment without inductive blocks.

The per-file limits are 30,000 rows, 4,000,000 bytes and 400,000 work ticks.
Ticks account for core operations such as type synthesis,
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

[stream.py](stream.py) checks a bounded input, resolves names as paths and retains a graph of raw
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
* Conversion compares typed arguments of neutral terms at their domains.
  It checks functions on a fresh variable and erases distinctions between
  proofs of the same proposition. A polymorphic declaration using proof
  irrelevance is checked again with all universe regions represented at once.
  This prevents a local proof shortcut in one region from justifying the
  generic conversion on its own.

Declaration names become available to subsequent declarations only after
every universe region has passed. Caches for normal forms and type
synthesis are local to one region. No decision depends on file names.

### Inductive families

[families.py](families.py) checks the type and constructor telescopes,
uniform parameters, field universes and the shape of recursive occurrences.
[flags.py](flags.py) checks that the requested 3.2.0 features are admissible.
For instance, a structure with eta needs projections and must be nonrecursive.

[recursor.py](recursor.py) reconstructs the expected motive, minor premises,
major premise and reduction rules using absolute binder levels. A supplied
rule never runs as code. [reductions.py](reductions.py) computes supported
recursor applications and projections from validated constructor information.
A block becomes available to later definitions only after validation.

## Reproduction and limitations

On the [public Arena archive](https://arena.lean-lang.org/lean-arena-tests.tar.gz)
published alongside [this round](https://github.com/leanprover/lean-kernel-arena/actions/runs/50683987815),
all three versions were run locally on the same 467 labeled inputs. Each row was
checked against the expectations in the [published results](https://arena.lean-lang.org/results.json).
The archive SHA-256 is
`0b769475b9ac5f476cdaa9c699f1918207d9f1c197e97af5c76b4813560da9bc`.

| Version | Valid accepted / 248 | Invalid rejected / 219 | Incorrect | Declined |
| --- | ---: | ---: | ---: | ---: |
| 0.1.1 | 40 | 23 | 0 | 404 |
| 0.2.0 | 151 | 136 | 0 | 180 |
| 0.3.0 | 160 | 160 | 0 | 147 |

The archive omits ten large valid inputs and eleven cases without expected
outcomes. These local counts are specific to that snapshot. They do not
establish correctness on arbitrary inputs or report an official score.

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
