# SprigPi internals

[Usage and local evaluation](README.md)

## Scope

SprigPi checks dependent products, lambdas, applications, lets,
transparent definitions, theorem proofs, opaque constants and safe axioms.
Each assumption must have a well-formed type. Acceptance is relative to
the declared axioms. It does not establish their consistency. Theorems
require a statement in Prop. Definitions unfold during type checking.
Theorems, axioms and opaque constants are rigid.

For **3.2.0** exports the checker also handles a subset of single inductive
families. Examples include enumerations, records with dependent fields,
direct and function-valued recursive fields, and indexed families with up to
eight indices. Recursive calls specialize to the indices of each field.
For an unresolved reflexive index, reduction stays suspended and can resume
after substitution. A failed judgment in the same declaration then gives
a decline. Raw syntax remains authoritative for each ordinary declaration.
Rechecking its annotation or unfolding its body establishes a fresh guard
if needed. Guards from family blocks remain conservative across declarations.

Natural literals with up to 256 decimal digits use runs of checked successor
applications. Both constructor types are checked. The run's tail can be
open and is weakened or substituted like an ordinary argument. The checker
never evaluates arithmetic by matching the name of an operation. The reader
checks Unicode scalars and the wire encoding of byte literals. General string
evaluation is unsupported. Limited byte-array literals use checked
constructor applications as described below.

The checker can decline mutual and nested families, general indexed
inductives, computed field telescopes, noncanonical quotients and recursor signatures,
unresolved conversions and files exceeding its resource limits. It checks the public
Init.Prelude example. The full Mathlib input exceeds its size limits. The 3.1.0 reader handles the core
fragment without inductive blocks.

The per-file limits are 2,097,152 rows, 128 MiB total, 16 MiB per row and an initial 400,000 work ticks.
When that allowance is exhausted after at least 256 completed declarations,
the default checker can spend up to 2,048 ticks per completed declaration,
capped at 4,000,000 total. A completed iterative open run can raise the
adaptive allowance to 256 times the largest such run, with the same
absolute ceiling. Replays earn no cumulative credit. Explicit limits passed to decide are fixed.
The node and depth guards remain independent of that allowance.
Ticks account for core operations such as type synthesis,
level evaluation, substitution, construction or comparison. An ordinary
declaration has up to 128 universe parameters. Family checking retains its
eight-parameter bound. An ordinary typing context has at most 96 consecutive
runs of identical slots, and a region at most 65,536 normal nodes. The runs
preserve every logical index and the original domain and optional assignment.
For a single nonrecursive, unindexed record with many fields, two private
passes can extend the context to the actual arity plus the motive and minor,
at most 256. The constructor and recursor still undergo all signature,
universe and reduction checks. Projections first isolate the selected
domain, then simultaneously substitute the parameters and all prior fields
that might occur there. Unknown dependency masks retain every slot.
Conversion still stops at 96 binders. Structural traversals are bounded by
16,384 frames. Python's recursion limit also applies.

Closed raw expressions can share an inference result across term contexts.
The key always retains the universe assignment. Open expressions preserve
their entire dependent context. Constants are cached only after checking
their instantiation under the corresponding symbolic assignment.

## Wide universe declarations

For 9 to 128 parameters, [guarded.py](guarded.py) represents a level as
a maximum of guarded terms. Each guard is a set of parameters that must
all be positive. A variable term includes its own parameter in the set.
On its support it contributes the parameter minus one plus a positive
height. Constants contribute just their height.

Successor raises every height and includes an unconditional one for the
case where no guard holds. For `imax a b`, a term of `a` contributes only
when some term of `b` is positive. Pairwise unions of their guards express
exactly those alternatives. A term may be dropped when a weaker guard
already provides at least the same height and covers its unbounded part.
Work is charged to the original budget. Intermediate tables are capped at
1,024 entries. An inconclusive uniform check declines without enumerating
an exponential partition.

## Closed let chains

A closed chain of at least 128 lets is checked in source order. Each
binding must produce a closed domain and value. An identical assignment
using at most the last binder may reuse a checked result when its output
slot equals its input slot. The next evaluation then has the same input.
Every copy still contributes one binder. Changing either the annotation
or the expression forces a fresh check. [Boundary tests](test_closed_lets.py)
exercise indices on both sides of the 16-bit boundary.

## Dependent nested recursion

[dependent_nested.py](dependent_nested.py) checks a ground family with
a single constructor ending in a function field `P xs → C T`. The domain
may mention the preceding fields but may not contain the recursive type.
The previously checked container must take exactly one type parameter,
and each of its fields must be that parameter or the same container at
that parameter. Both recursors, all their minors and every rule are
reconstructed before installation. During reduction the checker derives
the function domain by instantiating the preceding constructor fields.
Open terms are lifted before forming the pointwise induction hypothesis.

## Scalar fields of long folds

A stalled check involving a suspended projection can retry in a private
pass under the same budget. Existing decisions, including negative
certificates, take priority. For the first field of a closed natural
number fold, the checker requires a numeral seed and a step that reads
the previous state only through that field. A repeated consecutive
numeral proves the rest by induction. A different field, an index
dependency or an oscillation cannot establish this certificate. Failure
preserves the original result and guards.

## Reusing a checked identity

Consider a transparent definition of type `Sort u → Sort u` whose body
returns its argument through several lambda applications. After checking
the declaration, a bounded walk tries to recover just that argument.
It stores each argument with its own environment. Under the outer
lambda one distinguished slot represents the original argument. The
walk must reach it with no arguments left on the stack. Every step
counts against the file budget. If the walk is inconclusive, later uses
still have to unfold the definition in the usual way.

## Finite computations and failed conversions

[finite.py](finite.py) checks whether a callback gives a uniform result
on a finite over-approximation of its inputs. [finite_table.py](finite_table.py)
checks reductions for list-backed operations. Both derive the relevant
equations from the input declarations. Function names alone give no
information about their behavior.

When a conversion stalls, two different blocked expressions may still
reduce to the same value. [circuit.py](circuit.py) separates the typing
checks from the search for distinct data heads. [branches.py](branches.py)
looks for a difference in the first field after a sequence of list
updates. These checks can refute specific reflexivity claims. Failure to
find a witness leaves the claim undecided.

## Evaluation on demand

When checking an ordinary declaration body, the checker can synthesize
the type of a lambda or application without normalizing the entire value.
A closed Pi codomain does not depend on its argument, but the argument
still has to pass its domain check. Dependent applications still use
the normalized argument. Only complete type derivations are shared.

A closed recursive numeral computation that would exhaust the structural
stack, or a closed beta application already active on its own evaluation
path, can remain suspended. This stores both original node identities.
A projection or beta reduction can discard the suspended expression.
A failed judgment while such a computation is pending yields a decline.
Open applications and family validation do not use this suspension.

## Mutual and nested induction

[mutual.py](mutual.py) handles monomorphic mutual families with direct
recursive fields, no indices and no parameters. Each signature is checked
before any new family is available. A separate path handles a ground type
T with one previously checked container C T, whose fields specialize to T
or C T. This leaves the original container unchanged.

Both paths reconstruct the ordered motives, minors and destination of each
recursive call. The recursor signatures and rules must match this plan
before any of the declarations become available. Reduction follows the
derived plan. [test_share.py](test_share.py) exercises transitions between
both targets, reversed recursor order, mismatches and bad rule metadata.

## Function-valued fields and sharing

For a strictly positive field returning the inductive family after several
arguments, the recursor must supply a pointwise induction hypothesis.
SprigPi reconstructs the telescope with fresh binder levels, including
the indices at which the child actually occurs. During reduction it
lifts the child and the common recursor prefix beneath those binders,
then computes the recursive call at the child indices. The positive
occurrence and all parameter conversions must pass before this graph
check. An unrecognized rule never enters the trusted signature. When
the signature and every binder match, a wrong result type can sometimes
be established independently, before installing the recursor.

A bounded support mask shares the lowering of more distant free indices
when removing an unused binder. Terms beyond the 128-bit range are
treated conservatively. Cached spine lengths avoid scanning partial
recursor applications. A closed eta record with no parameters and
only unit fields can be recognized once per type. This avoids expanding
a tree of identical projection problems.
See [test_fuel.py](test_fuel.py) for synthetic positive and negative cases.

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
  irrelevance must have a derivation with all universe regions represented
  at once. A shortcut valid only in one region cannot justify a generic
  conversion.

Declaration names become available to subsequent declarations only after
every universe region has passed. A per-file cache keeps up to three completed
passes across ordinary declarations as the signature grows. Symbolic
universe assignments and all required term contexts remain in the keys.
An active beta application cannot be published. A guarded operation
can keep only a previously verified prefix. When such a declaration
succeeds, the pass removes its own additions to the insertion-ordered
maps and term vectors. The global budget and pending guards remain in
effect. No new cache entry from that operation survives. The lift map
keeps its first witness to avoid overwriting a pre-existing entry.

Fresh disjoint family blocks are validated separately. They can neither
modify nor refer back from an older term to a new declaration. A pending
family guard or a quotient boundary clears the ordinary cache.

For one to eight universe parameters the checker first tries a single
derivation over the ordered tuple of all level regions. Every level
operation acts componentwise. Proof erasure requires a proposition
across the entire tuple. Failure to find this shared derivation is
insufficient to reject a declaration. A mismatch falls back to the
individual regions with the original work counter and guards. Any
use of proof irrelevance in those individual regions still requires
a uniform derivation. For four to eight parameters, each symbolic level stores independent 32-bit lanes for the regions. A guard bit prevents carries across lanes. No conversion mixes representations or widths.

If a reused graph reaches its node ceiling, the checker can try that
region of the current declaration once in an empty graph. It retains
all work ticks and the true peak. Pending guards revert to their values
just before the abandoned attempt. This node-limit retry never applies
to a rejection or another limit. Even a fresh graph can still run out of space,
and replay can itself exhaust the file-wide work limit.

No decision depends on file names.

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

### Computation

[quotients.py](quotients.py) validates primitive quotient declarations and
their equality prerequisite. The signatures are reconstructed by binder
position, following Lean's [quotient interface](https://github.com/leanprover/lean4/blob/master/src/kernel/quot.cpp).
Only the validated primitives enable reduction. Quotient induction and
lifting apply the supplied function to a representative. In particular
the compatibility proof must first type-check at its declared type.

[folds.py](folds.py) recognizes closed recursor applications for which a
projection computes an iterated successor or predecessor. At zero the
projection must be the identity function. The step must apply exactly one
successor or predecessor to the preceding function at the same argument.
Induction then gives x+n or max(0,x-n). Only projection zero is accelerated.
The full recursor and input remain part of the delayed term's identity.
Requesting other fields can cause a decline. The ordinary path is kept
for small inputs and unsupported shapes. A closed function-valued fold
with distinct input-dependent calls to its induction hypothesis and
a nested recursive dependency may stay suspended if a tree at that depth has as
many leaves as the per-region node ceiling. This heuristic only selects
when to defer work. It retains the original application, supports
reflexive comparison and never certifies an observed numeric value.
A mismatch with a pending computation must remain undecided. See
[test_queue.py](test_queue.py) for the guard and level checks and
[test_folds.py](test_folds.py)
for an independent comparison with the shortcut disabled.

Structural traversals suspend frames on an explicit bounded stack. Completed
recursor results can be reused within the same cached normal graph. A nonterminating
or oversized calculation can still exhaust the work or depth limit.

## Two-argument recursion and dependency checks

Some histories define a function with equations F (n+1) 0 = z and
F (n+1) (m+1) = F n m. The checker requires these exact typed branches,
including the projection of the previous record at the predecessor.
The seed F 0 and z must be closed. A known successor prefix can cancel
against the other input. Unknown tails remain in the expression and
are shifted or substituted under binders. In a separate comparison,
exposing one checked constructor step of a suspended fold can prove
an exact match. The step alone cannot establish inequality.

Weakening across unused variables shares a cache entry with equivalent
cutoffs. Consecutive whole-term lifts can reuse their combined shift.
Domains remaining in a dependent context retain all live variables.
See [test_next.py](test_next.py) for generated positive and negative checks.

Unsafe and partial definitions stay outside the trusted signature.
Files containing such declarations are never accepted. The checker
can diagnose an illegal dependency in a later safe declaration. A string
literal requires a data-bearing String family. General string computation
is still unsupported. For nested families the checker handles an empty
container with its own verified motive and no constructor rules.

## Bounded application spines and byte literals

Consecutive applications use windows of up to twelve parameters.
Each argument must still satisfy its dependent domain. Substituting
the full window into one domain at a time avoids constructing every
intermediate telescope. A separate evaluator normalizes previously
checked declarations without publishing its output as a typing judgment.
When substitution exposes a nullary constructor as the major premise,
only the selected minor needs to be rebuilt. All original branches must
have passed checking. See [test_lift.py](test_lift.py).

[byte_literals.py](byte_literals.py) checks the container signatures and
conversion wrapper for a fragment of the 3.2.0 byte literal encoding.
It constructs the list and arrays using the existing declarations.
The checker reconstructs the Nat.le constructors, the exact dependent
proof slot of Fin.mk and the width-dependent domain of BitVec.ofFin.
It evaluates the checked conversion on all 256 byte inputs before
authorizing even an empty literal. Each result must expose the expected
bit width, finite bound and numeric payload. The original proof is
preserved in every constructed value.
Literal expansion stops at 256 bytes. Some comparisons with suspended
computations remain undecided.

The width and the input are passed to the checked cast together.
A private normalization pass shares the original file budget and
uses the same universe scope. Before transferring a result, it traverses
the full graph of all 256 entries, including proof fields. Only rigid
constants, applications and successor runs can cross this boundary.
The receiving pass resolves the constants again and rebuilds each
application. No private cache entries are reused. Only after the graph
passes inspection can a private suspension in a discarded branch be
forgotten. Pre-existing guards and K obligations remain in effect.

Simultaneous substitution ignores replacements for provably absent
variables while retaining every slot and its binder depth. An unknown
support mask retains every replacement. See [test_compact.py](test_compact.py).
The checker preserves the isolation boundary and work limit.

## Large inputs and closed constructor chains

The checker validates wire records and processes the syntax incrementally.
After a semantic error the reader still validates the remaining wire records
up to the file limits. It stores common expression shapes as packed unsigned
words and widens the context-width column when necessary. Each binary file
read is bounded by the remaining budget plus one sentinel byte.
The additional room is for binary application, lambda and forall nodes.
The sum of all other rows is still limited to 524,288 rows and 32 MiB.
The compact graph uses two 15-bit edges when both children are in the
first 16,384 slots or the most recent 16,384 slots. Wider pairs cost a
four-byte index plus an eight-byte exact side entry. A graph of mostly
far references can take more memory than a uniformly 64-bit table.
The expanded file allowance is still too small for the full mathlib input.

An arena owns its normalizer. The normalizer calls back into the live
arena without keeping a reference cycle to its owner. Only eligible
cached arenas persist across declarations. For substitutions with shift
-1 and two term ids below 65536 the memo key is a single integer with
two 16-bit fields and the full cutoff above them. Other edits keep the
original tuple representation. Both key kinds are part of the same
checkpoint and rollback protocol. See [test_large.py](test_large.py).

For a sequence of applications of one checked unary constructor with a
closed endomorphism type, the checker can retain a count and a closed tail.
Each edge costs work, and the tail must have the required type. Matching
runs cancel only for the same constructor. The remaining terms are checked
at its domain. See [test_wire.py](test_wire.py).

The recursor comparison may restore a checked transparent identity at a
shared parameter domain. The identity must come from the already checked
family, and the supplied domain must match its exact argument. The rule
does not erase wrappers introduced by an untrusted recursor.
See [test_recshape.py](test_recshape.py).

### Comparing explicit string and byte payloads

For a ground theorem involving a short literal or a closed application
of the list builder, the private retry can now replay that builder with
its actual checked arguments. An inequality certificate applies only to
a checked equality over String or ByteArray, compared to reflexivity at
one of its endpoints. Both payloads must have complete constructor
spines, exact widths, finite bounds and canonical byte values. The
checker rebuilds each byte sequence through the checked finite table
and compares the reconstructed data with the actual value. Only two
successful reconstructions with different bytes justify rejection.
Incomplete computations, mismatched schemas or exceeded budgets give
no such evidence. The retry retains inherited conversion guards.
See [test_payloads.py](test_payloads.py).

### Projection and index checks

For a suspended natural fold with a record result, the checker can now
compute the first field at a closed numeral when the seed is the identity
and the update provably stabilizes. It checks precomposition at a fixed
argument or pointwise postcomposition with a fixed value. The latter
requires a binder-aware scan of all subterms and at most 16 evaluations
inside the normal work budget. Failure to establish stabilization falls
back to ordinary checking. The suspension guard stays active.

A reflexive recursor can also remain neutral when two function indices
return distinct protected variables, one bound by the function and the
other strictly outside. This test requires a closed data domain with
multiple constructors and rules out proof irrelevance and record eta.
The ordinary conversion checker still decides the enclosing comparison.


## Iterative open folds and disjoint indices

For an already validated unary natural recursor on an open call with
4,096 to 65,536 compact successors, the reducer first handles the residual
tail. It then applies the step in ascending predecessor order. If the
predecessor binder is unused, its previously instantiated minor is valid
at each iteration. The ordinary branch for an unused induction hypothesis
still runs first. The frame cap, normal node cap and explicit budget remain
in force. Every iteration costs work even on a cache hit.

A second, strict pass on a failed theorem may find an application whose
function type is blocked by a singleton eliminator. A new disjointness
witness compares two functions on a checked two-constructor data type.
One returns a constructor, the other returns a stuck eliminator, possibly
beneath a chain of ordinary case splits on that data type. The inner
equality has incompatible function indices (identity and a captured
variable), with a rigid local proof head. Each outer data recursor has
neither K nor eta reduction. Its major therefore stays neutral in this
context. This witness can only support a rejection in a private pass.
An inconclusive check preserves the existing guard.

## Tracing

Run `python -B trace_work.py FILE.ndjson > trace.jsonl`. Each JSON line
gives the ending wire row of a declaration or block, name components,
start tick, ticks spent and change in installed count. A final diagnostic
on stderr describes the stopping point. Use `--limit N` for an explicit
budget. Tracing ends at the first semantic stop and omits the checker's
remaining wire scan. A returned row may be quarantined. Never use the
trace as an Arena verdict.

## Value-only replay

While replaying the checked syntax of an earlier transparent definition,
a use of another checked definition may need only its value. Once 256
declarations have been installed, the adaptive path substitutes the exact
universe arguments into that body without first normalizing its annotation.
The result belongs to the replay cache only. A later typed use goes through
the usual constant lookup and reconstructs the annotation. Arity mismatches,
opaque constants, private opacity and string trials, explicit work limits
and strict checking keep their original paths.

On the Init and Std exports described in [index/README.md](index/README.md),
the 4,000,000 tick ceiling allowed 2,184 and 2,222 declarations respectively,
up from 2,176 and 2,211 in development snapshot 0.7.0. Both runs still
stopped at the work limit. These counts measure prefix progress only.
