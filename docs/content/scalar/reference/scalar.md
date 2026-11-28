# Scalar API

Build with `ProfileLevel.FOUNDATION` to obtain the carrier, its axioms and definitions,
and the checked carrier theorems. `ProfileLevel.EXACT_ARITHMETIC` adds the ACU operators, domain
definitions and proofs, and the exact rational literal kind. `ProfileLevel.POWERS_AND_ROOTS` adds
power/root definitions, algebraic lemmas and guarded rational transfer.
`ProfileLevel.ELEMENTARY_FUNCTIONS` additionally installs the 24 elementary function definitions and
14 off-cut predicates, together with 282 formula, exceptional-value and
identity theorems, including all 24 elementary functions' F-2 infinity columns and eight algebraic
F-3 endpoints. The separate `build_analysis` model extension supplies the
[analytic root laws and finite values](../theory/bridges.md#the-analytic-library).
The default `ProfileLevel.ALL` builds the complete axiomatic profile, equivalent
to `ProfileLevel.ELEMENTARY_FUNCTIONS`. Polynomial theory, the lemma library, numeric evaluation, and
the HOL model use separate builders; `ProfileLevel.POLYNOMIALS` through `ProfileLevel.HOL_MODEL` return
`UNSUPPORTED` from `build_scalar`.

<!-- example: docs/examples/scalar/build_foundation.mojo -->

## Profile construction levels { #build-phases }

<!-- api: src/scalar/_dag_api.mojo ProfileLevel -->

## Profile

Construct profiles with `build_scalar`. A profile holds a sealed checked
`Snapshot` and a catalog of its declarations. `constant`, `fact`,
`scalar_type` and `literal_kind` read a declaration by name in a session
opened over that snapshot (`session`), and return values of that session.
Transfer, reification, literal facts, carrier cases, numeric operation
recognition, guards, and library construction read the profile's
operations the same way. Each theorem's proof is its checked proof rows,
kept with the snapshot (XG4). Numeric compilation and coordinate guards share operation identities, arity
recognition, and the rational-or-single-pi bound validator. Repeated occurrences
in shared syntax count separately when validating a coordinate bound.

<!-- api: src/scalar/_dag_api.mojo ScalarProfile -->

## Construction

<!-- api: src/scalar/_dag_api.mojo build_scalar -->

## HOL model

`build_model` extends a HOL library with the H-1 carrier and all 71 H-2
operations matching the complete axiomatic profile. The library is
[judgment_mathlib](../../judgment_mathlib/index.md), opened with
`judgment_store`'s `Library` over the Isabelle profile, which includes the
classical foundation. The model needs the library's natural, real and
complex numbers and their operations, its checked classical choice
principle, and 35 checked proof schemas for the model axioms and
choice-definition correspondences, the library's theorems
`scalar_x82_<obligation>` (imported statement-only, or rechecked with the
whole loaded version, and taken by that alias in a proof-DAG session). It
reads the library's entities only through a `NativeNames` table, filled from
the session's names (the test support's `judgment_mathlib_entities`), so
scalar names each one by its kind and theory-qualified name, such as
`constant` `Groups.zero_class.zero`. The HOL model gates build the model over the
pinned library both ways. Over statement-only roots its 35 proofs rest on
those imported statements; over the whole version they rest on checked
theorems only, and only such a model can take the bridges, the class
instances and the analytic library. Model operations have their own
declarations; the profile is built in a separate theory.

Construction adds a conservative type definition, its four constructors,
definitions, a checked nonemptiness theorem, eight checked axiom
theorems and 27 choice-definition correspondences. The latter 35 results
are named `scalar.model.proved.<obligation>`; their checked proof rows are
kept with the `ModelTheory`'s sealed snapshot. Construction adds no scalar
axioms.
`dir` denotes the intended directed-infinity constructor only on
native complex values of norm one. The primitive `dinf` operation takes a
model value and normalizes a finite nonzero argument instead.

Each builder opens one session over its input snapshot, funded by the
caller's budget, and seals the result into a new snapshot. Its groups of
declarations are made in session transactions: a failure discards the
transaction, the builder raises `judgment_shell.LibError`, and no snapshot
is returned. The library's imported statements retain their provenance and
assumptions. Model, bridge, and analysis construction capture a shared
transport environment at the library boundary. It records explicit helper
equations, permitted definitions, and functional extensionality. The proofs
reuse these values without rescanning declarations or interpreting names;
existing aliases are checked against their expected definitions and
equations. The public store interpretation and library transfer are checked
by those gates.

<!-- api: src/scalar/_dag_api.mojo ModelTheory -->

<!-- api: src/scalar/_dag_api.mojo build_model -->

<!-- api: src/scalar/_dag_natives.mojo NativeNames -->

<!-- api: src/scalar/_dag_api.mojo build_classical -->

## HOL bridges

`build_bridges` extends a model with H-4–H-7 and seals them into a
`Snapshot`, under the names `scalar.model.bridge.<name>`. Its `bridges`
group has 26 guarded or unconditional identities;
`bridge-counterexamples` has 14 closed theorems proving both failure of
the guard and inequality at a specified point. Names in the latter group
append `_counterexample` to the bridge name. The 40 results are checked
proofs, kept as proof rows with the snapshot; there are no law bundles.

| Family | Names |
|---|---|
| H-4 arithmetic | `plus`, `times`, `neg`, `divide`, `natural_power` |
| H-5 elementary | `exp`, `log`, `real_log`, `powr`, `sqrt`, `real_sqrt` |
| H-6 complex inverse trigonometry | `arcsin`, `arccos`, `arctan`, `arctan_cut` |
| H-7 real functions | `real_exp`, `real_sin`, `real_cos`, `real_arctan`, `real_arcsin`, `real_arccos` |
| H-7 tangent and extended reals | `tan`, `ereal_lt`, `ereal_plus`, `ereal_times`, `ereal_inv` |

The guards are those of [H-4–H-7](../theory/bridges.md#bridge-theorems).
`arctan_cut` gives the correction by `pi` on `Re z = 0`, `Im z > 1`.

`roots` maps each of the 40 aliases `scalar_x83_<name>` to the session's
name of the library's theorem. Each must be a checked theorem that rests on
no imported statement and no trusted class layer, so the model's `base`
must be the library's whole version, loaded and rechecked
(`Library.snapshot`); a statement-only root is refused (`SHAPE`). Each
result depends on its root, and the adapter adds no scalar axiom. The
extended-real embedding is a conservative model definition, separate from
the profile's 71-operation signature.

<!-- api: src/scalar/_dag_api.mojo build_bridges -->

## HOL class instances

`build_classes` extends a model with native `plus`, `zero`, `times`, and
`one` definitions and the `comm_monoid_add` and `comm_monoid_mult`
instances, and seals them into a `Snapshot`: six model ACU laws and two
class witnesses. The proofs derive the laws from the model's proved G1–G7
statements and fold the native predicates with checked definition
equations. There are no law bundles. Those eight statements must rest on
no imported statement and no trusted class layer: a model built over
statement-only `scalar_x82_*` roots is refused (`SHAPE`), and one built
over the library's whole version, rechecked, is accepted.

The adapter captures wrapper definitions reachable from the explicit class
predicate through proposition heads and conjunctions. Shared library proposition
rules assemble the witness using those handles and the operation equations.
No declaration-name prefix selects unfolding, and quantified laws remain opaque.

Open a session over the returned snapshot when applying native theorems
that require those classes. The input model remains unchanged. Stronger classes still require
their own witnesses; the monoid witnesses cannot establish additive-group
or semiring membership. The library's natural power keeps its own iterated
multiplication and remains distinct from `scalar.pow`.

<!-- api: src/scalar/_dag_api.mojo build_classes -->

## Analytic theorems

`build_analysis` extends a conservative model with the analytic laws whose
statements judgment_mathlib provides. The `analysis` group contains guarded exponential and
logarithm identities, principal-root and inverse-function laws, real roots,
absolute-value laws, real-domain and monotonicity results, and bounds on π.
The `analysis-values` group contains the finite special and cut-boundary
values generated from the independent reference script.

`roots` maps each of the 105 aliases `scalar_x85_<name>` to the session's
name of the library's theorem, a checked theorem that rests on no imported
statement and no trusted class layer, as for `build_bridges`. The results,
named `scalar.model.analysis.<name>`, are sealed into a `Snapshot`; each is
a checked proof whose cited facts precede its own admission, and depends on
its root. There are no law bundles. These theorems
belong to the HOL model; the axiomatic profile and its separate library
have their own builders.

<!-- api: src/scalar/_dag_api.mojo build_analysis -->

## Sessions


<!-- api: src/scalar/_dag_api.mojo default_context -->

## Errors and evidence

Scalar raises `judgment_shell.LibError` throughout. Every theorem is a
checked proof in the session that builds it; Scalar keeps no recipe of its
own beside the proof rows (XG4).

## Carrier cases and ACU recipes

`class_split` opens G1's four case frames over `frame`. The directed case's
`witness` is a variable that Scalar fixes over `frame` under a reserved
name, one beginning with `·`, which `Session.fix` and `bound_var` refuse
for a user's variables (`SHAPE`). A local is its binding site (the frame
it extends, its type and its name), so every call over one frame fixes the
same direction, and repeating a call for one expression returns the same
frames.

<!-- api: src/scalar/_dag_class_split.mojo ClassCase -->

<!-- api: src/scalar/_dag_api.mojo class_split -->


## Literal domain proofs

The rule requires a profile built through `ProfileLevel.EXACT_ARITHMETIC`.

<!-- example: docs/examples/scalar/build_exact_arithmetic.mojo -->

<!-- api: src/scalar/_dag_api.mojo literal_facts -->


## Rational-function transfer

The rule requires `ProfileLevel.POWERS_AND_ROOTS`. It returns the exact generic guard and a
kernel proof of the guarded equality. See powers and roots for
supported expressions and resource limits. Analytic laws use `build_analysis`.

<!-- api: src/scalar/_dag_api.mojo TransferResult -->

<!-- api: src/scalar/_dag_api.mojo transfer -->


## Scalar guards

`ScalarAtom` represents the ten forms of F-5. `to_guard` constructs their
meaning with the public `judgment_shell.Guard` type in an explicit context.
Only `FINITE` and `NONZERO` count as generic conditions. Coordinate bounds
are rational constants or rational multiples of `pi`; coordinate relations
are `LT`, `LE`, and `EQ`. Off-cut atoms accept the 14 functions listed in
Proposition F-1, including `log` and `sqrt`.

For example, construct `ScalarAtom(ScalarAtom.FINITE, [x])` or
`ScalarAtom(ScalarAtom.OFFCUT, [x], ScalarRelation.EQ, String("log"))`, then
call `to_guard(session, profile, atom, budget)`. The result is a condition,
not evidence that the condition holds. Operands must be Scalar expressions
of a session opened over the profile. Malformed tags, arities, bounds,
or function operands are refused; stale and foreign handles remain errors.

<!-- api: src/scalar/_dag_api.mojo ScalarRelation -->

<!-- api: src/scalar/_dag_api.mojo ScalarAtom -->

<!-- api: src/scalar/_dag_api.mojo is_generic -->

<!-- api: src/scalar/_dag_api.mojo to_guard -->

## Polynomial theory and checked identities

`build_scalar_poly` extends a profile built with `ProfileLevel.EXACT_ARITHMETIC`, `ProfileLevel.POWERS_AND_ROOTS`, or
`ProfileLevel.ELEMENTARY_FUNCTIONS` with the separate P-4
theory. Use a context in this extension for `reify` and `identity`.
Both preserve opaque terms as atoms and return proofs guarded by exactly
the finiteness of the shared atoms. Zero, negative and nonliteral powers
remain opaque. `identity` returning `None` does not establish inequality
between related opaque terms.

The polynomial theory has its own builder and handle;
`build_scalar(..., ProfileLevel.POLYNOMIALS)` remains unsupported because the profile handle
does not include the extension.

<!-- api: src/scalar/_dag_api.mojo PolyTheory -->

<!-- api: src/scalar/_dag_api.mojo build_scalar_poly -->

<!-- api: src/scalar/_dag_api.mojo Reified -->

<!-- api: src/scalar/_dag_api.mojo reify -->

<!-- api: src/scalar/_dag_api.mojo identity -->


## Indexed lemma library and law bundles

`build_library` registers the existing checked theorems and adds the
algebraic extension, with validated finite ring and real ordered-field
bundles, and seals the result. Supplying `PolyTheory` adds its evaluation
bundle. The [generated library reference](library.md) lists actual store
guards and conclusions. Every snapshot keeps its theorems' checked proof
rows, so a bundle exported from it carries their proofs;
profile export specification specifies the
complete-bundle round trip.

<!-- api: src/scalar/_dag_api.mojo ScalarLibrary -->

<!-- api: src/scalar/_dag_api.mojo build_library -->

## Additional session and checked exports

<!-- api: src/scalar/_dag_api.mojo LibraryIndex -->

<!-- api: src/scalar/_dag_api.mojo session -->

