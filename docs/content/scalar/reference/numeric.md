# Numeric evaluation and filtering

The `scalar.numeric` and `scalar.filter` modules, also exported from `scalar`,
provide testing evidence for expressions built from a scalar profile. Each
call takes a live session opened over the profile's snapshot, or over a
snapshot that extends it. The calls add no declarations and prove nothing.
They accept profiles built with `ProfileLevel.FOUNDATION` or later (before `ProfileLevel.EXACT_ARITHMETIC` there are
no rational literals); numeric evaluation is a separate service, just as
the polynomial theory and theorem library have separate builders.

Each call reads the profile's declarations into the session in a
transaction of its own and charges the session's work allowance, set when
the session is opened; there is no other limit on the number of calls a
session takes, and an exhausted allowance raises `LIMIT`. The Python
client exposes the same calls and records through the
[prebuilt core](../../guides/python.md#exact-numbers-and-scalar).

## Exact assignments and results

`ExactValue(re, im, pi_re, pi_im, roots)` represents
`re + i*im + (pi_re + i*pi_im)*pi + sum(q*sqrt(r))`. All coefficients and
radicands are `apn_mojo.Rational`; omitted coordinates are zero. Each root pair
is `(q, r)`. A negative radicand uses the principal imaginary square root.
`ExactPoint(assignment)` holds `(Expr, ExactValue)` pairs. Each key must be a
live, monomorphic constant of the session, of type `Scalar`, that is not a
profile declaration, and occur once. An omitted assignment is empty.

```text
def evaluate(session: Session, profile: ScalarProfile, term: Expr, at: ExactPoint,
             precision: Int = 64, max_precision: Int = 512) raises LibError -> NumericValue
```

Precisions are in bits, starting at two or more. Unresolved cuts, zeros, and
infinity directions cause a retry at twice the precision, including a final
retry at `max_precision` when it is not a power-of-two multiple of the start.
Unsupported functions, free locals, and unassigned constants are inconclusive.
Malformed settings, wrong types, invalid handles, and invalid assignments
raise `LibError`; numeric capacity failures retain a diagnostic under `LIMIT`.

| `NumericValue.kind` | Active fields |
|---|---|
| `BALL` | `ball: Optional[ComplexBall]` |
| `INFINITE` | `infinite: Optional[InfiniteClass]` |
| `INCONCLUSIVE` | `reason: String` |

`InfiniteClass.kind` is `DIRECTED`, `COMPLEX_INFINITY`, or `INDETERMINATE`.
Only `DIRECTED` has a `direction: Optional[ComplexBall]`, enclosing the unit
direction. `INDETERMINATE` is an actual carrier value, distinct from missing
numeric information. The inactive optional fields are absent.

apn_mojo's `ComplexBall` is a rectangle of two real balls. Exact rational,
π-linear, and radical coordinate information is retained alongside enclosures
where arithmetic preserves it. This distinguishes an exact boundary from a
small interval crossing that boundary. Unresolved information is never rounded
onto a cut. Derived exact metadata is optional and capped at 4,096 bits of
coefficients/radicands and 64 radical cross-products; dropping it retains the
ball enclosure and may make a boundary decision inconclusive. The extended carrier's arithmetic, powers, roots, exponential,
logarithm, and all 24 elementary functions use the profile's specified values.

## Guard decisions

```text
def decide(session: Session, profile: ScalarProfile, atom: ScalarAtom, at: ExactPoint,
           precision: Int = 64, max_precision: Int = 512) raises LibError -> GuardDecision
```

`GuardDecision.HOLDS`, `.FAILS`, and `.UNDECIDED` implement the F-5 atoms,
including extended-real order and the distinct closures of each cut.
`ScalarAtom`'s arities, coordinate-bound restrictions, and function identities
are validated. None of these decisions can discharge a proof guard; that still
requires kernel evidence.

## Counterexample search

```text
def refute(session: Session, profile: ScalarProfile, lhs: Expr, rhs: Expr, guard: Expr,
           variables: List[Expr], config: FilterConfig = FilterConfig()) raises LibError -> FilterVerdict
```

The variables are distinct `Scalar` constants of the session. The guard is a
proposition of the session over those variables and the profile's constants.
Unknown guard propositions remain undecided.

`FilterConfig` has these defaults:

| Field | Default | Meaning |
|---|---|---|
| `seed` | `0x5CA1A7` | SplitMix64 state |
| `random_points` | `256` | Random count; also the cap on a multivariable structured product |
| `scales` | `[1, 4, 16]` | Positive rational box half-widths, cycled in order |
| `precision` | `80` | Initial precision in bits |
| `max_precision` | `320` | Maximum retry precision |
| `max_undecided_fraction` | `0.1` | Allowed unresolved fraction of attempted points |
| `workers` | `0` | Numeric workers: zero selects available logical cores, up to 64; 1–64 selects explicitly |

Independent assignments run in bounded fp_mojo worker jobs over one immutable
compiled program. Assignment generation and outcome selection retain sample
order: the seed, first counterexample, and reported counts are unchanged by
worker count. At most eight assignments per worker are in flight; speculative
later results do not change a returned earlier refutation.

Sampling visits cell interiors, cut pieces and branch points, exact affine
singularities, and guard boundaries before seeded random points. Rational
complex affine changes of coordinates transport cuts and poles; common π
factors cancel when the resulting exact points are representable. Arbitrary
nonlinear preimages are not solved. A line arrangement supplies representatives
on both sides of its boundaries. Multivariable products interleave equal-rank
assignments with breadth-first order by the sum of per-variable sample ranks.
This gives thin real-axis guards early coverage within deterministic truncation.

| `FilterVerdict.kind` | Result |
|---|---|
| `PASSED` | `points` guard-satisfying, conclusive samples were checked |
| `REFUTED` | `witness`, `lhs`, and `rhs` retain the first exact assignment and both results |
| `INCONCLUSIVE` | `undecided` and `total` report unresolved and attempted samples |

`total` includes points discarded because their guard was false. A search with
no conclusive, guard-satisfying sample is inconclusive. `PASSED` establishes
nothing about a rule's universal truth. Disjoint finite enclosures, distinct
finite/nonfinite classes, or certified distinct infinities can refute it.

See the [numeric theory](../theory/numeric.md) and numeric semantics contract.

## Declarations

<!-- api: src/scalar/_numeric_types.mojo ExactValue -->

<!-- api: src/scalar/_dag_numeric_api.mojo ExactPoint -->

<!-- api: src/scalar/_numeric_types.mojo InfiniteClass -->

<!-- api: src/scalar/_numeric_types.mojo NumericValue -->

<!-- api: src/scalar/_numeric_types.mojo GuardDecision -->

<!-- api: src/scalar/_dag_api.mojo evaluate -->

<!-- api: src/scalar/_dag_api.mojo decide -->

<!-- api: src/scalar/_filter_core.mojo FilterConfig -->

<!-- api: src/scalar/_dag_numeric_api.mojo FilterVerdict -->

<!-- api: src/scalar/_dag_api.mojo refute -->
