# 4.4 Test conjectures numerically and find counterexamples

[Tutorial sequence](index.md) · Previous: [4.3 Guarded algebra and polynomials](scalar-algebra-and-library.md)

**Goal:** evaluate Scalar expressions at exact points with cut-aware ball
arithmetic (`evaluate`), decide guard predicates (`decide`), and run
deterministic parallel counterexample search (`refute`) before attempting a
formal proof.

## Numeric evaluation, guard decision, and refutation

| Function | Operation | Output |
|---|---|---|
| `evaluate(s, profile, term, at)` | Evaluates `term` at an `ExactPoint` using adaptive-precision complex ball arithmetic with exact rational, $\pi$, and radical boundary tracking. | `ComplexBall`, `InfiniteClass` (`DIRECTED`, `COMPLEX_INFINITY`, `INDETERMINATE`), or `INCONCLUSIVE`. |
| `decide(s, profile, atom, at)` | Evaluates a `ScalarAtom` predicate (`FINITE`, `NONZERO`, `REAL`, `OFFCUT`, `UNWOUND`, …) at an `ExactPoint`. | `HOLDS`, `FAILS`, or `UNDECIDED`. |
| `refute(s, profile, lhs, rhs, guard, vars, config)` | Tests structured points (poles, branch points, cut pieces, guard boundaries) and seeded random points deterministically across worker threads. | `REFUTED` with an exact counterexample, or `PASSED` (testing evidence only, never a proof). |

## Detecting a missing guard

For $(x^2 - 1)/(x - 1) = x + 1$ ([Lesson 4.3](scalar-algebra-and-library.md)),
the example below detects the missing pole guard $x - 1 \neq 0$, decides exact
`NONZERO` and principal-strip (`UNWOUND`, $\operatorname{Im} x \in (-\pi, \pi]$)
guards, and passes once the full guard is supplied:

<!-- example: docs/examples/scalar/numeric_filter.mojo -->

Key semantic properties:

- **Explicit poles and infinities:** at $x = 1$, `evaluate` classifies `lhs` as
  `InfiniteClass.INDETERMINATE` and `rhs` as a ball enclosing `2`, separating
  them without floating-point `NaN` ambiguity.
- **Cut-aware guards:** `decide` evaluates `ScalarAtom` predicates exactly on
  boundaries (`NONZERO`, `UNWOUND`; under `ProfileLevel.ELEMENTARY_FUNCTIONS`,
  `OFFCUT` checks branch cuts of `log`, `sqrt`, and inverse trigonometric
  functions without rounding boundary points into the interior).
- **Determinism across worker counts:** changing `workers` in `FilterConfig`
  does not alter the sampling order, first counterexample, or sample counts.

## Evidence boundary

`FilterVerdict.PASSED` reports only that every conclusive, guard-satisfying
sample agreed; it never produces a `Fact` or discharges a proof obligation. Use
`refute` to reject false conjectures or incomplete guards cheaply, then prove
surviving identities through `Session` or `scalar.transfer`.

For exact coordinate constructors (including $\pi$-linear terms and radicals in
`ExactValue`), see the [numeric semantics reference](../scalar/reference/numeric.md).

## Exercise

In `numeric_filter`, replace `full_guard` with `s.true_()` when calling
`refute`. What verdict is returned?

<details markdown="1">
<summary>Answer</summary>

`FilterVerdict.REFUTED` at `x = 1`, where `True` holds, `lhs` evaluates to
`Indeterminate`, and `rhs` evaluates to `2`.

</details>

**Next:** [4.5 Natural numbers, induction, and primitive recursion](natural-numbers.md).
