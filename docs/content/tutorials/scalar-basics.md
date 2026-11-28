# 4.2 Extended complex numbers with Scalar

[Tutorial sequence](index.md) · Previous: [4.1 Exact arithmetic and polynomials](arithmetic.md)

**Goal:** construct `judgment`'s extended-complex `Scalar` profile, open a
Scalar session with finite symbolic variables, use exact rational literals and
ACU conversion, and inspect checked theorems from the profile and its
polynomial extension.

Whereas [Lesson 4.1](arithmetic.md) declared a minimal arithmetic theory by
hand, the `scalar` package provides a complete, explicitly axiomatized profile
of extended complex numbers built directly on `Session` and `judgment_core`.

## The `Scalar` carrier

Rather than handling division by zero, infinity, and branch cuts through silent
conventions, `scalar` places every exceptional value in one total carrier type
`scalar.Scalar`:

| Carrier class | Examples | Semantics |
|---|---|---|
| **Finite complex numbers** | $0$, $1$, $1/2$, $-3$, $i$, $\pi$ | Standard complex field arithmetic; satisfies `scalar.finite(x)`. |
| **Directed infinities** | $+\infty$, $-\infty$, $+i\infty$, $\mathrm{dinf}(u)$ | Infinity with unit direction $u$ (e.g., $\tanh(+\infty) = 1$). |
| **Complex infinity** | `scalar.cinf` ($\tilde{\infty}$) | Unsigned infinity: $1/0 = \tilde{\infty}$, $\mathrm{arccot}(\tilde{\infty}) = 0$. |
| **Indeterminate** | `scalar.indet` | Explicit undefined value: $0/0 = \mathrm{indet}$, $(+\infty) - (+\infty) = \mathrm{indet}$. |

Because all operations are total on one carrier, generic algebraic laws carry
explicit domain guards (for instance, $x / x = 1$ holds under
`finite(x) ∧ x ≠ 0`).

## Profile levels and session setup

`build_scalar(budget, level)` constructs and seals a `ScalarProfile` up to the
requested `ProfileLevel`:

- `ProfileLevel.FOUNDATION`: classical HOL foundation, axioms G1–G7, and
  carrier definitions.
- `ProfileLevel.EXACT_ARITHMETIC`: ACU operators (`plus`, `times`), domain
  predicates (`finite`, `real`, `rational`, `integer`, `positive`), and exact
  rational literals.
- `ProfileLevel.POWERS_AND_ROOTS`: powers, roots, and rational-function
  transfer lemmas.
- `ProfileLevel.ALL` (equivalent to `ProfileLevel.ELEMENTARY_FUNCTIONS`): all
  24 elementary functions (`exp`, `log`, `sin`, `cos`, `tan`, `sinh`, `cosh`,
  `tanh`, and their inverses), 14 branch-cut predicates, and 282 formula and
  infinity-limit theorems.

<!-- example: docs/examples/scalar/build_foundation.mojo -->

`session(profile, ["x"], work=...)` opens a fresh `Session` over the sealed
profile snapshot, declares `x : scalar.Scalar`, and initializes
`default_context(s)` with the local hypothesis `scalar.finite(x)` (not a global
axiom).

## Exact literals, ACU conversion, infinity theorems, and polynomials

Building `ProfileLevel.EXACT_ARITHMETIC` together with `build_scalar_poly`
enables four mechanisms in one session:

<!-- example: docs/examples/scalar/exact_and_library.mojo -->

1. **Exact rational folding:** `plus(half, third)` reduces on construction to
   `5/6`, confirmed by `same_as`.
2. **ACU reflexivity:** `plus` is registered with unit `zero`, so
   `x + (y + 1) = (1 + x) + y` closes by `rfl()`.
3. **Explicit infinity laws:** `profile.fact(s, "one_div_zero")`,
   `zero_div_zero`, and `zero_times_infinity` supply `1/0 = ComplexInfinity`,
   `0/0 = Indeterminate`, and `0 * (+∞) = Indeterminate` as checked facts.
4. **Formal polynomials:** `build_scalar_poly(profile, budget)` builds and
   seals the P-4 polynomial theory over Scalar. For the full 24 elementary
   functions and 380+ algebraic and infinity-limit theorems (such as
   `div_self_finite` and `tanh_at_positive_infinity`), build `ProfileLevel.ALL`
   and call `build_library(profile, budget, poly)`.

Profile axioms (`scalar.G1`–`G7` and `classical.*`) are tagged `PROFILE_AXIOM`.
In [the HOL model and bridges](../scalar/theory/bridges.md), every scalar axiom
is discharged conservatively from Isabelle/HOL's `judgment_mathlib`.

## Exercise

In `exact_and_library`, change `ProfileLevel.EXACT_ARITHMETIC` to
`ProfileLevel.FOUNDATION`. Which call fails first, and why?

<details markdown="1">
<summary>Answer</summary>

`profile.literal_kind(s)` raises `NO_MATCH`, because `FOUNDATION` does not
install exact rational literals or ACU operators. Use at least
`ProfileLevel.EXACT_ARITHMETIC` for literals and `ProfileLevel.ALL` for
`build_library`.

</details>

**Next:** [4.3 Guarded algebra, Scalar polynomials, and the theorem library](scalar-algebra-and-library.md).
