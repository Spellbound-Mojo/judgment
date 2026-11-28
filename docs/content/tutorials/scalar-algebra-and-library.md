# 4.3 Guarded algebra, Scalar polynomials, and the theorem library

[Tutorial sequence](index.md) · Previous: [4.2 Extended complex numbers with Scalar](scalar-basics.md)

**Goal:** derive guarded rational-function equalities with `transfer`,
translate `ScalarAtom` guards with `to_guard` and `is_generic`, split G1's four
carrier cases with `class_split`, generate literal domain facts with
`literal_facts`, and prove polynomial identities with `reify` and `identity`.

## Guarded rational-function transfer

Consider

$$
\frac{x^2 - 1}{x - 1} = x + 1.
$$

Over the extended complex carrier, this equation fails at $x = 1$ ($0/0 = \mathrm{indet} \neq 2$)
and at $x = \tilde{\infty}$. `transfer` decides rational-function equality,
computes the exact generic guard, and returns a kernel-checked derivation of
`guard → lhs = rhs`.

## Companion symbolic helpers

- **`to_guard` and `is_generic`:** translate any F-5 `ScalarAtom` (`FINITE`,
  `NONZERO`, `REAL`, `INTEGER`, `LT`, `LE`, `RE`, `IM`, `OFFCUT`, `UNWOUND`)
  into a HOL proposition in the active session, and test whether an atom is
  generic (`FINITE` or `NONZERO`).
- **`class_split`:** splits a Scalar expression into G1's four exhaustive
  carrier cases (`ClassCase` codes `0` finite, `1` Indeterminate, `2`
  ComplexInfinity, `3` directed infinity with its fixed finite nonzero
  `witness`).
- **`literal_facts`:** derives four checked domain steps (`real`, `finite`,
  `rational`, and `integer` or its negation) for an exact rational value.

## Polynomial reification and identities

`build_scalar_poly` installs the P-4 polynomial theory (reopened via
`Session.open(poly.sealed_snapshot())`). Over arbitrary Scalar subexpressions
(including opaque atoms), `reify` converts an expression into a canonical
formal polynomial literal paired with a checked evaluation step, and `identity`
proves `finite(atoms) → lhs = rhs` whenever both sides share the same canonical
polynomial.

<!-- example: docs/examples/scalar/transfer_and_poly.mojo -->

| Operation | Input | Derived guard / output | Result |
|---|---|---|---|
| `transfer` | `(x^2 - 1) / (x - 1)` vs. `x + 1` | `finite(x)` and `x - 1 ≠ 0` | Checked `Step` for `guard → lhs = rhs` |
| `to_guard` / `is_generic` | `ScalarAtom(NONZERO, [x - 1])` | `~(x - 1 = 0)`, generic = `True` | HOL guard `Expr` |
| `class_split` | `x` | 4 `ClassCase` frames (`witness` on case 3) | Exhaustive G1 case frames |
| `literal_facts` | `1/2` | `real`, `finite`, `rational`, `~integer` | 4 checked domain `Step`s |
| `reify` + `identity` | `(a + b)^2` vs. `a^2 + 2ab + b^2` | `finite(a)` and `finite(b)` | Checked `Step` for `guard → lhs = rhs` |

Every derived step is checked by `judgment_core`. When two expressions are not
algebraically equal, `transfer` returns `TransferResult.NOT_EQUAL` and
`identity` returns `None`. Over opaque atoms (for example,
`sin(x)^2 + cos(x)^2` vs. `1`), `identity` returning `None` means the terms are
not polynomially identical, not that they are mathematically unequal.

## Minimal exact-arithmetic setup

When only exact rational folding and `literal_facts` are needed (without powers
or polynomials), `ProfileLevel.EXACT_ARITHMETIC` builds substantially faster:

<!-- example: docs/examples/scalar/build_exact_arithmetic.mojo -->

## Indexed library and HOL model

- **Indexed theorem library (`ScalarLibrary.index`):** discrimination tree over
  380+ checked theorems (`arithmetic`, `order`, `domains`, `infinity`, `powers`,
  `elementary`) plus validated `CommutativeRing`, `OrderedField`, and
  `PolynomialEvaluation` bundles
  ([theorem library reference](../scalar/reference/library.md)).
- **HOL model and analytic laws:** `build_model`, `build_bridges`,
  `build_classes`, and `build_analysis` construct a conservative model of
  Scalar inside [judgment_mathlib](../judgment_mathlib/index.md), discharging
  G1–G7 and proving 105 analytic identities ($\sqrt{(-1)^2} = 1$, $\log(e^z)$,
  inverse trigonometric ranges).

## Exercise

In `transfer_and_poly.mojo`, change `rhs` from `plus(x, one)` to
`plus(x, plus(one, one))` ($x + 2$). What does `transfer` return?

<details markdown="1">
<summary>Answer</summary>

`TransferResult.NOT_EQUAL`. Calling `proved.step()` then raises `SHAPE`.

</details>

**Next:** [4.4 Test conjectures numerically and find counterexamples](scalar-numeric-filter.md).
