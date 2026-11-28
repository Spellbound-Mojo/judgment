# 4.1 Compute exact arithmetic and polynomial literals

[Tutorial sequence](index.md) · Previous: [3.4 Class hierarchies, subsets, and custom ACU](classes-and-acu.md)

Use literal arithmetic when an expression's operands are known exact
values. This tutorial adds `1/2` and `1/3`, multiplies two formal
polynomials, and proves the resulting equalities. It also shows two cases
that stay unevaluated: an inverse of zero and a symbolic distribution.

A new session supplies logic. It does not choose a number system for
your application. The example therefore has a setup module that declares
carriers, operations, and the laws used by the arithmetic implementation.

## Know the assumptions

The example's `arithmetic_theory` helper registers an abstract ordered field
with rational literals and a formal-polynomial kind over that field.
**It admits the mathematical laws as axioms.** The kernel checks their
types and required shapes; it does not prove these assumptions consistent.
This setup does not uniquely characterize the field as the standard
rationals, and it does not import a standard mathematical library.

The helper is included with the example and uses only public APIs. Keep
`arithmetic.mojo` and `arithmetic_theory.mojo` together if you download them.
The [complete setup](arithmetic-setup.md) shows every admitted law. A theorem
library can instead supply proved law facts with the same statements.

<!-- example: docs/examples/arithmetic.mojo -->

## Register operations, then construct values

`Arithmetic.rationals` and `Arithmetic.polynomials` connect a carrier's
bound operations to named law facts and return the carrier's exact
profile. This example enables exact rationals and formal polynomials;
`Arithmetic.integers` enables exact integers, with the ordered-ring laws
described in the [conversion theory](../theory/conversion.md).

Once a profile is registered, `rational(1, 2)` and `number(1)` construct
exact values, and arithmetic on literal operands folds during construction.
Thus `half + third` is already the same expression as `rational(5, 6)`
when it is built, and `number(0)` is the same expression as `rational(0, 1)`.

A definition can still name the unevaluated form. The theorem
`rational_sum` states that `half_plus_third` equals `5/6`; `change` unfolds
the definition and `rfl` closes the goal. Its `axioms()` are not empty: the
proof rests on the admitted laws that justify literal folding.

The inverse law only determines the result for nonzero operands. The
inverse of zero therefore remains the application `Q.inv(0)`. It is not
silently assigned zero or infinity.

## Separate polynomial data from symbolic terms

`indeterminate(0)` constructs the formal indeterminate `X[0]` as literal
data. A complete polynomial is one literal with a canonical sparse
coefficient representation. It can contain indeterminates and still be a
literal.

Multiplying `(X[0] + 1)` and `(X[0] - 1)` produces `X[0]^2 - 1`. The
assertion compares it with `polynomial([-1, 0, 1])`, whose coefficients
are written by hand in ascending degree, rather than calling
multiplication again to manufacture the expected answer. `rfl` proves the
equality, and the theorem again rests on the admitted laws.

A header parameter `p` of polynomial type is different: it stands for an
arbitrary polynomial, with no known coefficient list. The expression
`p * (p + 1)` does not evaluate to a literal, and conversion does not
distribute it into `p * p + p`: `rfl` is refused. That identity requires
the distributivity law, used through ordinary proof steps. A refused `rfl`
is not a proof that the expressions are unequal.

## Choose the right arithmetic layer

Use `apn_mojo` directly for numeric computation that does not need a
logical judgment. Use judgment's literal kinds when exact computation is part
of a checked symbolic derivation. Results of external algorithms (such as
polynomial factorization) still need evidence; see
[integration contracts](../architecture/integration.md#arithmetic-dependencies).

**Next:** [4.2 Extended complex numbers with Scalar](scalar-basics.md).
