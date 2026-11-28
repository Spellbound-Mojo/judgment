# 4.1a Declare the arithmetic theory

[Tutorial sequence](index.md) · Back to: [4.1 Exact arithmetic and polynomial literals](arithmetic.md)

This is the complete setup module used by the
[arithmetic tutorial](arithmetic.md). It declares its assumptions through
the same public `Session` API an application uses. It imports no test
fixtures or private modules.

The module declares two carriers, `Q.T` and `P.T`, with `declare_type`, and
their operations with `symbol`. `s.arithmetic(carrier, zero, one, add, mul,
neg)` binds the notation `+`, `*`, and `-` to those operations without
assuming any law. Each law is then admitted with an axiom header:
`s.axiom(name)` declares the law's term parameters with `var`, and
`finish(statement)` states it. These are explicit assumptions; their names
do not imply that a proof has been supplied.

Exact literals are enabled by passing the laws, by slot name, in an
`ArithmeticLaws` bundle:

| Registration | Slots | Assumptions supplied here |
|---|---|---|
| `rationals(name, lt, le, inv, laws)` on `Q.T` | sixteen | the eight ring laws (`add_assoc`, `add_comm`, `add_zero`, `mul_assoc`, `mul_comm`, `mul_one`, `add_inverse`, `left_distrib`), the seven order laws (`lt_irrefl` to `le_iff`), and the guarded inverse law `mul_inverse` |
| `polynomials(name, base, coeff, indet, laws)` on `P.T` | twelve | the eight ring laws and preservation of zero, one, addition, and multiplication by the coefficient embedding (`coeff_zero` to `coeff_mul`) |

On each carrier the associativity, commutativity, and unit laws of addition
and multiplication register the two operations as canonical ACU operators.
The remaining rational laws are R6–R7, O1–O7, and F2 of
[Definition C-5](../theory/conversion.md#literal-kinds); the remaining
polynomial laws are Q1–Q6 of
[Definition C-5P](../theory/polynomials.md#the-kinds-laws). Both carriers
have no domain predicate, so the domain-closure laws are omitted. Neither
kind binds a power operation, so this setup needs no exponent or power laws.
A missing, extra, or misstated slot is refused, and the literal
implementations remain a closed set: the module installs no arithmetic
callback.

Read `assume_ring_laws` and `arithmetic_theory` first for the declaration
order. They show the exact propositions cited by the two registrations.

<!-- source: docs/examples/arithmetic_theory.mojo -->
