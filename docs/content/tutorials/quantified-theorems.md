# 1.3 Talk about arbitrary values

[Tutorial sequence](index.md) · Previous: [1.2 Prove by cases](proof-by-cases.md)

**Goal:** prove $\forall x:A.\;\exists y:A.\;y = x$ using theorem headers,
universal parameters, bound variables, and existential witnesses.

## Statement and example

$$
\forall x:A.\;\exists y:A.\;y = x.
$$

Taking an arbitrary $x:A$ and supplying $x$ as the witness reduces the goal to
$x = x$, closed by reflexivity.

<!-- example: docs/examples/library/compact_quantified_proof.mojo -->

## Theorem headers and bound variables

Calling `s.theorem("self_witness")` without a target opens a header where you
declare the theorem's parameters before fixing its conclusion:

- `proof.type_var("A")` introduces a schematic type parameter `A`.
- `proof.var("x", A)` introduces an arbitrary term parameter of type `A`
  (universally quantified on `finish()`).
- `proof.bound_var("y", A)` creates a binder variable for forming
  `exists(y, ...)`.

`proof.goal(exists(y, y == x))` fixes the conclusion. When `finish()` runs,
term parameters become leading universal quantifiers, while schematic type
parameters are displayed in brackets (`[A]`).

## Witnesses and equality

`proof.witness(x)` instantiates the existential goal with `x`, leaving `x == x`,
which `proof.rfl()` closes.

Note that `==` constructs a symbolic HOL equation `Expr`. To test handle
identity in host code, use `same_as` (for instance, Python `assert x == x`
constructs an `Expr` rather than checking reflexivity).

Compare the three declaration scopes:

| Call | Scope |
|---|---|
| `s.declare_type("Point")` | Declares a concrete type constant in the session theory. |
| `s.symbol("origin", point)` | Declares a concrete term constant in the session theory. |
| `proof.var("x", A)` | Introduces a local parameter universally quantified on `finish()`. |

Similarly, `s.prop("P")` declares a session constant, whereas `proof.prop("P")`
introduces a universally quantified proposition parameter.

## Exercise

Add `proof.var("z", A)` to the header and supply `z` as the witness for
`exists(y, y == x)`. Does `rfl()` succeed?

<details markdown="1">
<summary>Answer</summary>

No. The remaining goal is `z = x`, which is not reflexive for distinct arbitrary
parameters `z` and `x`.

</details>

See [Lesson 3.1](polymorphic-reuse.md) for explicit polymorphic instantiation.

**Next:** [1.4 Rewrite with a reason](rewriting.md).
