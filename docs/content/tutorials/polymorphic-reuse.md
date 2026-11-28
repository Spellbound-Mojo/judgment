# 3.1 Instantiate polymorphic theorems

[Tutorial sequence](index.md) · Previous: [2.7 Admissions and sealed theories](admissions-and-snapshots.md) · Next: [3.2 Define nonempty subset types](subset-types.md)

Prove `∀x:α. x = x`, save it once, and use it at two different types.
Along the way, construct the identity function `λx:α. x` and observe its
application reduce to its argument.

This example connects three distinct mechanisms: a parameter in a theorem's
header, a bound variable in an expression, and a type parameter of a
theorem. It builds on [definitions and reuse](theories.md).

<!-- example: docs/examples/quantified_theorem.mojo -->

## From a parameter to a binder

`s.type_var("a")` creates the type variable `α` in the session, and
`s.bound_var("x", alpha)` a variable for binders. `lambda_(bx, bx)` binds it,
producing the closed identity function. A bound variable is syntax only:
every free occurrence must be bound before the expression is used as a goal
or evidence.

`s.theorem("identity_refl")` starts a theorem whose header is declared
before its goal. `proof.type_var("a")` declares the theorem's own type
parameter, and `proof.var("x", a)` an arbitrary term parameter, which
finishing the theorem universally quantifies. `proof.bound_var("v", a)` is
another syntax variable, owned by the proof.

Applying `λv. v` to `x` performs beta reduction during construction, so
the result is the same expression as `x`, which `same_as` confirms. This is
computation, not an inference that an arbitrary proposition holds.

`proof.goal(applied == x)` fixes the statement, `rfl` closes it by
reflexivity, and `finish()` declares the theorem `∀x:α. x = x`. The example
builds that proposition independently and checks that no axiom was used.

## Instantiate types and values separately

The saved theorem is generic: `type_params` reports its type parameters in
the order `use` expects. Here the list has just `α`.

`s.use(frame, fact, terms=..., type_args=...)` instantiates a fact at a
frame; `s.base()` is the session's base frame, here its root, with no
local variables or assumptions. Its two argument lists have different
meanings:

| Arguments | Substitution in this example |
|---|---|
| `type_args=[prop]`, `terms=[truth]` | Set `α` to `Prop`, then instantiate the quantified `x` with `True` |
| `type_args=[functions]`, `terms=[identity]` | Set `α` to the function type `α → α`, then instantiate `x` with the identity function |

The second case uses a function as a value, which simple higher-order
logic supports. It proves the function equals itself; it does not use
function extensionality to infer equality from pointwise behavior.

Omitting the type argument is refused. This call expects explicit type
instantiation even when a human could infer it from a term argument. For
several type parameters, consult `type_params` rather than guessing an
order from their printed names.

A header premise declared with `given(name, proposition)` becomes an
implication of the finished theorem, so reusing the theorem still requires
evidence for it. See the [checked transformation](certified-rewrite.md) for
a conditional theorem. For a type built from a predicate on values,
continue with [nonempty subset types](subset-types.md).
