# 1.4 Rewrite with a reason

[Tutorial sequence](index.md) · Previous: [1.3 Talk about arbitrary values](quantified-theorems.md)

**Goal:** prove congruence $\forall a, b:A.\;\forall f:(A \to A).\;a = b \to f(a) = f(b)$
using targeted subterm rewriting.

## Statement and example

$$
\forall a:A.\;\forall b:A.\;\forall f:(A \to A).\;a = b \to f(a) = f(b).
$$

Use `arrow(A, A)` for function types and `implies` for logical implication.
Calling `f(a)` builds a symbolic HOL application.

<!-- example: docs/examples/library/typed_proof.mojo -->

In the theorem header, `proof.given("h", a == b)` introduces a named premise
before `goal(...)` fixes the conclusion. Unlike `intro`, which destructs an
implication already in the goal, `given` attaches a premise in the header that
becomes an implication when `finish()` discharges it.

## Focused rewriting

The focus chain identifies the exact occurrence to rewrite:

| Call | Role |
|---|---|
| `proof.lhs()` | Focuses on the left-hand side `f(a)` of an equality goal. |
| `.at(a)` | Selects `a` within that focus. |
| `.rw(h)` | Rewrites the focused subterm using `h : a = b`, producing `f(b)`. |

This reduces the goal to `f(b) = f(b)`, closed by `proof.rfl()`. `proof.finish()`
records the congruence derivation for the original goal.

When a subterm appears multiple times, pass 1-based `occurrence=k` to `at(...)`
(covered in [Lesson 1.8](proof-debugging.md)).

Note that `rfl()` checks definitional equality under conversion only; it does
not search local hypotheses for equalities, so `h` must be applied explicitly
via `rw`.

## Exercise

Rewrite the right-hand side instead using `proof.rhs().at(b).rw(h, reverse=True)`
followed by `rfl()`. What is the goal immediately before `rfl()`?

<details markdown="1">
<summary>Answer</summary>

`f(a) = f(a)`. Rewriting in reverse replaces `b` with `a` in `f(b)` while
proving the same theorem `a = b → f(a) = f(b)`.

</details>

**Next:** [1.5 Write an equality calculation](calculations.md).
