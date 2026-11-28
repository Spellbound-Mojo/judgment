# 2.2 Structure larger proofs: claims, abbreviations, and binders

[Tutorial sequence](index.md) · Previous: [2.1 Negation, equivalence, and witnesses](logic-and-witnesses.md)

**Goal:** factor local lemmas with `have`, introduce local abbreviations with
`define`/`fold`/`unfold`, and rewrite under quantifiers with `under`.

These three operations scope proof structure to a branch without extending the
session's global theory.

## Intermediate claims (`have`)

`proof.have("name", proposition)` splits the branch into:

1. a new subgoal (`step`) with target `proposition`, evaluated in the context
   preceding the claim; and
2. the continuation, where `step.fact()` is available as a local hypothesis.

A claim may be deferred with `sorry()` while finishing the continuation. It
cannot cite itself, and `proof.finish()` refuses completion until every claim
(used or unused) is solved.

<!-- example: docs/examples/library/intermediate_claims.mojo -->

Once `step` is closed, `proof.finish()` discharges the local hypothesis and
records zero axiom dependencies.

## Local definitions (`define`, `fold`, `unfold`)

`proof.define("t", expr)` introduces a local abbreviation scoped to the current
branch and its descendants (unlike `s.define(...)`, it does not modify the
session theory). Use `fold(t)` to replace an occurrence of `expr` with `t` and
`unfold(t)` to expand `t`:

<!-- example: docs/examples/library/local_definitions.mojo -->

Folding and unfolding are explicit; conversion does not expand local
abbreviations implicitly. At `proof.finish()`, the local definition is
discharged and the registered theorem states the original unabbreviated formula
`∀x:A. f(f(x)) = f(f(x))`.

## Rewriting under binders (`under`)

Ordinary `at(...)` searches treat quantifier and lambda bodies as opaque to
prevent free-variable capture. To rewrite inside `∀x:A. x = a`, call
`under("z")` to open the binder with a fresh local variable `z`, rewrite inside
`opened.body()`, and close the scope with `opened.finish()`:

<!-- example: docs/examples/library/binder_rewrites.mojo -->

`under("z")` fixes a fresh variable over the current frame, performs the
rewrite, and lifts the equality across the binder by congruence when
`opened.finish()` runs.

## Summary

| Operation | Scope | Role |
|---|---|---|
| `proof.have(name, prop)` | Current branch and continuation | Local lemma without a global declaration. |
| `proof.define(name, expr)` | Current branch and descendants | Local abbreviation; switch explicitly with `fold` / `unfold`. |
| `focus.under(name)` | Until `opened.finish()` | Capture-avoiding rewrite inside `forall`, `exists`, or `lambda_`. |

## Exercises

In `intermediate_claims`, remove `step.resume()` and `step.exact(step.right(h))`.
Does `proof.finish()` succeed once the continuation is solved?

<details markdown="1">
<summary>Answer</summary>

No. `step.fact()` depends on proving `first_component`; leaving `step` deferred
leaves an open obligation in `proof.obligations()`, so `finish()` refuses.

</details>

In `binder_rewrites`, what happens if you call `proof.lhs().at(a).rw(equality)`
directly without `under("z")`?

<details markdown="1">
<summary>Answer</summary>

The call fails (`UNSUPPORTED` or `NO_MATCH`). Binder bodies are opaque to `at`
to prevent variable capture; open them explicitly with `under`.

</details>

**Next:** [2.3 Conditional rewrites and deferred calculations](conditional-algebra.md).
