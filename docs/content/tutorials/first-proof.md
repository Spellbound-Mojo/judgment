# 1.1 Prove your first theorem

[Tutorial sequence](index.md) · Next: [1.2 Prove by cases](proof-by-cases.md)

**Goal:** prove $(P \land Q) \to (Q \land P)$ using a goal-first `Proof`.
Complete [setup](index.md#get-ready) first.

## Statement and example

We construct the implication

$$
(P \land Q) \to (Q \land P)
$$

for two declared proposition symbols `P` and `Q`, assume the conjunction,
project its components in reverse order, re-conjoin them, and discharge the
assumption.

<!-- example: docs/examples/library/quick_start_goal.mojo -->

## Declarations and expressions

`Session()` holds declarations, expressions, proof drafts, and proved facts.
Handles belong to the session that created them and cannot be mixed across
sessions.

- `s.prop("P")` declares a proposition symbol and returns its `Expr`; it does
  not assert `P`.
- `P & Q` and `implies(P & Q, Q & P)` build symbolic HOL expressions (not
  host-language Booleans; in Python, use `&`, not `and`).
- `s.theorem("swap", target)` opens a proof draft for `target`. The name is
  registered in the session only when `finish()` succeeds.

## Proof steps

`proof.intro("h")` introduces the implication's antecedent as a local
assumption `h` and updates the goal to its consequent:

| Call | Effect |
|---|---|
| `intro("h")` | Assumes `P & Q`; goal becomes `Q & P`. |
| `right(h)` | Derives `Q` under `h`. |
| `left(h)` | Derives `P` under `h`. |
| `conjoin(right(h), left(h))` | Derives `Q & P` under `h`. |
| `exact(...)` | Closes the current goal with the supplied derivation. |

`exact` checks that the supplied derivation matches the selected goal; it does
not search.

## Finishing and inspecting the result

`proof.finish()` verifies that all obligations are closed, discharges `h` into
the implication, and registers the theorem as a `Fact` (retrievable later via
`s.fact("swap")`).

The printed `⊢` denotes a checked theorem with no added axioms. `P` and `Q` are
session constants rather than universally quantified parameters;
[Lesson 1.3](quantified-theorems.md) covers quantified theorem headers.

## Exercises

Change the target to `implies(P, P)` under a fresh name. After `intro("h")`,
what closes the goal?

<details markdown="1">
<summary>Answer</summary>

`proof.exact(h)` followed by `proof.finish()`. `h` proves `P` in the local
context, and `finish()` discharges it to yield `P → P`.

</details>

Change the target to `implies(P, Q)` while keeping `exact(h)`.

<details markdown="1">
<summary>Expected behavior</summary>

The kernel rejects `exact(h)` because `h` proves `P`, whereas the goal is `Q`.

</details>

**Next:** [1.2 Prove by cases](proof-by-cases.md).
