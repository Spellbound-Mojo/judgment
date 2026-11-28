# 1.2 Prove by cases

[Tutorial sequence](index.md) · Previous: [1.1 Prove your first theorem](first-proof.md)

**Goal:** prove $(P \lor Q) \to (Q \lor P)$ by disjunction elimination (`cases`)
and introduction (`choose_left`, `choose_right`).

## Disjunction elimination

$$
(P \lor Q) \to (Q \lor P)
$$

Use `|` (not Python's `or`) to construct disjunctions. Eliminating `P | Q`
splits the proof into two independent branches; both must be closed before
`finish()` succeeds.

<!-- example: docs/examples/library/choosing_disjuncts.mojo -->

`intro("either")` binds `P | Q`, and `cases(either, ...)` spawns two named
subgoals (here selected by name rather than using the returned list):

| Branch | Local assumption | Goal before choosing | Goal after choosing |
|---|---|---|---|
| `"left"` | `hp : P` | `Q ∨ P` | `choose_right()` leaves `P`. |
| `"right"` | `hq : Q` | `Q ∨ P` | `choose_left()` leaves `Q`. |

Branch names refer to the eliminated disjunction (`P | Q`), while `choose_left`
and `choose_right` select a side of the target disjunction (`Q | P`). Each
branch accesses its own local context via `branch.fact(...)`; assumptions from
sibling branches are out of scope.

## Connective summary

| Context or goal | Operation | Effect |
|---|---|---|
| Hypothesis `P & Q` | `left` / `right` | Projects one conjunct. |
| Goal `P & Q` | `split()` (or `conjoin`) | Creates two subgoals (or builds evidence directly). |
| Hypothesis `P ∨ Q` | `cases` | Splits into two branches, one per disjunct. |
| Goal `P ∨ Q` | `choose_left()` / `choose_right()` | Reduces the goal to the chosen disjunct. |

Call `finish()` on the root `proof` handle once all branches are closed.
`Axiom dependencies: 0` confirms the theorem depends on no axioms.

## Exercises

In the `P` branch, replace `choose_right()` with `choose_left()` while keeping
`exact(hp)`. Why does `exact` fail?

<details markdown="1">
<summary>Answer</summary>

`choose_left()` sets the goal to `Q`, but this branch only has `hp : P`.

</details>

Restore `choose_right()` and omit `q_case.exact(...)`. Does `proof.finish()`
succeed?

<details markdown="1">
<summary>Answer</summary>

No. `finish()` refuses any proof with an open branch.

</details>

**Next:** [1.3 Talk about arbitrary values](quantified-theorems.md).
