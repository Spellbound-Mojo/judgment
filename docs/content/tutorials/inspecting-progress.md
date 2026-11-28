# 1.9 See what remains to prove

[Tutorial sequence](index.md) · Previous: [1.8 Inspect and repair a proof](proof-debugging.md)

**Goal:** inspect open obligations programmatically, defer and resume a goal
with `sorry()` / `resume()`, and audit dependencies of a finished theorem.

## Tracking obligations

The example proves $P \to (P \land P)$, splits the conjunction, closes the left
subgoal, defers the right subgoal with `sorry()`, resumes it, and finishes the
proof.

<!-- example: docs/examples/library/inspect_progress.mojo -->

`proof.format()` prints all outstanding goals with their status, branch path,
local context, and target. After `left.exact(premise)`, only the right branch
remains; `right.sorry()` marks it `deferred` (still blocking `finish()`), and
`resume()` returns it to `open`.

## Programmatic inspection

For tooling, proof scripts, or automated search, query structured objects
rather than parsing formatted output:

| Call | Returns |
|---|---|
| `proof.obligations()` | Remaining open and deferred `Goal` snapshots (solved goals omitted). |
| `proof.current_goal()` | Snapshot of the currently selected goal. |
| `goal.status()` / `goal.path()` | Status and branch path. |
| `goal.target()` / `goal.assumptions()` / `goal.variables()` | Target expression, local hypotheses, and local parameters. |
| `goal.data()` | Structured descriptor including a revision token. |
| `proof.select(goal)` | Focus handle for that obligation. |

A `Goal` is an immutable snapshot taken at query time. Re-query `obligations()`
after modifying the proof or restoring a checkpoint; selecting a solved or
replaced goal raises an error.

## Auditing finished theorems

- `print(theorem)` prints the statement with type parameters and hypotheses.
- `theorem.statement().format()` prints the proposition alone.
- `theorem.format(details=True)` prints detailed provenance.
- `theorem.axioms()`, `theorem.admissions()`, and `theorem.imported()` return
  structured dependency lists.

## Exercise

Call `finish()` immediately after `right.sorry()`. What happens?

<details markdown="1">
<summary>Answer</summary>

`finish()` rejects the proof because the deferred branch remains in
`obligations()`. `sorry()` is a placeholder only; it does not discharge a goal.

</details>

**Next:** [2.1 Negation, equivalence, and using witnesses](logic-and-witnesses.md).
