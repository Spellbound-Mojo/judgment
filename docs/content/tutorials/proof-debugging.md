# 1.8 Inspect and repair a proof

[Tutorial sequence](index.md) · Previous: [1.7 Define names and track assumptions](theories.md)

**Goal:** save a proof checkpoint, diagnose a `no_match` tactic refusal after
rewriting the wrong occurrence, restore the checkpoint, and close the goal.

## Diagnosing an unsuccessful tactic

Given $P = Q$ and the goal $((P \land R) \lor (P \land R)) = ((P \land R) \lor (Q \land R))$,
rewriting occurrence 1 of $P$ is logically valid but leads to a state that
`rfl()` cannot close.

<!-- example: docs/examples/library/checkpoint_retry.mojo -->

1. `proof.checkpoint()` snapshots the current proof draft before the rewrite.
2. Rewriting occurrence 1 succeeds; `proof.by(t.rfl())` then returns a report
   with status `no_match` and `trial.changed() == False`. The earlier rewrite
   remains in effect on `proof.target()`.
3. `proof.restore(saved)` rewinds the proof draft to the checkpoint. Previously
   acquired focus handles become invalid and must be re-acquired.
4. Rewriting with `occurrence=2` produces a reflexive goal that `rfl()` closes.

A `no_match` report (or a `LIMIT` error) means that attempt did not close the
goal; it does not establish that the goal is false.

## Inspection API

| Call | Returns |
|---|---|
| `proof.target().format()` | Proposition of the selected goal. |
| `proof.format()` | All open and deferred goals with local contexts and status. |
| `proof.obligations()` | Structured list of remaining goals. |
| `proof.select(name)` | Focus handle for a named obligation. |
| `fact.statement().format()` | Exact statement proved by a `Fact`. |

See [Troubleshooting](../guides/troubleshooting.md) for structured `LibError` /
`JudgmentError` handling. Note that `sorry()` defers a goal (still blocking
`finish()`), whereas `admit(...)` closes a goal by recording an explicit
admission in `admissions()`.

## Exercise

Remove `proof.restore(saved)` while keeping the second rewrite. Why does the
second rewrite fail?

<details markdown="1">
<summary>Answer</summary>

`no_match` leaves the preceding rewrite intact. Only one `P` remains on the
left-hand side, so `occurrence=2` fails to match.

</details>

**Next:** [1.9 See what remains to prove](inspecting-progress.md).
