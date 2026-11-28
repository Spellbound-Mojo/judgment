# 5.2 Work budgets, proof forks, and cancellation

[Tutorial sequence](index.md) · Previous: [5.1 Transactions, snapshots, and forks](scoped-work.md)

**Goal:** inspect and manage deterministic session work allowances, isolate
speculative proof attempts with `Proof.fork`, and cancel forked tactics with
`StopSignal`.

Every input-dependent step in `judgment` charges a deterministic work counter
(ground rule G3), bounding runtime independently of wall-clock timing.

## Governance primitives

| API | Role |
|---|---|
| `s.work_remaining()` / `s.spend(n)` / `s.add_work(n)` | Query remaining work units, deduct explicit units, or extend the allowance. |
| `proof.fork_cost()` / `proof.fork(work, stop)` | Query fork copy cost, then create an isolated child `Proof` draft with its own allowance `work` and optional `StopSignal`. |
| `StopSignal()` / `.request()` / `.requested()` | Cooperative cancellation flag. Once set, subsequent tactic or trial steps on forks holding the signal return `status() == "resource_exhausted"` with `changed() == False`. |

<!-- example: docs/examples/library/budgets_and_forks.mojo -->

Key properties demonstrated:

1. **Deterministic accounting:** `spend` and `add_work` modify
   `work_remaining()` by exact unit counts, independent of wall-clock time.
2. **Proof-fork isolation:** closing `branch` discharges all obligations on
   `branch` without altering the parent `proof` draft (which retains its open
   obligation).
3. **Atomic cancellation:** after `stop.request()`, `canceled.by(ct.split())`
   returns `status() == "resource_exhausted"` and `changed() == False`, leaving
   both `canceled` and the parent `proof` unchanged.

In [Lesson 5.3](concurrent-search.md), `judgment_search` builds on `Proof.fork`
and `StopSignal` to race candidate tactics across threads and cancel
higher-index workers once a lower-index candidate succeeds.

## Exercise

In `budgets_and_forks`, move `stop.request()` after `canceled.by(ct.split())`.
What status does `report.status()` return?

<details markdown="1">
<summary>Answer</summary>

`"progress"` with `changed() == True`, splitting `Q ∧ P` into subgoals `Q` and
`P`.

</details>

**Next:** [5.3 Concurrent proof search and parallel lemma checking](concurrent-search.md).
