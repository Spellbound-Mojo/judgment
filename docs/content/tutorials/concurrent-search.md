# 5.3 Concurrent proof search and parallel lemma checking

[Tutorial sequence](index.md) · Previous: [5.2 Work budgets, proof forks, and cancellation](budgets-and-forks.md)

**Goal:** race candidate `TacticData` scripts across isolated `Session.fork`
workspaces with deterministic lowest-index selection (`first`), and check a
dependency DAG of lemmas concurrently (`check_lemmas`).

*(Direct-package Mojo only. Build once with `pixi run build-search`.)*

## Deterministic concurrent proof search

Concurrent proof search raises two hazards: shared mutable session state and
schedule-dependent proof outcomes. `judgment_search` eliminates both:

- Each candidate runs in an isolated `Session.fork` workspace with a fixed work
  allowance.
- Candidates cross thread boundaries as plain `TacticData`
  ([Lesson 2.4](tactics-and-automation.md)), never live session handles.
- `first(...)` always selects the lowest-index succeeding candidate regardless
  of worker count or completion order, cancels higher-index workers, and
  replays the winning candidate deterministically into the parent proof.

## Racing candidates with `first`

Three `TacticData` candidates target $\exists y:T.\ R(y)$ given $R(a)$:

- Index 0: `split()` (returns `no_match`).
- Index 1: `witness(a)` followed by `exact("ra")` (succeeds).
- Index 2: `witness(a)` followed by `assumption()` (succeeds).

Even with `workers=2`, `first` deterministically selects index `1`:

<!-- example: docs/examples/search/first.mojo -->

Before spawning forks, `first` verifies that total work across all candidate
forks plus replay fits within the proof's remaining allowance, failing with
`LIMIT` before forking if it does not.

`SearchEvidence` stores one of NONE, REPLAY and ADOPTION. Numeric inputs pass
through `SearchEvidence.from_code`, which returns a typed Result, or the checked
numeric constructor, which raises LibError for invalid codes. Read the external
number with `code()`.

`SearchLimits.deadline_ns` is a cancellation timeout for candidate execution.
It starts when the IO returned by `first_io` executes, after `prepare_first`; preparation and
`commit_first` replay are outside it. Expiry requests cancellation and waits
for admitted native work to finish draining, so it is not an end-to-end latency
bound. An expired search commits no candidate and charges each allowance in
full. The sequential reference does not accept a deadline.

Tactic reports and search results retain their existing `status()` strings.
Native clients can use `status_kind()` and the closed `TacticStatus` constants;
`TacticStatus.from_label` validates external labels. The legacy report and
result constructors now reject unknown labels with `LibErrorKind.SHAPE`.
A successful trial can still report `changed() == False`.

## Parallel lemma checking (`check_lemmas`)

`check_lemmas(s, jobs, workers, config)` executes each `LemmaJob` in its own
fork once its declared dependencies finish, checks proofs concurrently, and
registers finished theorems in deterministic job order:

<!-- example: docs/examples/search/lemmas.mojo -->

Here `identity` and `constant` execute concurrently, and `weakened` receives
the checked `Fact` for `identity` via `uses[0]` upon completion. The search
layer is untrusted; every registered theorem is checked by `judgment_core`.

For composition, `prepare_lemmas`, `lemmas_io` and `commit_lemmas` separate
preparation, execution and adoption. `lemmas_io` uses the caller's runtime;
failed proofs retain their `LibError` kind, kernel kind and diagnostic.
Cancellation drains started workers before releasing the staging fork. Native
proof callbacks must return for draining to finish. If cancellation returns no
batch outcome to commit, only preparation work is charged to the parent.

See the [`judgment_search` API reference](../reference/judgment_search.md) for
cancellation (`StopSignal`), budgets, and error-ordering semantics.

## Exercise

In `first.mojo`, swap candidates 1 and 2 while keeping candidate 0 (`split()`).
What index does `first` select, and does changing `workers=1` to `workers=4`
change the result?

<details markdown="1">
<summary>Answer</summary>

Index `1` (now the `assumption()` candidate). Changing `workers` does not alter
the selected index or outcomes up to that index.

</details>

**Next:** [5.4 Save and reopen a binary library](saving-libraries.md).
