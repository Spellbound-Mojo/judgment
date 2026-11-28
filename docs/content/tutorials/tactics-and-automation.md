# 2.4 Tactics, proof holes, and theorem discovery

[Tutorial sequence](index.md) · Previous: [2.3 Conditional rewrites and calculations](conditional-algebra.md)

**Goal:** compose atomic tactic pipelines, construct session-free `TacticData`
search candidates, refine partial proof terms containing holes, and query
applicable lemmas with `suggest`.

## Composing tactics

`proof.tactics()` returns a `Tactics` factory producing composable `Tactic`
values. Chain steps with `.then(...)`, enforce goal closure with
`.require_closed()`, and execute with `proof.by(...)`:

<!-- example: docs/examples/library/composed_tactics.mojo -->

`t.intro().then(t.split()).then(t.assumption()).require_closed()` executes
atomically: if it fails to close the goal, the proof state is unchanged.
`report.status()` reports `"solved"`, `"progress"`, `"no_change"`, or
`"no_match"`.

## Session-free data tactics (`GoalData` and `TacticData`)

To separate strategy selection (in a planner, search loop, or worker thread)
from execution inside a `Session`:

- `proof.current_goal().data()` extracts a plain `GoalData` snapshot (target,
  variables, premises, path, and revision token) with no session handle.
- `TacticData` encodes tactic scripts as plain data (`TacticData.split()`,
  `TacticData.witness(ExprData.name("a"))`, `TacticData.exact("ra")`, chained
  with `.then(...)`).
- `proof.trial(proof.compile(...))` evaluates a compiled candidate without
  mutating the proof state.
- `proof.by(candidate)` commits a `Candidate`, checking its path and revision
  token to reject stale candidates.

<!-- example: docs/examples/library/tactic_data.mojo -->

The same data boundary underlies deterministic concurrent search in
[Lesson 5.3](concurrent-search.md).

## Partial proof recipes and holes

To supply part of a proof term while leaving subgoals as named holes, use
`recipe(...)`, `hole(name, target)`, and `proof.refine(...)`:

<!-- example: docs/examples/library/partial_recipes.mojo -->

`proof.refine(...)` checks that the partial recipe matches the target and
returns a map from hole names (here `"prove_P"`) to live `Proof` subgoals.

## Theorem discovery (`suggest`)

`proof.suggest(prefix)` scans registered theorems matching `prefix`, checks
applicability against the current goal without modifying proof state, and
returns ranked `Suggestion` values listing each lemma's name and remaining
premises:

<!-- example: docs/examples/library/theorem_discovery.mojo -->

Pass the selected suggestion to `proof.apply(candidates[0])`; `suggest` never
modifies the proof on its own.

## Exercise

In `tactic_data`, reverse the order of `first` and `second` in `candidates`.
How many `trial` calls execute before `proof.by(candidate)` commits?

<details markdown="1">
<summary>Answer</summary>

One. When the solving candidate is tested first, `proof.trial(...)` returns
`"solved"`, `proof.by(candidate)` commits immediately, and the loop exits.

</details>

**Next:** [2.5 Tactic combinators and deferred rewrites](tactic-combinators.md).
