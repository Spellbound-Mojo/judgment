# 2.5 Tactic combinators and deferred rewrites

[Tutorial sequence](index.md) · Previous: [2.4 Tactics, proof holes, and discovery](tactics-and-automation.md)

**Goal:** combine `or_else`, `repeat`, and `all_goals` to close heterogeneous
subgoals atomically, open nested binders with `fresh=True`, and defer targeted
occurrence rewrites with `proof.rewrite(...)`.

## Tactic combinators and deferred rewrites

| Combinator | Semantics |
|---|---|
| `t1.then(t2)` | Execute `t1`, then execute `t2` on the resulting subgoals. |
| `t1.or_else(t2)` | Execute `t1`; on `no_match`, execute `t2` on the unchanged goal. |
| `t.all_goals()` | Apply `t` to every open subgoal produced so far. |
| `t.repeat()` | Iterate `t` (up to a bounded limit) until no further progress occurs. |

To replace a focused occurrence immediately and defer its equality proof as a
named subgoal, call `proof.rewrite(name, at=focus, to=replacement)`.

<!-- example: docs/examples/library/tactic_combinators.mojo -->

In `t.split().or_else(close_leaf).all_goals().repeat()`, each pass splits any
conjunction subgoal and closes leaf subgoals (`rfl` closes `x = x` and
`f(x) = f(x)`, while `or_else(t.assumption())` closes `P`). Repeating to a
fixed point discharges all three leaves atomically.

## Nested quantifiers with `fresh=True`

The same combinators compose with `intro_var`, `obtain`, and `cases`. Passing
`fresh=True` to `intro_var("x", fresh=True).repeat()` introduces arbitrarily
nested universal quantifiers as `x`, `x_1`, `x_2`, … without name clashes:

<!-- example: docs/examples/library/quantifier_tactics.mojo -->

## Exercise

In `tactic_combinators`, replace `t.split().or_else(close_leaf).all_goals()`
with `t.split().all_goals().repeat()` followed by `.then(close_leaf.all_goals())`.
Why does it stop early on `(x = x) ∧ (P ∧ f(x) = f(x))`?

<details markdown="1">
<summary>Answer</summary>

After the first split, the left subgoal `x = x` is not a conjunction while the
right subgoal `P ∧ f(x) = f(x)` is. On the second pass, `t.split().all_goals()`
fails on `x = x`, terminating the loop before splitting the right branch.
`t.split().or_else(close_leaf)` (or `t.split().or_else(t.skip())`) handles
non-conjunction leaves inside `all_goals()`.

</details>

**Next:** [2.6 Checked term transformations](term-transformations.md).
