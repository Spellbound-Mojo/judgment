# 5.1 Scope work: transactions, snapshots, and forks

[Tutorial sequence](index.md) · Previous: [4.5 Natural numbers and primitive recursion](natural-numbers.md)

A session writes its rows into a `termbank.dag` workspace, which keeps
uncommitted rows apart from the checked ones. `Session` scopes speculative
work in three ways:

- **`Session.transaction()`** opens a nested scope. `commit(...)` keeps
  the scope's work and returns a `Retained` with replacement handles for
  the expressions, types, facts, steps, declarations, definitions, and
  subsets you name, in the order you name them. Every other handle made
  inside the scope is stale after the commit. `discard()` returns the
  session to its state when the scope opened, and every handle made inside
  is stale. Transactions close innermost first.
- **`Session.snapshot()`** records the session's current point as a
  `TheorySnapshot`; no transaction may be open. `Session.checkout(snapshot)`
  returns to that point and charges the work of restoring the session's
  tables; `Session.rollback(snapshot)` returns without the charge. Handles
  to rows made after the snapshot are then stale.
- **`Session.fork(work)`** makes an independent child session with its own
  allowance `work`. The parent pays for copying its tables, and
  `fork_cost()` reports that charge. Neither session sees the other's later
  rows, and each refuses the other's handles. `Session.merge(fork)` commits
  the fork's work into its parent and closes the fork. The parent must not
  have made a declaration or a variable since the fork.

A failed session operation is atomic in every scope: the session's rows and
registrations stay as they were. The work it spent stays spent.

## Choose a mechanism

| Mechanism | Scope | Use it for |
|---|---|---|
| `transaction()`, then `commit` or `discard` | A nested scope of one session | A candidate derivation, tactic attempt, or declaration that is either kept or leaves no trace |
| `snapshot()`, then `checkout` or `rollback` | A point in the session's history, outside every transaction | Returning to a known point after several exploratory steps |
| `fork(work)`, then `merge` or drop | An independent child session | Isolated or concurrent exploration, as [`judgment_search`](../reference/judgment_search.md) does |

The mechanisms combine with limits. `snapshot`, `checkout`, `fork`, and
`merge` need every transaction closed. A fork made after a snapshot
prevents a return to it: `checkout` and `rollback` then raise `SHAPE`.

Within one proof, `Proof.checkpoint()` and `Proof.restore(checkpoint)` save
and restore a draft's goals and selection; see
[retry a targeted rewrite](../library/guides/proof-authoring.md#retry-a-targeted-rewrite).
To keep a session's work for other sessions, `Session.seal()` closes the
session and returns a checked `Snapshot`, and `Session.open(snapshot)` starts
a new session over it
([work over a sealed snapshot](../library/guides/proof-authoring.md#work-over-a-sealed-snapshot)).
The [termbank API reference](../reference/termbank.md)
describes `Workspace` isolation of uncommitted rows, and the
[proof-authoring guide](../library/guides/proof-authoring.md) covers
scoped work and forks.

## Example

This program commits a transaction that proves a theorem, keeping its
proposition and fact. It checks that a handle made inside the committed
transaction and one made inside a discarded transaction are refused. Last,
it checks out the snapshot taken before either transaction, where the
theorem does not exist:

<!-- example: docs/examples/scoped_work.mojo -->

The handles that `commit` returns are the ones to keep using: `kept_fact`
proves `kept_term = kept_term`, while `old_fact`, made inside the
transaction, is refused with `KERNEL`. The theorem stays registered by
name, so `s.fact("candidate_refl")` finds it. `temporary`, made inside the
discarded transaction, is refused with `KERNEL`. After `checkout(base)`
returns the session to the first snapshot, looking up `candidate_refl`
raises `NO_MATCH`.

**Next:** [5.2 Work budgets, proof forks, and cancellation](budgets-and-forks.md).
