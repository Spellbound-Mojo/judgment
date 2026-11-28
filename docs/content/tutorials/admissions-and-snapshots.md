# 2.7 Admissions, transactions, and sealed theories

[Tutorial sequence](index.md) · Previous: [2.6 Checked term transformations](term-transformations.md)

**Goal:** distinguish deferred obligations (`sorry()`) from recorded admissions
(`admit(...)`), and seal a checked session theory into an immutable `Snapshot`
for reuse in fresh sessions.

## `sorry()` vs. `admit(...)`

| Operation | Allows `proof.finish()`? | Recorded in `theorem.admissions()`? | Intended use |
|---|---|---|---|
| `proof.sorry()` | No (blocks completion until resumed and proved). | No | Deferring a subgoal while working on another branch. |
| `proof.admit(label, reason)` | Yes (closes the goal as an admitted obligation). | Yes (label, statement, and reason) | Prototyping downstream proofs while keeping an auditable list of unproved obligations. |

<!-- example: docs/examples/library/explicit_admission.mojo -->

`theorem.format(details=True)` marks admitted theorems `[admitted]` with their
label, statement, and reason. Every downstream theorem citing `conditional`
inherits that admission in its dependency closure.

## Sealing a theory (`Snapshot`)

Calling `base.seal()` closes the authoring session and produces an immutable,
kernel-checked `Snapshot` of its declarations and proved theorems. Fresh
sessions opened via `Session.open(snapshot)` import declarations selectively
with `import_type`, `import_symbol`, and `import_fact`:

<!-- example: docs/examples/library/imported_theory.mojo -->

- **Provenance across snapshots:** `one_ne_zero` records `succ_ne_zero` in
  `result.axioms()`, even though that axiom was declared in `base`.
- **Shared DAG storage:** sessions opened over `snapshot` share its verified
  DAG prefix without copying or re-checking those rows.

For isolating speculative work inside a live session before sealing, see
[Lesson 5.1: Transactions, snapshots, and forks](scoped-work.md).

## Exercise

In `explicit_admission`, omit `proof.resume()` before `proof.admit(...)`. Does
`admit` accept a deferred goal?

<details markdown="1">
<summary>Answer</summary>

No. `admit` requires an active goal; a goal deferred with `sorry()` must be
resumed first.

</details>

**Next:** [3.1 Instantiate polymorphic theorems](polymorphic-reuse.md).
