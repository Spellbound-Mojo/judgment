# 5.5 Evolve a library and track external claims

[Tutorial sequence](index.md) · Previous: [5.4 Save and reopen a binary library](saving-libraries.md)

**Goal:** evolve a binary proof library across multiple versions, observe
dependency-checked withdrawals, resolve concurrent-writer conflicts with
`rebase()`, and attach external solver claim provenance to checked theorems.

Complete the [Store setup from Lesson 5.4](saving-libraries.md#enable-store)
first.

## Versioned edits, dependency protection, and optimistic concurrency

`Library.change()` enforces three invariants on library evolution:

1. **Atomic versions:** `change.publish()` writes a complete new version and
   advances `CURRENT` atomically; prior versions remain addressable by
   `Identity`.
2. **Referential integrity:** `change.withdraw(key)` succeeds only when no
   theorem in the version cites `key`; otherwise it raises
   `StoreErrorKind.LIBRARY`.
3. **Optimistic concurrency:** if another writer advances `CURRENT` before
   `publish()`, `publish()` raises `StoreErrorKind.CONFLICT`. Calling
   `change.rebase()` updates the pending change onto the latest version so
   `publish()` can be retried.

<!-- example: docs/examples/store/change_library.mojo -->

To replace an existing theorem in place, use `change.replace(name, export)`.
Query `lib.dependents(key)` to inspect dependents before withdrawing an entry.
See [changing a library](../store/guides/changing.md) for the full contract.

## External solver claims and provenance

When an external solver or decision procedure supplies a side condition, you
can record provenance metadata while keeping every theorem checked through
`judgment_core`.

In direct-package Mojo, `judgment_shell` provides `ClaimTable`, `assume_claim`,
`export_claims`, and `label`:

- `assume_claim(s, claims, frame, prop, query, decider, version, budget)`
  attaches structured provenance (`query`, `decider`, `version`) to a local
  assumption.
- `export_claims` discharges the assumption into a guarded implication whose
  `label` retains the claim metadata.
- Publishing that guarded theorem to a `Library` and rechecking it in a fresh
  session checks the guarded implication itself; a plain citation in the fresh
  session carries `EvidenceLevel.CHECKED`.

<!-- example: docs/examples/store/records_and_claims.mojo -->

External claims never bypass kernel checking: they remain explicit in guards
and evidence labels until discharged by a proof.

## Exercise

In `change_library`, remove `second.rebase()` before the final
`second.publish()`. What happens?

<details markdown="1">
<summary>Answer</summary>

`second.publish()` raises `StoreErrorKind.CONFLICT` again because the pending
change still targets the superseded base version.

</details>

**Next:** [5.6 Snapshot publication, replacement, and provenance auditing](advanced-store-audit.md).
