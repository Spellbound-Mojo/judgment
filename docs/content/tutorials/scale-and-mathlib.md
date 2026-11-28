# 5.12 Manage memory limits, spill storage, and `judgment_mathlib`

[Tutorial sequence](index.md) · Previous: [5.11 Check a promised conclusion](checking-proofs.md)

**Goal:** cap a session's workspace memory and recover from `LIMIT`, spill
verified DAG pages to disk, and open or recheck the external Isabelle/HOL
`judgment_mathlib` library.

## Workspace memory caps and out-of-core spill

| Control | Scope | Use |
|---|---|---|
| `set_memory_limit(bytes)` / `memory_used()` / `memory_limit()` | Caps live workspace chunk storage. Raising the cap allows retrying a refused operation. | Bounding speculative search, untrusted inputs, or per-request work. |
| `set_spill_directory(dir)` + `seal()` + `Session.open(snapshot)` + `spill()` | Evicts complete, verified DAG chunks and index runs in the shared snapshot bank to a private spill file while keeping them readable. | Handling verified libraries or derivations exceeding available RAM. |

<!-- example: docs/examples/library/memory_and_spill.mojo -->

Operational semantics:

- **Atomic refusal:** hitting `set_memory_limit` raises `LIMIT` without
  invalidating prior handles (such as `c`); raising the cap allows retrying the
  same declaration.
- **Deferred spill file:** `set_spill_directory(dir)` creates no file until
  `spill()` evicts verified chunks. The file is private and removed when the
  last bank owner is released.
- **Workspace vs. process RSS:** `set_memory_limit` accounts for workspace
  chunk storage, excluding the shared snapshot bank's 64 MiB spill cache and
  allocator overhead. Pass `UInt64.MAX` (Mojo) or `2**64 - 1` (Python) to uncap.
  Configure limits and spill directories outside open transactions and with no
  active child forks.

## Opening and rechecking `judgment_mathlib`

`Scalar`'s HOL model and analytic theorems build on
[`judgment_mathlib`](../judgment_mathlib/index.md), a 591 MiB format-2.2 binary
proof-DAG library containing 3,070 named theorems exported from Isabelle2025-2
(`HOL`, `HOL-Library`, `HOL-Analysis`, `HOL-Computational_Algebra`) with their
complete proof closure.

Fetch the pinned external library:

```sh
pixi run fetch-judgment-mathlib
```

Open it through `judgment_store`'s `Library` in either of the two modes from
[Lesson 5.4](saving-libraries.md):

```text
var library = Library.open(path, Optional(Identity.from_hex(VERSION)))

# Statement-only import over the Isabelle profile (records imported provenance):
var fast = Session.open(library.profile_snapshot(budget))
var facts = fast.import_theorems[Library](library, names)

# Parallel full recheck of all 118 partitions through judgment_core:
var checked = Session.open(library.snapshot(budget, workers))
```

- **Statement import** loads the signature closure and records Isabelle
  provenance explicitly in dependency audits.
- **Full snapshot (`library.snapshot(budget, workers)`)** rechecks every proof
  row in parallel through `judgment_core`, yielding rechecked theorems with no
  imported assumptions.

## Exercise

In `memory_and_spill`, call `s.set_memory_limit(used - 1)` immediately after
reading `used = s.memory_used()`. What happens?

<details markdown="1">
<summary>Answer</summary>

The call fails with `LIMIT` and leaves `s.memory_limit()` unchanged; the cap
cannot be set below bytes already allocated to the live workspace.

</details>

---

Further references: [Writing proofs](../library/guides/proof-authoring.md),
[Scalar workflows](../guides/scalar-workflows.md),
[Proof libraries & OpenTheory](../store/guides/index.md), and
[Using the API](../guides/api.md).
