# 5.6 Snapshot publication, replacement, and provenance auditing

[Tutorial sequence](index.md) · Previous: [5.5 Evolve a library and external claims](evolving-libraries.md)

**Goal:** publish an entire sealed snapshot with `add_snapshot`, query
`categories()`, `dependents()`, and statement identities, upgrade a theorem in
place with `replace()`, and audit dependencies, class-instance reliance, and
attached external claims.

Complete the [Store setup from Lesson 5.4](saving-libraries.md#enable-store)
first.

## Library lifecycle operations

| Operation | Role |
|---|---|
| `change.add_snapshot(snapshot, source, budget)` | Publishes all checked declarations and theorems from a sealed `Session` snapshot in one atomic version. |
| `lib.categories()` / `lib.find("judgment.stmt." + sid)` | Lists top-level name prefixes or looks up a theorem by canonical statement identity `sid`. |
| `lib.dependents(name)` | Lists published theorems citing `name`. |
| `change.replace(name, export)` | Replaces a theorem's stored proof and publishes a rechecked version. |

## Deep provenance auditing on `Fact` and `Step`

Beyond `axioms()` and `admissions()`, `Fact` and `Step` expose finer provenance
queries:

- `fact.dependencies()`: full dependency entries underlying the theorem.
- `fact.trusted_class_layer()`: whether the theorem rests on a statement-only
  imported class layer rather than rechecked proofs.
- `step.depends_on_instance_of(type_constructor)`: whether a derivation relied
  on a type-class instance for `type_constructor`.
- `session.register_claim(frame, prop, query, decider, version)`: attaches
  external solver provenance to an assumption frame, exposed via `step.claims()`.

<!-- example: docs/examples/store/advanced_store_audit.mojo -->

Because theorems loaded via `reopened.snapshot(budget)` are rechecked from
their proof rows by `judgment_core`, `recovered.trusted_class_layer()` is
`False` and `recovered.axioms()` is empty.

## Exercise

In `advanced_store_audit`, call `current.change().withdraw("basics.truth_refl")`
immediately after checking `len(deps) == 1`. What error is raised?

<details markdown="1">
<summary>Answer</summary>

`StoreErrorKind.LIBRARY`, because `derived.truth_pair` cites
`basics.truth_refl` (as returned by `current.dependents("basics.truth_refl")`).
Withdraw dependents first, or use `replace(...)` to update in place.

</details>

**Next:** [5.7 Exchange proofs with OpenTheory](opentheory.md).
