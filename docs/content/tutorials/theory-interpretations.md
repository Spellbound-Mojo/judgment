# 5.9 Transport theorems between theories with interpretations

[Tutorial sequence](index.md) · Previous: [5.8 Verify an exported proof in Isabelle/HOL](verify-in-isabelle.md)

**Goal:** translate types and terms across two sessions sharing a base snapshot
(`TypeImage`, `transport_type`, `transport_term`, `prepare_interpretation`),
replay a checked derivation from an abstract theory into a concrete theory with
`reuse` to discharge source axioms, and verify atomic refusal when a proof
obligation is omitted.

Complete the [Store setup from Lesson 5.4](saving-libraries.md#enable-store)
(`libjudgment_store.so` on Linux, `libjudgment_store.dylib` on macOS).

## Checked theory interpretations

Suppose an abstract theory declares an unspecified carrier `Carrier` and an
involution `op : Carrier → Carrier` with axiom `∀ x, op(op(x)) = x`, and proves
a collection of theorems over it. Given a concrete carrier `Concrete` whose
operation (`λ y, y`) satisfies that law as a proved theorem (with zero axioms),
a checked theory interpretation ([theory interpretations](../store/theory/interpretations.md)):

1. maps every non-base source type constructor via
   `TypeImage(constructor, parameters, body)` and every non-base source
   constant via `(source_const, target_expr)`;
2. verifies that every source axiom and defining equation is matched by a
   checked target `Fact` proving its translated statement; and
3. replays the source theorem's derivation through `judgment_core` in the
   target session and publishes the resulting target `Fact`.

Because every replayed inference is checked in `target`, any source axiom
discharged by a proved target theorem disappears from the transported theorem's
`axioms()`.

## Syntax transport vs. checked proof replay

| Operation | Role | Establishes proof authority? |
|---|---|---|
| `transport_type` | Translates a `TypeExpr` across sessions using `TypeImage` templates | No |
| `transport_term` / `transport_scoped_term` | Translates closed or frame-scoped syntax across sessions | No |
| `prepare_interpretation` | Validates the type, constant, and literal mapping once inside paired transactions (`PreparedInterpretation.type_`, `.term`, `.scoped_term`) | No |
| `reuse` | Validates the full source signature, replays a theorem's proof DAG in `target`, and registers the checked target `Fact` | Yes (checked by `judgment_core`) |

<!-- example: docs/examples/store/theory_interpretation.mojo -->

## Soundness invariants

- **Shared base snapshot:** both `source` and `target` must descend from the
  same authenticated `base` snapshot. Base declarations (`Prop`, `=`, logical
  connectives) map identically; every declaration introduced after `base` in
  `source` must be mapped explicitly.
- **Whole-signature completeness:** `reuse` checks every non-base declaration
  and obligation in the source signature, even if the transported theorem does
  not cite every axiom. Omitting the proof image for `invol` fails immediately
  with `NO_MATCH`.
- **Paired transactions (`prepare_interpretation`):** a
  `PreparedInterpretation` reuses its validated declaration table and type memo
  while both endpoint transactions remain open. Discard the source readback
  transaction (`stx.discard()`) before committing the target transaction
  (`ttx.commit(...)`), retaining required handles.
- **Same-session interpretations:** `source` and `target` may be the same
  `Session` (instantiating an abstract sub-theory inside one workspace); one
  transaction then covers both sides.

## Exercise

In `theory_interpretation`, replace `[(invol, target_invol)]` with a target
fact proving `True = True` instead of `∀ y, id(id(y)) = y`. What happens?

<details markdown="1">
<summary>Answer</summary>

`reuse` translates `invol`'s statement under the type and constant maps, rejects
the mismatch, and rolls back the target transaction without publishing
`concrete.quad_id`.

</details>

**Next:** [5.10 Check a symbolic transformation](certified-rewrite.md), or see
the [Interpretations API reference](../store/reference/judgment_store.md#interpretations).
