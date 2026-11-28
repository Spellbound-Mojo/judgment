# 2.6 Checked term transformations

[Tutorial sequence](index.md) · Previous: [2.5 Tactic combinators and deferred rewrites](tactic-combinators.md)

**Goal:** rewrite symbolic expressions directly via `Session.transform` and
`Proof.transform` without pre-stating a target equation, retrieving both the
transformed term (`output()`) and its checked equality proof (`evidence()`).

Proving `s.theorem(name, lhs == rhs)` requires knowing `rhs` in advance. For
simplifiers, normalizers, or compiler passes, you typically start from an input
term `e`, apply a sequence of definitions and rewrite laws, and obtain whatever
normal form results together with a checked proof of `input = output`.

## Session-level and proof-level transformations

`s.transform(expr)` (session scope) and `proof.transform(expr)` (active proof
scope, with access to local variables and hypotheses) return a `Transformation`:

| Method | Role |
|---|---|
| `tr.focus()` / `tr.at(subexpr)` | Select the current term or a subexpression within it. |
| `.unfold(def)` / `.rw(law)` / `.change(...)` | Apply a checked step, advancing `tr.output()`. |
| `tr.input()` / `tr.output()` | Return the initial and current expressions. |
| `tr.evidence()` | Return a checked `Step` proving `tr.input() = tr.output()`. |

<!-- example: docs/examples/library/term_transformations.mojo -->

1. **Session scope (`s.transform`):** unfolds `twice(a)` to `f(f(a))` and
   rewrites by `f_idem` to `f(a)`, yielding checked evidence for
   `twice(a) = f(a)` without pre-stating `f(a)`.
2. **Proof scope (`proof.transform`):** starts from `twice(a)` under local
   hypothesis `ab : a = b`, combines unfolding, law rewriting, and
   `ptr.at(a).rw(ab)` to reach `f(b)`, and passes `ptr.evidence()` directly to
   `proof.exact(...)`.

Axioms used during the transformation (here `f_idem`) propagate into the final
theorem's dependency closure.

## Exercise

In `term_transformations`, apply `ptr.at(a).rw(ab)` before `unfold(twice)` and
`rw(f_idem)`. Does the transformation still establish `twice(a) = f(b)`?

<details markdown="1">
<summary>Answer</summary>

Yes. Rewriting `a` first turns `twice(a)` into `twice(b)`, `unfold(twice)`
produces `f(f(b))`, and `rw(f_idem)` produces `f(b)`, yielding the same checked
equality `twice(a) = f(b)`.

</details>

**Next:** [2.7 Admissions, transactions, and sealed theories](admissions-and-snapshots.md).
