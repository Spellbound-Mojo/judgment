# 5.11 Check a proof against a promised conclusion

[Tutorial sequence](index.md) · Previous: [5.10 Check a symbolic transformation](certified-rewrite.md)

Every derivation in a `Session` is checked by `judgment_core`'s stateless
checker over proof-DAG rows stored in `termbank.dag`. A theorem declaration
checks not only that each inference step is valid, but also that the finished
derivation proves the exact conclusion requested.

This example derives `True ∧ True` by sharing one proof of `True` for both
conjuncts, registers it as a theorem, and then submits the same derivation for
the wrong goal `False` to verify that the mismatch is rejected.

<!-- example: docs/examples/checking_proofs.mojo -->

## Build and share derivation steps

`s.truth(root)` builds a checked `Step` for `True` in the base frame `root`.
Passing `leaf` twice to `s.and_intro(leaf, leaf)` shares the same underlying
proof-DAG row in `termbank.dag` rather than duplicating the subproof.

Inspecting `both.statement()` and `both.hypotheses()` shows that `both`
proves `True ∧ True` with no remaining local hypotheses.

## Check the result you meant to request

`s.theorem("both_true", expected)` opens a `Proof` goal for `expected`, and
`proof.exact(both)` discharges that goal only if `both` matches the promised
conclusion. `proof.finish()` registers the closed theorem as a `Fact` whose
axiom dependencies can be inspected via `checked.axioms()`.

A valid proof of some other proposition never satisfies a request for a
different target. When `wrong.exact(both)` submits the proof of `True ∧ True`
for the goal `False`, the session rejects the mismatch with `LibErrorKind.KERNEL`
or `LibErrorKind.SHAPE`.

For speculative proof search or branching over large search spaces, combine
step construction with [scoped work](scoped-work.md) (`Session.transaction()`,
`Session.snapshot()`, and `Session.fork()`). Persistent interchange belongs
to the optional [`judgment_store`](../store/guides/index.md).

**Next:** [5.12 Manage memory limits, spill storage, and `judgment_mathlib`](scale-and-mathlib.md).
