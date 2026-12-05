# Repair a compiler error without weakening the contract

## Follow this order

1. Read the first diagnostic at your call site and the nearby constraint notes.
   Later errors may be consequences. Confirm the compiler and dependency pin.
2. Name the input type, callback argument/result/error types, receiver mode,
   ownership transfer and captured origins. Use the matching row below.
3. Reduce to one call and one named callback. Compare it with the valid example
   at the same revision. Inspect the public signature if a constraint still fails.
4. Make the smallest change that preserves the intended contract. Compile the
   valid call, then check the relevant failure/ownership behavior.
5. Restore surrounding composition incrementally. If a valid public use still
   fails, retain a small reproducer and document the compiler/API limitation.

Do not add `.copy()`, `Copyable`, `ThreadTransferable`, a pointer cast, a catch-all
match or private imports merely to make an error disappear.

## Common diagnostics and concrete repairs

These diagnostic fragments are qualified by the local rejection fixtures. Wording
can change with the toolchain; match the violated contract, not only the text.

| Diagnostic / situation | Repair | Valid example and rejected counterpart |
|---|---|---|
| Constructor has no clause that cannot decline | Add the missing unguarded case. A guard alone does not establish coverage. | [Exhaustive clauses](../examples/types_and_traversal.mojo), [missing case](../examples/compile_fail/missing_case.mojo) |
| `Batch` does not conform to `Copyable` | Borrow for reading or consume with `^` when ownership transfers. Change the API's unnecessary copy constraint if you own it. | [Move-only pipeline](../examples/owned_pipeline.mojo), [forbidden copy](../examples/compile_fail/copy_owned.mojo) |
| Aliasing values passed mutably to two callbacks | Give callbacks disjoint mutable state, shorten the borrow, or use an appropriate synchronized owner. Sequential intent does not erase stored aliases. | [Separate counters](../examples/synchronous_effects.mojo), [aliased captures](../examples/compile_fail/aliased_captures.mojo) |
| Async IO rejects a local capturing closure or captured `self` | Move the required data into an owned callable struct. Snapshot only necessary configuration; keep scoped borrows in synchronous code when they cannot safely transfer. | [`OwnedSum`](../examples/callback_selection.mojo) and [service rewrite](../examples/async_service.mojo); [async closure](../examples/compile_fail/async_closure.mojo), [captured self](../examples/compile_fail/async_self_capture.mojo) |
| `mut_ref` requires a repeatable library callable | Use a repeatable mutable protocol for repeated calls. Pass a one-shot owner directly to an operation that invokes it once. | [`Count` and `OwnedSum`](../examples/callback_selection.mojo), [one-shot borrow](../examples/compile_fail/once_as_repeatable.mojo) |
| Literal pipeline `.map` expects `Array` instead of an element such as `Int` | Select the carrier explicitly, for example `pipeline[List[Int]]([1, 2])`, or bind a typed local first. The bare literal inferred a scalar array, not a List traversal. | [Typed literal](../examples/callback_selection.mojo), [inferred literal](../examples/compile_fail/inferred_literal.mojo) |
| Mutating method on an rvalue, such as generic Optional `.take()` | Bind the temporary to a `var`, then consume it. A chain may need a named mutable receiver; no copy is required. | [`value` helper](../examples/async_queue.mojo), [mutating temporary](../examples/compile_fail/mutating_temporary.mojo) |
| Linear value abandoned when an error is thrown | Record observations without throwing, finish/drain and consume the owner, then assert. General code needs cleanup on every exit path. Do not add `Deinitable` to suppress the obligation. | [Controller lifecycle](../examples/async_queue.mojo), [abandoned controller](../examples/compile_fail/abandoned_control.mojo) |
| Value is not thread-transferable | Move exclusive data, share immutable data safely, use a coordination primitive, or confine the operation to its owning thread. Audit reachable state and destructors. | [Synchronized captures](../examples/structured_concurrency.mojo), [mutable shared target](../examples/compile_fail/shared_mutable.mojo) |
| Fresh scoped origin `p` cannot convert to stored origin `o` | Retain a cursor or owned state, then borrow the resource afresh on the next poll. Do not store its loan or cast its origin. | [Scoped scan](../examples/async_scoped_resource.mojo), [retained loan](../examples/compile_fail/retain_scoped_loan.mojo) |
| Expression must be mutable when writing through an immutable snapshot | Update exclusively owned working data, or construct a new immutable snapshot. Preserve the shared owner's read-only interface. | [Shared configuration](../examples/async_shared_config.mojo), [forbidden mutation](../examples/compile_fail/mutate_shared_config.mojo) |

## When a generic constraint is the only clue

For a rejected callback, compare these independently:

- **Payload:** borrowing versus consuming, and the exact `Arg` or `Payload` type.
- **Result:** a plain value for `map`, the required container for `flat_map`, or
  the correct synchronous/async IO family for a deferred resource body.
- **Native error:** the callback's `raises E`, which is separate from a stored
  `Result` error. Preserve or deliberately adapt it at a boundary.
- **Receiver:** shared, mutable/repeatable or one-shot; a wrapper cannot add a
  capability the underlying callback lacks.
- **Lifetime:** the source of every captured view must survive the operation.
  An owned wrapper around a borrowed pointer does not extend that lifetime.

Use [callback selection](callback-selection.md) for forms and
[primitive recipes](primitive-selection.md) for execution families and terminals.
For a borrowed value that escapes, shorten its scope or return genuinely owned
data; do not fabricate an origin. That general diagnosis is not a claim that the
catalog tests every possible borrow-escape diagnostic.
