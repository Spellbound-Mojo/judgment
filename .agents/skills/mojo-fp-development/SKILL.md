---
name: mojo-fp-development
description: >-
  Design, implement, and review Mojo libraries using functional programming and
  fp_mojo nightly. Use for new APIs, data models, algorithms, state transitions,
  effect boundaries, resource lifecycles, concurrent work, and performance or
  ownership reviews. Provides concrete primitive-selection rules and worked
  examples. Emphasizes invariants enforced by construction, exhaustive
  matching, finite structural traversal, immutable sharing, ownership transfer,
  minimal copying and data movement, Result-based guardrails, readable method
  chaining, and bounded structured concurrency.
---

# Functional development of Mojo libraries

Use this workflow for Mojo library changes. Apply `mojo-syntax` alongside it and
check the project's compiler and `fp_mojo` nightly revision before adapting code.

## Choose a primitive

Choose for each part of the task; the choices can combine. Open the matching
[recipe](references/primitive-selection.md), then its complete executable example.

| If you need to… | Use | First action |
|---|---|---|
| Calculate from inputs without external effects | Ordinary `def` | Borrow to read; consume to update private storage. |
| Reject invalid input or a domain operation | `Result[T, E]` | Return typed `Err`; chain `ensure`, `flat_map` and `map`. |
| Compose pure updates to the same owned state | `State[S]` | Use `modify` for updates and `inspect` for borrowed projections. |
| Sequence external reads, writes or other effects | `IO` | Put the effect inside a callback; choose synchronous or asynchronous execution. |
| Acquire something that must be released | Resource scope | Pair acquisition with release before exposing it to the body. |
| Process a sequence in one pass | Lazy iteration | Start with `iterated`; finish with a fold or search unless a collection is needed. |
| Run independent jobs concurrently | Bounded concurrent traversal | Return async IO from each job; choose an explicit `par_traverse_n` limit. |

## Implement in this order

1. Identify the changed invariant, input owners, possible failures and external
   effects. Keep the explanation proportional to the change.
2. Read the relevant contract below. Adapt the example's named callbacks and
   composition, keeping test assertions and fault-injection helpers in tests.
3. Prefer method chains for linear steps. Use named intermediate values at
   branches, resource boundaries and costly conversions. Preserve existing API
   behavior unless changing it is part of the task.
4. Reuse public primitives. Do not import private implementation modules or add
   a duplicate scheduler, traversal or cleanup path. Remove superseded code.
5. Run the relevant checks in [verification](references/verification.md). Report
   the compiler/revision, observed results and any unverified guarantees.

Resolve routine choices within the authorized task. Record a justified exception
beside the affected contract, with its cost and validation; do not silence a
borrow, ownership or transfer diagnostic with an unchecked escape.

## Read the contract that applies

These pages own the detailed rules. Read the rows relevant to the change rather
than copying their rules into another checklist or implementation guide.

| Change | Contract |
|---|---|
| New data type, validated value, closed match or recursive structure | [Type design](references/type-design.md) |
| Guards, error mapping/recovery or a method chain | [Result and chaining](references/guardrails-chaining.md) |
| Buffers, views, callbacks, sharing or performance claims | [Ownership and data movement](references/ownership-performance.md) |
| IO, resources, cancellation, worker captures or races | [Effects and concurrency](references/effects-concurrency.md) |
| Designing an async API, stateless service or per-operation state | [Practical async programming](references/async-programming.md) |
| Callback captures, receiver modes or repeatability | [Callback selection](references/callback-selection.md) |
| Bounded queues, race policy, timeouts or blocked cancellation | [Concurrency recipes](references/concurrency-recipes.md) |
| Compiler rejects ownership, a callback or type inference | [Compiler-error repair](references/compiler-repair.md) |
| Toolchain upgrade, tests, review or repository adoption | [Verification](references/verification.md) |

The [example catalog](examples/README.md) records coverage, limits, the tested
baseline and the command to run the examples. Passing examples do not establish
purity, termination, thread safety or performance for an arbitrary library.
