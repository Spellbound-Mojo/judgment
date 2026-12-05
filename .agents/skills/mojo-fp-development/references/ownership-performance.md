# Ownership, immutability and data movement

For every significant value, know its owner, aliases, representation and next
consumer. Optimize the entire path through the library, not only its arithmetic.

## Choose the ownership operation

| Need | Preferred approach | Review obligation |
|---|---|---|
| Read while the owner stays alive | Immutable borrow or origin-preserving view | No escape beyond the owner; no conflicting mutation |
| Hand a value to its next sole consumer | Ownership transfer | Consume it once and preserve error-path disposal |
| Publish one value to several consumers | A supported immutable shared representation | Audit nested handles, reclamation and any reference-count costs |
| Build or update a private buffer | Exclusive local mutation | Do not expose mutable aliases across the operation |
| Keep an independent value | An explicit copy with the required semantics | Establish why sharing or borrowing is insufficient and what the copy costs |

Immutability is a contract about observable state. Mojo's `var` syntax does not
imply that a public value must be mutable. Conversely, an immutable borrow of a
handle does not establish immutability of the foreign object behind it.

Prefer move-only ownership for request data, buffers, closures and one-shot work.
Require `Copyable` only when an operation semantically needs copies. A copy of an
`ArcPointer` shares its target; apply the [worker-safety rules](effects-concurrency.md)
before sharing it across threads.
Use a supported immutable handle such as `Indirect` or `Node` where its actual
contract fits. Do not add a shared heap allocation to a small inline value merely
because the design is functional.

Keep borrowed spans, pointers and callback views tied to their source origins.
Never erase origins, construct pointers from addresses or add unchecked casts to
silence a borrowing or transfer error. Narrow FFI adapters must state and test
any invariant the compiler cannot express. If a compiler normalization workaround
is necessary, establish exact type equality and isolate and document the gap;
it must not invent origin or thread-safety evidence.

## Remove needless movement

At each stage boundary, ask whether the consumer can use the existing allocation
or representation. Review:

- full-state snapshots, repeated `List`/`Dict` copies, and serialization solely to
  cross an internal function boundary;
- copying a source to obtain ownership when the caller can transfer it;
- repeatedly materializing lazy pipelines, rebuilding normalized data, or
  gathering and scattering the same fields;
- callbacks copied per element, copied captured state, and implicit copies of
  large aggregates;
- front removal from arrays, prefix compaction, repeated allocation, poor
  locality, and unnecessary host/device transfers;
- recomputation of identities, metadata or costs that remain valid unchanged.

Use views, streaming, consuming folds, capacity reservation, appropriate queues,
chunking and representation-preserving composition where they improve the actual
path. Avoid allocating an intermediate collection when the next stage only needs
a reduction. Retain a snapshot or materialize a sequence when its semantics need
isolation, reuse, indexing, a stable view or a different layout; explain the cost.

Choose `Choice` for suitable inline alternatives and `Node` for supported shared
inductive structure. Node sharing avoids deep copies but still has allocation and
reference-count costs. Sharing can also retain more memory than a small deliberate
copy. A copy of a handle and a copy of its payload are different operations.

Use the [callback guide](callback-selection.md) to choose receiver access and
capture storage. Consuming an iterator does not itself mean consuming the
collection it borrows. State what is borrowed, consumed and destroyed for both
callbacks and their payloads.

## Measure the actual costs

Follow the [chaining rules](guardrails-chaining.md) for composition. Fluent syntax
does not imply lazy evaluation, fusion or allocation-free execution.

Keep temporary mutation within an owned transition or builder and publish the
finished value. `State` can transfer owned storage through transitions without
cloning it. Persistent updates are useful when history or sharing requires them;
functional programming does not require copying an entire collection per update.

Measure claims using representative workloads and the selected optimized compiler.
Record allocations, bytes copied or transferred, peak retained memory, throughput,
latency and compile-time/code-size costs where relevant. Compare against a simple
baseline; do not claim zero overhead from abstraction choice alone. Test buffer
identity or copy/destructor counts when those are contractual properties, and use
benchmarks for broader performance claims.

The [move-only pipeline example](../examples/owned_pipeline.mojo) checks that two
transformations retain a buffer allocation. This is one ownership guarantee, not
a general claim that all pipelines allocate nothing. The
[State example](../examples/state_and_iteration.mojo) checks a move-only update
and a borrowed projection using the same allocation. Upstream
[ownership contracts](https://github.com/Spellbound-Mojo/fp_mojo/blob/7d9465af1b4df96a4a3244c955605d01a63a7de5/docs/content/start/ownership.md)
explain the relevant callback and payload distinctions.
