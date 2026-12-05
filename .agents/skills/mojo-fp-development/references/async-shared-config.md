# Share immutable configuration without cloning its payload

Use this recipe when many independent operations need one substantial read-only
table. For a few scalar settings, the [service snapshot](async-programming.md#replace-a-borrowed-service-callback-with-an-owned-operation)
is sufficient. Share large configuration by an immutable owning handle.

## Ownership

```mermaid
flowchart LR
    T[One immutable table allocation] --- A[Job A: shared owner]
    T --- B[Job B: shared owner]
    IA[Owned indices A] --> A
    IB[Owned indices B] --> B
    A --> RA[Result A: owner plus indices]
    B --> RB[Result B: owner plus indices]
```

## Adapt the implementation

Start with [async_shared_config.mojo](../examples/async_shared_config.mojo).
`Snapshot = Node[Configuration]` stores one `Table` constructor containing a
moved `List[Int]`. A Node copy shares the allocation with a reference-count
operation; it does not clone the List. `Node.get[0]()` lends the stored table
immutably. Index zero is appropriate here because Configuration has exactly one
constructor; choose an appropriate checked dispatch if the representation changes.

Each `Select` owns its indices and a Snapshot handle. It validates at most 64
indices inside its delayed callback, then moves both into `Selection`. Larger
requests need batching or the [chunked-work recipe](async-chunked-work.md).

`Selection` retains the snapshot and indices, not a self-referential view. Its
`at` method borrows the owner only during the call and returns a scalar. Thus a
result can outlive the builder without outliving its backing storage. If callers
need an owning materialized subset instead, copy only that subset deliberately;
retaining a tiny selection otherwise keeps the entire snapshot alive.

Publish a new Snapshot to change configuration; existing operations retain their
old version. This example stores only integer data. A Node containing a mutable
handle would not make that handle deeply immutable. Audit its reachable state
before worker transfer as required by the [effects contract](effects-concurrency.md).

## Checks in the example

Both runtime profiles exercise two jobs sharing a 4096-element table. Tests check
result values after the builder is gone, identical table storage addresses, and
the unchanged address of each separately owned index buffer. Empty selections,
invalid indices and the per-job size limit are checked. These observations prove
the illustrated storage reuse, not zero allocation or performance scaling.

## Common incorrect version

Copying the table's List per job defeats sharing. Sharing a mutable `ArcPointer`
and promising not to write through it leaves a different API contract.
[mutate_shared_config.mojo](../examples/compile_fail/mutate_shared_config.mojo)
checks that the supported Node accessor rejects mutation. Returning only a raw
pointer or Span while dropping the final owning handle would lose the lifetime
guarantee; retain an owner or materialize the necessary result.
