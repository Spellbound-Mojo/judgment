# Make long CPU work cooperative

Use this recipe when a native loop could occupy a worker too long. Keep the
calculation in bounded native chunks and put scheduling/cancellation checkpoints
between chunks. A bound in elements is not a wall-clock latency guarantee.

## Ownership

```mermaid
flowchart LR
    W[Owned buffer and cursor] --> Y[cede]
    Y --> C[Process one bounded chunk]
    C -->|Continue: move state| Y
    C -->|Break: move state| R[Owned result]
```

## Adapt the implementation

Start with [async_chunked_work.mojo](../examples/async_chunked_work.mojo).
`compute` creates a `Work` value with one moved buffer and a zero cursor.
`tail_rec_m[Async[Int]]` repeatedly invokes `NextChunk`, which returns IO that
cedes before running one chunk. The pure `advance` function updates at most 64
elements in the exclusively owned buffer. The cursor advances toward its length.

`Chunk` returns `Continue(work^)` or `Break(work^)` through `ControlFlow`; neither
branch copies the buffer. Recursion belongs to the library interpreter, so the
number of chunks does not grow the native call stack. Keep `Work` internal to
the operation and establish its cursor bounds at the entry point.

Choose chunk size from measured responsiveness and throughput. A large chunk
delays cancellation; extremely small chunks can spend more time scheduling than
computing. If work can fail after partial updates, choose explicitly whether the
error must own the partially processed buffer. The example's normalization cannot
fail; it does not silently roll back mutation on cancellation.

The atomic progress counter and finalization counter are test instrumentation.
They are separate from the pure calculation. For production telemetry, give
observations an explicit effect/coordination contract.

## Checks in the example

Current-thread and two-worker runs cover lengths 0, 1, 63, 64, 65 and 4097,
expected values, chunk counts and preserved buffer storage. A deterministic test
sets the transition budget to one, observes one chunk, cancels, and verifies that
no second chunk executes and the finalizer runs once. This small budget is a test
control, not a recommended production setting. Worker timing and arbitrary
cancellation interleavings require separate qualification.

## Common incorrect version

Wrapping the whole loop in `IO.delay` still runs that callback to completion.
Putting `cede` after that loop cannot make its middle cancelable. Constructing
all recursive steps eagerly also defeats lazy execution. Transfer one progress
value through `tail_rec_m` or deferred steps, and keep each callback bounded.
