# Build async programs from stateless services and owned operations

Use `fp.effects.async_runtime` when work must suspend, coordinate independent
jobs, race, time out or own background activity. Use ordinary Mojo functions for
pure calculations and synchronous IO for synchronous effects with scoped borrows.
These are library programs built with ordinary `def`; no language coroutine
syntax is required. Check the [qualified baseline](../examples/README.md#qualified-baseline).

## Worked recipes

Each recipe links an executable implementation, ownership diagram, failure checks
and a common incorrect version. Open the one matching the operation:

| Need | Recipe |
|---|---|
| Consult a move-only resource across suspension | [Scoped resource loans](async-scoped-resource.md) |
| Reuse substantial configuration across jobs | [Immutable shared configuration](async-shared-config.md) |
| Make a long native loop responsive | [Chunked CPU work](async-chunked-work.md) |
| Repeat an idempotent operation within one budget | [Retries and deadlines](async-retries.md) |
| Bridge an external callback into IO | [Owned callback completion](async-callback-bridge.md) |

## Choose the operation you actually need

| Need | Use | Concrete rule |
|---|---|---|
| Run a short native callback later | `IO.delay` | Pass a function or owned thunk. `IO.pure` only wraps an already-evaluated value. |
| Build the next IO later, including fresh operation state | `IO.defer` | The factory returns IO; allocate operation-local coordination inside that factory. |
| Transform a result / depend on its value | `map` / `flat_map` | Return a value / IO respectively. Neither introduces concurrency by itself. |
| Run independent jobs | `both` / `par_traverse_n` | Use `both` for two jobs, bounded traversal for a collection. Keep job effects inside the returned IO. |
| Wait for time | `IO.sleep` | Suspend the fiber; do not sleep the worker inside a callback. |
| Run blocking native work | `IO.blocking` / `IO.interruptible` | Use the latter only with a callback that cooperates with its interruption handle. Neither forcibly kills a native call. |
| Adapt an external callback API | `IO.async` | Pair registration with withdrawal. At this revision withdrawal runs after every entered registration, including success. |
| Acquire and release a resource | `Resource` | Build acquisition as IO and register release before exposing the resource to the body. See the borrowing rule below. |
| Own a child beyond one combinator | `start` + `join`, or `background` | Use a surrounding owner/resource scope. Prefer the existing combinator when it expresses the whole lifetime. |
| Select a winner or enforce a deadline | Race / timeout combinators | Choose the [completion policy](concurrency-recipes.md#select-a-race-policy-before-writing-the-call) before selecting the method. |

Compose a program before calling `run` at the application boundary. Repeated
submissions can use a deliberately owned `Runtime`; do not create/run a runtime
inside each job. An IO value is consumed once. To repeat work, call a factory
that builds fresh IO and explicitly obtain new input or a permitted replayable
input. Retrying does not undo effects already performed.

## Move each field to its actual owner

A strictly stateless object has no stored state. Often an ordinary function is
enough. A reusable service with fixed configuration can also be safe for async
use: its calls must not communicate through mutable request fields. Call that a
configuration-only service, rather than claiming it has no state at all.

Start a refactor by classifying every field:

| Existing field | Destination |
|---|---|
| Small settings used by every call | Read-only service configuration; snapshot the necessary scalar values into each operation. |
| Large read-only lookup data | An audited immutable shared owner, or an explicitly borrowed synchronous API. Avoid a deep copy per job. |
| `current_request`, input buffer | An owned request argument; transfer it with `^` into the operation. |
| Scratch buffer, cursor, accumulator | Local state owned by that operation or its continuation. Reuse its storage as ownership moves. |
| `last_result`, `last_error`, `is_running` | Return values, typed outcomes and scoped handles. Return explicit progress messages if an observer needs progress. |
| File, session, lease, permit | A resource scope with an explicit acquisition/use/release lifetime. |
| Current fiber or cancellation flag | The caller's structured operation scope and runtime cancellation protocol. |
| Shared counters, caches, connection pools | A separately identified stateful dependency with a coordination/ownership contract. They do not become stateless behind a wrapper. |

A read-only receiver does not establish deep immutability. A field containing
`Ref`, a mutable pointer or a pool handle still reaches mutable state. An
underscore-prefixed field does not enforce an invariant either. Apply the
[type guarantees](type-design.md) and [worker-safety contract](effects-concurrency.md)
to what the object can reach, including globals and destruction.

## Replace a borrowed service callback with an owned operation

Avoid an async method that stores a closure capturing `self`, writes into
`self.scratch`, then leaves its answer in `self.last_result`. Two calls would
share working state, and the stored callback would depend on the service's
lifetime. The [captured-self fixture](../examples/compile_fail/async_self_capture.mojo)
shows the native-closure rejection; raw pointers must not be used to evade it.

Follow [async_service.mojo](../examples/async_service.mojo):

1. `Batch` owns a request identifier and a move-only buffer. The caller transfers
   it to `prepare` or `Processor.submit`.
2. `prepare` performs pure Result validation. It consumes either the valid batch
   into `Schedule`, or the structured error into a failed IO.
3. `Normalize`, an owned `OnceThunk`, stores only the batch and one configuration
   scalar. `IO.delay` executes it when reached.
4. The pure `normalize` function updates the exclusively owned buffer in place
   and returns it. No scratch/result field is written on the service.

The service's entire method is:

```mojo
def submit(self, var batch: Batch) -> BatchIO:
    return prepare(batch^, self.floor)
```

This is an excerpt from the executable example, not a separate implementation.
The returned IO owns the batch and a snapshot of `floor`; it retains no service
borrow. The service can go out of scope before execution. Prefer `prepare`
directly if the configured object adds nothing to the caller's API.

This API consumes a rejected batch and returns its identifier and size in the
error. If the caller needs the rejected input back, make the error own that input;
do not make every request copyable as a workaround.

The example also changes configuration sequentially between two submissions:
the first program retains its earlier snapshot. This is not permission for
concurrent mutation of the builder. Freeze configuration during submissions or
publish a new immutable configuration version through a documented owner.
For large configuration, share that version instead of copying its contents.

Owned callbacks are allowed to have fields: their fields are the operation's
state. The goal is independent ownership, not making every continuation empty.
Use the [callback-selection guide](callback-selection.md) for the receiver and
payload protocols; do not clone the whole service merely to avoid capturing it.

## Create shared state at the correct scope

If one operation's children need a shared counter, create it for that operation.
If all operations must share a global concurrency limit, create that limiter
outside them and pass its handle explicitly. A fresh limiter per request cannot
enforce a limit across requests.

In [async_operation_state.mojo](../examples/async_operation_state.mojo), the
fieldless `FreshCount` factory creates a new `Ref(0)` when `IO.defer` enters it.
Two children update that cell, then a continuation reads it. Two concurrently
running operations each return `2`, and a later operation starts fresh too.
Copying an existing Ref into both operations would share one cell instead.

Choose shared coordination by purpose:

| Purpose | Primitive | Ownership/cost rule |
|---|---|---|
| A short atomic update or borrowed projection | `Ref.update` / `modify` / `inspect` | Keep callbacks pure, non-raising and non-suspending. `get` copies state; use a projection for one field of a large value. |
| Publish one result to waiting readers | `Deferred` | Every reader receives a copy; the payload must support copying. |
| Transfer owned messages or stream values | Bounded `Queue` | Define termination and cancellation; use the [queue recipe](concurrency-recipes.md#stream-between-stages-bounded-queue). |
| Limit access to a shared resource | `Semaphore.with_permit` | Share the limiter across the intended scope and let the combinator release its permit. |

Do not put every request buffer in a Ref. Prefer exclusive ownership until
multiple fibers actually need one coordinated state transition. A semaphore
limits admission; it does not make a resource transferable between threads.

## Keep resource loans and thread affinity explicit

`Resource.use` lends the resource while the body builds its IO. That loan cannot
be retained by the returned async callbacks. When a move-only resource must be
borrowed across suspension, use the supported `use_scoped`/`ScopedMachine`
protocol, which supplies a fresh loan on each poll. Do not return a view or raw
handle that outlives release. The [upstream resource contract](https://github.com/Spellbound-Mojo/fp_mojo/blob/7d9465af1b4df96a4a3244c955605d01a63a7de5/docs/content/guides/async-runtime.md#own-resources-and-failures)
defines these extension points; the local service example owns ordinary buffers.
The [scoped-resource recipe](async-scoped-resource.md) demonstrates the protocol
with an owned buffer and suspended cleanup.

A native session may genuinely need mutable state. Keep one exclusive session
per operation, or put it behind a single owner receiving commands. If it is
thread-affine, that owner must also stay on the required thread: a fiber on a
worker pool can migrate. Creation, use and destruction must all obey affinity.
Use a supported execution region with the required confinement, or a dedicated
native owner; a queue or fresh session per job alone does not establish affinity.
When a session may be created on a dedicated thread, an `eval_on` region targeting
a current-thread `Runtime` keeps that region on one thread. Acquire and release
the session inside the region; this does not transfer a session already bound to
another thread. Follow the [execution-context contract](https://github.com/Spellbound-Mojo/fp_mojo/blob/7d9465af1b4df96a4a3244c955605d01a63a7de5/docs/content/guides/async-runtime.md#run-work-on-another-execution-context).

## Make scheduling and failures visible at the boundary

Select the runtime profile explicitly. Current-thread execution interleaves
fibers; work stealing permits core parallelism. Native callback bodies are not
preempted, so the service example limits each batch to 64 elements. Larger CPU
jobs need bounded chunks and cooperative steps, or an appropriate execution
region. Async wrapping alone does not improve throughput.

Handle the full `Outcome`, including cancellation and cleanup errors. A domain
`Result` stored inside a successful IO is still a value until you deliberately
interpret it; the service example converts validation failure with
`IO.raise_error`. Race, timeout and shutdown rules remain in the
[concurrency recipes](concurrency-recipes.md), rather than a second implementation
here. Bound active work, queued input and retained output separately.

Before adopting a service design, check these observable properties:

- Two programs built from one service retain separate request data and results.
- Running after the builder's scope ends needs no borrowed service state.
- Configuration snapshots have a defined lifetime; large inputs are not cloned.
- Repeated operations start fresh where intended; deliberately shared state stays
  in its declared scope.
- A failed or canceled operation leaves no hidden per-request state in the service;
  resource-owning adapters also prove cleanup and shutdown for their actual handles.

The example catalog states which of these are locally tested and which need
resource-specific validation. Storage-address checks establish buffer reuse in
the example, not zero allocation or safety of an arbitrary foreign dependency.
