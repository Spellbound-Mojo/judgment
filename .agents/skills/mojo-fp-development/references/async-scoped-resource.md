# Borrow a resource across suspension

Use this recipe when one scope owns a move-only buffer or session and the body
must consult it on multiple polls. `Resource.use_scoped` gives the body a fresh
loan each time. The body retains progress, not a reference into its owner.

## Ownership

```mermaid
flowchart LR
    S[Resource scope] -->|owns| B[Buffer]
    B -->|fresh loan per poll| U[Scan: cursor and total]
    S -->|retains buffer during release| C[Cleanup]
    C -->|finishes before| D[Buffer destruction]
    U -->|owned scalar| R[Result]
```

## Adapt the implementation

Start with [async_scoped_resource.mojo](../examples/async_scoped_resource.mojo).
`Acquire` returns a non-Copyable `Buffer` through `IO.delay`.
`Resource.make_case` pairs that acquisition with `Release`, a `CleanupMachine`;
`use_scoped(Scan(...))` supplies the body.

`Scan.poll` reads one element, updates its owned cursor/total, and returns
`Step.pending(Wait())` to yield runnable work. On its next poll it reads through
the new loan. Its terminal `Step.ready` contains an owned value, an exact failure,
or cancellation. Check `context.canceled()` and finish entered work before
reporting terminal cancellation.

`Release.poll` also receives a fresh loan, plus the original `ExitCase`. The
example deliberately parks cleanup behind a `Signal` controlled by the test.
The scope remains incomplete and the buffer remains alive until release finishes.
Replace that gate with the actual release/drain operation. `Wait()` means runnable
work, not an external wait; use an appropriate signal/deadline when nothing can
progress yet. Read a signal's revision before checking its associated condition.

Fresh loans end when `poll` returns. They cannot authorize a device or native
operation to keep accessing the buffer afterward. Such work needs independently
owned access rights and must drain before the scope releases the resource.
Resource ownership also does not establish thread affinity; follow the
[confinement rules](async-programming.md#keep-resource-loans-and-thread-affinity-explicit).

## Checks in the example

The current-thread fixture checks success, acquisition failure, body failure,
release failure, combined body/release failure, cancellation, and cancellation
with a release error. It verifies ordered errors and the cancellation flag,
the exit seen by cleanup, exactly one release attempt and destruction after acquisition, and
no destruction while cleanup is suspended. Failed acquisition skips release.
Atomic counters are test instrumentation, not the resource's application API.
An error from a real release operation does not prove the native handle closed;
preserve that error and follow the handle's failure contract.

## Common incorrect version

Storing `Pointer(to=buffer)` in the body across polls retains the fresh loan.
[retain_scoped_loan.mojo](../examples/compile_fail/retain_scoped_loan.mojo) must fail
compilation. Store an offset and reborrow instead. Returning a view of a resource
that the scope immediately releases has the same lifetime problem. Never bypass
either restriction with an origin cast or report completion while native work
still accesses the resource.
