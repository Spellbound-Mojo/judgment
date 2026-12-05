# Adapt an external callback with owned completion

Use this recipe when a native API registers a callback and later reports an
owned result. Prefer existing IO operations when available. An adapter must
define registration ownership, cancellation/unregistration, draining and the
thread on which result/error destructors may run.

## Ownership

```mermaid
flowchart LR
    I[IO.async owner] --> R[Entered registration]
    R --> C[Completion handle copied to producer]
    C -->|offer owned Outcome| I
    I --> W[Withdraw and drain native source]
    W --> F[Owner completes]
    C -->|late or duplicate offer| D[Rejected payload destroyed]
```

## Adapt the implementation

Start with [async_callback_bridge.mojo](../examples/async_callback_bridge.mojo).
`Register` receives an owned `Completion[Payload, Int]` and hands a copy to the
producer. `Withdraw` owns the matching cleanup action. Pass both to `IO.async`;
withdrawal runs after every entered registration, including success and
registration failure. Cancellation before entry skips both.
A native registration failure may leave no token or a partially acquired token;
represent that state explicitly so withdrawal releases only what was acquired.

The producer transfers an `Outcome` to `complete`. Copies of the handle share
one terminal decision. A False return rejects and destroys that offered payload
before returning; do not use it again. True means admission, not guaranteed
delivery: cancellation/withdrawal may still prevent its value reaching the caller.
Late callbacks may retain a Completion copy after the registration ends.

Completion keeps its own terminal state alive. It does not automatically keep
your native user-data pointers, buffers or session alive. The producer must own
every object it still accesses, and withdrawal must unregister/drain according
to the actual native API before releasing those objects. Do not wait for a
callback while holding a lock it needs. If deregistration blocks, choose an
appropriate blocking/affinity boundary and retain the draining obligation.

The fake API's mutable registration slot is **test-only and confined to the
TestControl thread**. Its saved Completion is copied out before a separate
blocking worker delivers values; that worker never touches the slot. Replace
the fixture with the native API's real synchronized registration contract, not
a shared unsynchronized Optional. Payload destruction uses atomic test counters.

## Checks in the example

Tests exercise delivery from a distinct native thread, duplicate rejection,
late delivery after cancellation, admitted-but-undelivered values, withdrawal
after success, registration failure, withdrawal failure, combined failures,
cancellation with withdrawal failure, and cancellation before registration.
Destructor counts verify rejection disposes of payloads before `complete`
returns and successful values are disposed of once by their receiver.

The thread-identity observation uses POSIX `pthread_self` on the qualified host.
These controlled schedules do not establish all simultaneous foreign-thread
races or qualify an arbitrary SDK's deregistration contract.

## Common incorrect version

Running withdrawal only on cancellation leaks registrations after success.
Freeing native state at the cancellation request can race an in-flight callback.
Assuming the winner's payload or every destructor runs on the polling thread is
also incorrect: audit values, errors and cleanup under the
[worker-safety contract](effects-concurrency.md).
