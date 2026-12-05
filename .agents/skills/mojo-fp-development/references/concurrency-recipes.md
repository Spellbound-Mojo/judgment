# Compose concurrent work with explicit completion rules

These recipes use `fp.effects.async_runtime`. Keep the lifetime and worker-safety
rules in [effects and concurrency](effects-concurrency.md); this page owns the
implementation choices. Use owned callbacks from [callback selection](callback-selection.md).
For the API and object design around these recipes, start with
[practical async programming](async-programming.md).
Its [worked recipes](async-programming.md#worked-recipes) cover scoped borrowing,
immutable configuration, chunked CPU work, retries and external callbacks.

## Independent collection: bounded traversal

Return IO from each job factory, choose a positive limit and call
`par_traverse_n(limit, input^, job)`. Keep effects inside the returned IO: the
factory itself runs on the parent in source order. Select an explicit runtime
profile and handle the full outcome.

Adapt [structured_concurrency.mojo](../examples/structured_concurrency.mojo).
Results retain input order; effects do not. A failure stops remaining work and
drains started children. A never-entered child runs no finalizer, so register
cleanup with acquisition rather than relying on every planned job entering.

## Stream between stages: bounded Queue

Use a bounded `Queue[T]`. The producer waits in `offer`; the consumer waits in
`take`. Run them in one `both` scope so an unsuccessful side stops and drains the
other. Choose the end-of-stream protocol before starting them.

In [async_queue.mojo](../examples/async_queue.mojo), `Optional[Int]` distinguishes
data from a terminal marker. There is one producer and one consumer; send one
marker per consumer or design an explicit broadcast-close protocol before
adding more consumers. Do not treat an empty queue as end-of-stream.

The example retains one output buffer through the consumer's owned continuation.
Its queue is bounded, but the collected output grows with input. For a streaming
sink, fold or write each item instead. `try_offer` returns the rejected owned
value when full; inspect that result instead of dropping it accidentally.

## Cancel a blocked operation

Keep its owner alive, request cancellation, then wait for completion and cleanup.
`Fiber.cancel()` requests cancellation and waits; `request_cancel()` only requests
it. Join a fiber when its outcome matters. Dropping the handle is not cancellation.

The queue example fills a queue before blocking an offer, and leaves it empty
before blocking a take. Each test establishes the blocked state, cancels it,
checks cleanup, then reuses the queue. For each library, also test its actual
owned payload's destruction and shutdown protocol.

## Select a race policy before writing the call

| Requirement | Operation and consequence |
|---|---|
| First terminal outcome | `race_first`: cancel and drain the other side, including when the first outcome is cancellation. |
| Prefer a surviving result over a cancellation-only winner | `race`: cancel and drain the other side, then allow its surviving result to replace a cancellation-only selection. |
| First successful candidate; a failed candidate must not stop another | Explicit policy using `race_pair`; neither built-in race provides this search policy. |

Both built-in races can finish with a failure. Both wait for loser cleanup and
retain reported cleanup errors; neither is a way to detach unwanted work.

Adapt [async_races.mojo](../examples/async_races.mojo). Its two-candidate
`first_success_report` waits for the peer after a failed/canceled first outcome,
or cancels and joins the peer after success. It returns both complete outcomes
in completion order. `selected` finds a candidate value; it does not erase a
failed cleanup or declare that the whole operation was clean. Inspect the report
before publishing a result, and put source identity in the payload when needed.
If both candidates fail it returns a report with no selected value; if remaining
work never finishes, apply an explicit timeout or cancellation policy.

## Timeout: request cancellation, drain, then choose

Use `timeout_to(duration, fallback)` when a source result that survives draining
should win. Use `timeout_after(duration, fallback)` for the timer-selected policy
after clean draining. Cleanup failures remain observable. A deadline cannot force
a native call or masked finalizer to stop; total latency includes draining.

The race example checks a five-second timeout with two seconds of cleanup: its
fallback is unavailable at five seconds and runs after seven virtual seconds.
It also tests a masked source that survives cancellation and a cleanup failure.
The masked fixture demonstrates the limit; do not mask an entire job by default.

## Test schedules without wall-clock sleeps

Use `TestControl.tick()` to run ready work and `advance_and_tick` for deadlines.
Call `results()` only after `is_completed()`. To stop a blocked test, request
cancellation and keep ticking until cleanup finishes. A quiescent queue waiting
for a test-supplied event is not necessarily a program deadlock.

`TestControl` is linear and cannot be abandoned on a thrown assertion. Record
observations first, finish or cancel/drain the fixture, consume `results()`, and
then assert. Construct checked durations before taking ownership of the control.

Virtual-time tests exercise the current-thread interpreter. Run ordinary
composition on supported worker profiles too; `TestControl` does not simulate
cross-thread races. Use seeds to explore runnable-fiber order when appropriate,
and use separate stress tests for worker contention. Never infer throughput or
exhaustive schedule coverage from these small deterministic examples.
