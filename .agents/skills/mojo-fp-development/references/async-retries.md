# Retry an operation within one overall deadline

Use this recipe only when repeating the operation is safe: an idempotent read,
or a write protected by a verified idempotency protocol. An error does not prove
that a write had no effect. Cancellation is not a reason to start another attempt.

## Ownership

```mermaid
flowchart LR
    F[Owned factory and remaining attempts] --> A[Build fresh attempt IO]
    A --> D[Inspect stored Result]
    D -->|success or stop policy| R[Final Result]
    D -->|retryable failure| S[Backoff]
    S -->|move factory; decrement limit| A
    T[One outer deadline] -.-> A
    T -.-> S
```

## Adapt the implementation

Start with [async_retries.mojo](../examples/async_retries.mojo).
`read_with_retry` validates the attempt limit and places one `timeout_after`
around the complete retry program. `Retry` builds a fresh IO on entry through
`defer`. `Decide` accepts only a single known transient error, with no cancellation,
as retryable. Permanent, unknown and combined errors stop immediately, including
a transient failure accompanied by a cleanup error.

The Endpoint is a scripted idempotent-read test double. Replace `attempt` with
the actual operation while preserving the factory's ownership and error contract.
Keep the API's structured error type; the integer codes belong to this test double.
Small configuration and handle copies in the fixture do not justify cloning a
large request per attempt. Use repeatable immutable input, or explicitly obtain
new owned input. Acquire/release resources within each attempt.

Fixed backoff keeps this example deterministic. For jitter, pass an explicit RNG
state/seed and cap both delay and attempt count. Preserve the single overall
deadline. A deadline requests cancellation and waits for cleanup; it cannot force
a blocked native callback to return.

The return type deliberately separates these cases:

| Case | Where the caller receives it |
|---|---|
| Success or final ordinary attempt failure | Stored `ReadResult` inside successful outer IO |
| Invalid policy or overall timeout | Outer IO failure |
| Cancellation, possibly with cleanup errors | Outer Outcome; `attempt` does not turn it into a retryable Result |

Handle the full outer Outcome and then the stored Result. Final failures retain
their complete `EffectFailure`. Earlier errors explicitly accepted for retry are
discarded by this policy; accumulate an owned history if the caller needs them.

## Checks in the example

Virtual-time tests cover success after transient errors, permanent failure,
exhausted attempts, invalid limits, combined body/cleanup errors, cancellation,
cancellation with cleanup failure, and cancellation during backoff. With three
seconds of backoff and one five-second budget, only two attempts start and the
timeout occurs at five virtual seconds.

## Common incorrect version

Applying a fresh five-second timeout inside every attempt resets the budget.
Reusing a consumed IO is invalid; swallowing cancellation or retrying every
`EffectFailure` can repeat unsafe effects and lose cleanup diagnostics. Keep the
retry classifier narrow and the deadline outside the loop.
