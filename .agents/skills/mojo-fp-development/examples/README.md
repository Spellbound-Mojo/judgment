# Executable contracts

These examples accompany the development standard. They use public `fp_mojo`
APIs and ordinary named functions or owned callable structs.

Each of the seven primitive choices has a local runnable example. Functions
named `check_*`, assertion helpers and fault-injection callbacks are test code;
keep them in tests when adapting the application callbacks.

| Example | Recipes and observations checked |
|---|---|
| [owned_pipeline.mojo](owned_pipeline.mojo) | Ordinary consuming functions and `.then` chaining retain a move-only buffer's storage address. |
| [result_guardrails.mojo](result_guardrails.mojo) | Guards, lazy error construction, skipped callbacks, selective recovery, error mapping, whole-carrier `.then` and native-error propagation. |
| [state_and_iteration.mojo](state_and_iteration.mojo) | Composed State updates, a move-only state with borrowed projection, buffer identity, empty/nonempty lazy folds and a borrowed prefix that starts only on consumption and stops early. |
| [state_failure.mojo](state_failure.mojo) | Static outcome types and failure values for retaining or discarding updated state. |
| [synchronous_effects.mojo](synchronous_effects.mojo) | Deferred IO, success/error/cancellation cleanup, cancellation with a cleanup error, and native/lifted resources across every acquire/use/release failure combination. Failed acquisition skips use/release; body and cleanup errors retain their order. |
| [structured_concurrency.mojo](structured_concurrency.mojo) | Ordered results, at most two active scopes, complete release counts, and individual failure/cancellation cleanup on current-thread and two-worker profiles. |
| [types_and_traversal.mojo](types_and_traversal.mojo) | Exhaustive Choice matching, immutable shared Node children and a depth-4096 structural fold. |
| [callback_selection.mojo](callback_selection.mojo) | Plain functions, scoped native capture, shared/mutable/one-shot callables, borrowed predicates and owned async capture on two workers. |
| [async_queue.mojo](async_queue.mojo) | Bounded FIFO with an explicit terminal marker on two runtime profiles; deterministic backpressure, rejected-offer recovery, blocked offer/take cancellation, cleanup and queue reuse. |
| [async_races.mojo](async_races.mojo) | Virtual-time race policies, a two-candidate first-success report retaining diagnostics, parent cancellation, timeout fallback after cleanup and surviving masked outcomes. |
| [async_service.mojo](async_service.mojo) | Configuration-only service, owned non-Copyable requests, builder lifetime independence, per-call configuration snapshots, concurrent result isolation, buffer identity and validation failure without stale service state on both profiles. |
| [async_operation_state.mojo](async_operation_state.mojo) | A stateless deferred factory allocates a fresh Ref per operation; sibling fibers share that cell, while concurrent and repeated operations remain isolated on both profiles. |
| [async_scoped_resource.mojo](async_scoped_resource.mojo) | Fresh loans of a move-only buffer; suspended cleanup retains the owner; acquire/body/release failures, ordered errors, cancellation flags and exactly-once release attempts/destruction. |
| [async_shared_config.mojo](async_shared_config.mojo) | Two jobs and their results share one immutable table allocation; request buffers retain separate storage, result owners outlive the builder, and invalid or oversized selections fail on both profiles. |
| [async_chunked_work.mojo](async_chunked_work.mojo) | Bounded pure chunks with one owned buffer, empty and boundary lengths on both profiles, and deterministic cancellation after one chunk with one finalizer. |
| [async_retries.mojo](async_retries.mojo) | Idempotent scripted reads, selective retry, attempt bounds, final diagnostic retention, cancellation during backoff and one overall virtual-time deadline. |
| [async_callback_bridge.mojo](async_callback_bridge.mojo) | Controlled registration/withdrawal with foreign-thread completion, duplicate/late rejection, payload destruction, admitted-but-undelivered values and registration/cleanup/cancellation failures. |

Several async recipes import assertion helpers from `async_races.mojo`; those
helpers are test code, not production outcome handling.

## Compiler rejection cases

Each fixture records its expected diagnostic on its first line. The runner
compiles all positive examples before checking these invalid programs.

| Invalid program | Valid counterpart |
|---|---|
| [Missing match case](compile_fail/missing_case.mojo) | Both alternatives in `types_and_traversal.mojo` |
| [Copying a move-only buffer](compile_fail/copy_owned.mojo) | Ownership transfer in `owned_pipeline.mojo` |
| [Aliased mutable callback captures](compile_fail/aliased_captures.mojo) | Disjoint counters in `synchronous_effects.mojo` |
| [Unchecked shared mutable transfer](compile_fail/shared_mutable.mojo) | Strict check of synchronized captures in `structured_concurrency.mojo` |
| [Capturing closure in async IO](compile_fail/async_closure.mojo) | Owned `OwnedSum` in `callback_selection.mojo` |
| [Async closure capturing its service](compile_fail/async_self_capture.mojo) | Configuration snapshot and owned request in `async_service.mojo` |
| [One-shot callback borrowed as repeatable](compile_fail/once_as_repeatable.mojo) | `mut_ref(Count)` in `callback_selection.mojo` |
| [Literal inferred as the wrong carrier](compile_fail/inferred_literal.mojo) | Explicit `pipeline[List[Int]]` in `callback_selection.mojo` |
| [Mutating a generic temporary](compile_fail/mutating_temporary.mojo) | Bound Optional in the `value` helper in `async_queue.mojo` |
| [Abandoning a linear controller](compile_fail/abandoned_control.mojo) | Assertions after controller consumption in `async_queue.mojo` |
| [Retaining a fresh resource loan](compile_fail/retain_scoped_loan.mojo) | Cursor and fresh per-poll borrow in `async_scoped_resource.mojo` |
| [Mutating a shared snapshot](compile_fail/mutate_shared_config.mojo) | Immutable table access in `async_shared_config.mojo` |

The transfer check is opt-in and incomplete; its passing counterpart does not
replace an audit of reachable state and destructors.

## Coverage limits

The bounded-job example uses logical leases and checks an upper bound, not
simultaneous execution or speedup. Race/timeout tests use the current-thread
virtual clock; queue, callback and service examples also run on workers.

Scoped-resource and retry tests use the current-thread interpreter. Shared
configuration and chunked work also run on two workers. The callback fixture
keeps registration storage on the TestControl thread and delivers owned
Completion values from a native blocking worker; its thread-identity observation
uses POSIX `pthread_self` on this qualified host.

Foreign SDK deregistration/draining, thread-affine destruction and execution
regions still need their own qualification. These examples do not cover every
cancellation interleaving, simultaneous foreign-callback races, arbitrary race
ties on workers, queue backpressure under sustained load or a complete algebraic
law suite. Add focused checks when a library relies on those contracts. Callback
termination still requires its own argument. Storage identity is a narrow
observation, not an allocation benchmark or proof that no instruction copies bytes.

## Run

Activate an environment containing Mojo, Python 3 and Git. Supply a clean local
checkout whose selected commit belongs to its locally available nightly history:

```sh
python /path/to/mojo-fp-development/scripts/check_examples.py --fp-root /path/to/fp_mojo
```

The runner rejects tracked changes and untracked source files, verifies HEAD
belongs to a locally available nightly ref, and precompiles that source in a
temporary directory. It runs the examples and checks rejection diagnostics. It
does not fetch, install dependencies or change the checkout. Obtain a missing
nightly ref explicitly before running it. Positive examples compile at
optimization level 3. Work-stealing must be supported on the host; failure is
reported rather than silently skipping it.

## Qualified baseline

- Validation: 2026-12-04, Linux x86_64; all seventeen executable examples and all
  twelve expected compiler rejections passed.
- Compiler: Mojo 1.2.0 (`2016d0cd`).
- Dependency: `Spellbound-Mojo/fp_mojo` nightly commit
  `7d9465af1b4df96a4a3244c955605d01a63a7de5`.
- Profiles exercised: current-thread and work-stealing with two workers.

Requalify before adopting another compiler or dependency revision. The standard's
principles outlive this baseline; version-specific API guarantees and syntax
must be checked against the selected source.
