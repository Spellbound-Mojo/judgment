# Primitive recipes

Start with [the selection table](../SKILL.md#choose-a-primitive). Follow one recipe
for each part of the task. The linked local examples include imports, helper
definitions and assertions; replace the application callbacks, not their tests.

## 1. Ordinary function

Write a `def` with explicit inputs. Borrow values for reading; consume and return
a value to update its private storage. A single local update needs no `State`.

**Start from:** `double`, `offset` and `total` in
[owned_pipeline.mojo](../examples/owned_pipeline.mojo).
**Avoid:** adding `.copy()` merely to pass a buffer to the next stage.
**Contract:** [ownership](ownership-performance.md).

## 2. Result

Choose a structured error type and return `Ok` or `Err`. Use `.ensure` for a
predicate, `.flat_map` for a dependent Result-returning step and `.map` for a
successful value transformation. Return the carrier or handle both cases.

**Start from:** `prepare` in [result_guardrails.mojo](../examples/result_guardrails.mojo).
**Avoid:** unchecked extraction; use `.fold_owned` to handle an owned result.
**Contract:** [error channels and method choices](guardrails-chaining.md).

## 3. State

Build updates with `modify[State[S]](step)` and read-only projections with
`inspect[State[S]](projection)`. Compose before running: `.run_state(initial^)`
returns final state, `.run_value(initial^)` returns the value, and `.run(initial^)`
returns `(value, final_state)`.

**Start from:** `WorkState` in [state_and_iteration.mojo](../examples/state_and_iteration.mojo).
**Avoid:** `get` for one field of a large state; it requires a copy.
For a fallible sequence, choose the outcome shape first:

| Need after a stored failure | Composition | Returned shape |
|---|---|---|
| Keep updated state | `ResultT[State[S], E]` | `Tuple[Result[T, E], S]` |
| Return no state on failure | `StateT[ResultFamily[E], S]` | `Result[Tuple[T, S], E]` |

Follow [state_failure.mojo](../examples/state_failure.mojo). Discarding returned
state does not undo work or external effects. State is not synchronization.

## 4. IO

Put the actual read, write or foreign call inside the callback. Default to
synchronous `fp.effects.delay[E](callback)` for synchronous work, and finish a
composed pipeline with `.run_io()`. Use `fp.effects.async_runtime.IO` for fibers,
timers or asynchronous coordination and finish with `run`.

Both runners return `Outcome[T, E]`, which is
`Optional[Result[T, EffectFailure[E]]]`. Use `fold_outcome` to handle success,
failure and cancellation.

**Start from:** `check_io` in [synchronous_effects.mojo](../examples/synchronous_effects.mojo),
or `use` in [structured_concurrency.mojo](../examples/structured_concurrency.mojo).
**Avoid:** performing the effect while constructing the recipe.
**Contract:** [execution and cancellation](effects-concurrency.md).

## 5. Resource

Write acquisition, use and release callbacks, then choose when the body executes:

| Execution | Construction and terminal |
|---|---|
| Immediate native call | `resource[E](acquire, release).use(body)` returns `Result[T, EffectFailure[E]]` |
| Deferred synchronous IO | `lift_resource(native_scope^).use(io_body)` builds IO; execute with `run_io` |
| Asynchronous IO | `Resource[T, E].make(acquire_io, release).use(io_body)` builds IO; execute with async `run` |

An `io_body` returns the corresponding IO recipe. For an existing native body,
the synchronous example uses `.map(use).use(retain)` to run that body inside the
scope and then return its value through IO.

**Start from:** `check_resource` in [synchronous_effects.mojo](../examples/synchronous_effects.mojo)
or `resource` in [structured_concurrency.mojo](../examples/structured_concurrency.mojo).
**Avoid:** manually releasing beside the scope's cleanup path.
**Contract:** [resource lifecycles](effects-concurrency.md#resource-lifecycles-and-errors).

## 6. Lazy iteration

Use `iterated(values^)` to consume a collection or `iterated(iter(values))` to
borrow it while its owner remains alive. Chain `.filter` and `.map`, then fold or
search. Use `.to_list()` only when the caller needs stored elements or reuse.

**Start from:** `selected_total` and the borrowed-prefix check in
[state_and_iteration.mojo](../examples/state_and_iteration.mojo).
**Avoid:** expecting work before a terminal consumes the chain. Lazy map/filter
callbacks cannot raise at this revision; use pure callbacks or carry failure as
Result elements for explicit handling at consumption.
**Contract:** [data movement](ownership-performance.md).

## 7. Concurrent traversal

Verify that jobs do not depend on each other's results or effect order. Return
async IO from the job callback, pass owned or safely shared input, select a
positive `par_traverse_n` limit and run with an explicit supported profile.
Handle the full outcome; bound queued input separately from active jobs.

**Start from:** `StartJobs` and `check_profile` in
[structured_concurrency.mojo](../examples/structured_concurrency.mojo).
**Avoid:** moving thread-affine handles to workers, even for sequential IO.
**Contract:** [worker safety, ordering and races](effects-concurrency.md).

For an async API and the objects behind it, start with
[practical async programming](async-programming.md). For queues, cancellation,
races and timeouts, follow the [concurrency recipes](concurrency-recipes.md). For callback forms use
[callback selection](callback-selection.md); for a rejected call follow
[compiler repair](compiler-repair.md).
