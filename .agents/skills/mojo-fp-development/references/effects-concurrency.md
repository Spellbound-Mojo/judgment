# Pure decisions, effects and structured concurrency

Keep domain decisions deterministic from explicit inputs. Let them produce data,
commands or owned state transitions; interpret observations and external mutations
at a named boundary. Reading a clock, inspecting a foreign handle, logging, global
cache mutation, blocking I/O and resource allocation/release belong to the effect
contract. Ordinary owned temporary storage in a pure calculation need not become
a separate user-visible effect.

Wrapping a function in `IO` does not extract its policy or establish that its
callbacks are pure. Avoid running an interpreter in every combinator or loop
iteration; compose work before interpreting it, except where a documented native
boundary requires a separate run. Keep enough type information to preserve
payloads, errors, ownership and origins through composition.

Use [practical async programming](async-programming.md) to place service fields,
build owned operation callbacks and choose their coordination scope.

## Choose the execution family deliberately

Synchronous `fp.effects` IO can preserve scoped borrows. Asynchronous
`fp.effects.async_runtime` IO owns stored callback state and may execute or destroy
it on other workers. Use distinct import names when both are in scope. A detached
copy of a callback wrapper does not extend a reference captured inside it.

Check the supported runtime profile and platform. Concurrent fibers on one
thread are not parallel execution
on multiple cores. Explicitly select an appropriate worker configuration and
qualify every claimed execution mode.

Short native work in async IO can use `IO.delay`. Use documented blocking or
interruptible primitives for long blocking operations. A blocking call is not
preemptively canceled merely because it is inside an IO; follow the primitive's
actual interruption and completion protocol. Long-running custom work must
cooperate, and nonterminating callbacks or masked finalizers can prevent shutdown.

Keep mutable native captures disjoint while they are stored together. Two
callbacks cannot both mutably borrow the same counter just because the intended
calls are sequential. Use separate owned state or a suitable coordination
primitive, without erasing origins. See the valid callbacks in
[synchronous_effects.mojo](../examples/synchronous_effects.mojo) and the
[alias rejection](../examples/compile_fail/aliased_captures.mojo).

## Bound and own concurrent work

Use structured child scopes and combinators such as `both`, bounded
`par_traverse_n`, appropriate race operations, and `Resource`. A task must have a
scope that owns its completion and cleanup. Join relevant outcomes, cancel losers
according to the contract, and drain children before returning. Do not detach work
or mistake dropping a fiber handle for cancellation.

Bound active tasks, blocking workers and queued/retained input independently.
A concurrency limit does not bound memory if the entire input is already copied
into an unbounded queue. Move independent chunks or share audited immutable input;
return the smallest useful result instead of copying the whole working state back.

Use `Ref`, `Deferred`, `Queue` and `Semaphore` for their documented coordination
contracts. Keep pure updates to coordinated state short; perform external effects
outside atomic update callbacks. Prefer partitioned ownership and immutable data
when a shared mutable location is unnecessary. A current-thread profile prevents
cross-thread access, but interleaving can still violate a multi-step invariant.

Audit the full reachable payload and its destructor before crossing a worker
boundary: captured views, pointers, foreign handles, shared mutable cells, globals
and thread-affine cleanup. `Movable`, `Copyable`, an atomic reference count, and an
empty capture list are not proofs of transitive thread safety. Use the runtime's
supported strict transfer contracts and negative compiler tests where applicable.
Do not route a value through erasure or an unchecked wrapper to evade rejection.
When the compiler cannot establish safety, confine the resource or document and
validate the narrow foreign contract that permits transfer.

At the qualified revision, `assert_thread_transferable` is an opt-in check, not a
complete proof. Its structural walk cannot inspect every container payload, and a
`ThreadTransferable` conformance is an author's assertion. Audit the contents of
opaque containers and synchronized owners too; a synchronized cell does not make
a thread-affine value safe to move. Never add the conformance solely to suppress
a diagnostic. The shared-mutable rejection example exercises this explicit check.

## Specify order and races

State which behavior is sequential and which is concurrent. Choose whether a race
means first completion, first success, or deterministic selection by input order
or priority. Use the [tested race recipes](concurrency-recipes.md#select-a-race-policy-before-writing-the-call):
the built-in `race` is not a first-success search. Ordered output from a parallel
traversal does not imply ordered effects, deterministic timing or a fixed winner.

Test results under the supported worker configurations. Use deterministic runtime
controls for ordering and cancellation where available, and synchronization or
concurrency counters for overlap and bounds. Timing-only tests are weak evidence
and can be flaky. Do not assert schedule-independent winners for an explicitly
first-completion race.

## Resource lifecycles and errors

Use the supported resource and finalization primitives. Acquisition must register
release before exposing the resource to cancellation. Cleanup must run under the
primitive's masking rules, once, in reverse nesting order. Keep the state machine
explicit: acquisition, open use, commit/close and failure may have different
ownership outcomes. Check whether a native failure leaves a resource open or
already closes it; do not blindly discard twice.

A guard over mutable external state must be checked inside the same synchronized
or transactional operation as its use; a previous observation may be stale.

Stage fallible preparation before publishing state. Keep post-commit validation
inside a rollback-capable scope if the external API supports that guarantee. If it
does not, state the partial-effect or compensation contract instead of promising
atomicity. Restore owned data needed by the caller before reporting failure.

Preserve the exact error family and all errors reported by body and cleanup.
Separate expected rejection, absence, resource exhaustion, cancellation and
integrity failure. Cancellation is not an ordinary error to swallow and retry.
In an IO outcome, absent means cancellation without a reported error. When
cleanup fails after cancellation, the outcome contains an `EffectFailure` whose
`canceled` flag is true. Preserve that flag as well as every stored error.
Do not continue using a resource after cleanup failed unless its contract proves
that the resulting state is safe. Specify where error accumulation is meaningful
and where dependent work must short-circuit.

Use the [execution recipes](primitive-selection.md) for construction and runner
choices; native `.use` and deferred IO `.use` have different return types.
Coverage and unqualified cases are listed in [the example catalog](../examples/README.md).
The upstream
[runtime guide](https://github.com/Spellbound-Mojo/fp_mojo/blob/7d9465af1b4df96a4a3244c955605d01a63a7de5/docs/content/guides/async-runtime.md)
and [finalization architecture](https://github.com/Spellbound-Mojo/fp_mojo/blob/7d9465af1b4df96a4a3244c955605d01a63a7de5/docs/content/architecture/async-finalization.md)
are the source of the version-specific contracts.
