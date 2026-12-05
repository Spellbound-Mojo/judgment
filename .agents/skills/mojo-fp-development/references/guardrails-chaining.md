# Result guardrails and method chaining

Express expected validation failures and domain rejections as `Result[T, E]`.
Return `Ok` only after establishing the operation's preconditions; return a typed
`Err` when the operation cannot proceed. Keep enough structured information for
the caller to decide what to do. Use a closed error sum when different reasons
require different handling, and format messages at a presentation boundary.

Check input bounds, sizes, capabilities and arithmetic preconditions before the
operation they protect. Expected invalid input should not reach an assertion,
unchecked unwrap, sentinel value or abort. Handle the result explicitly at the
boundary, or return it to the next caller. Do not discard an error by converting
it to `Optional`, ignoring the result or substituting a success-shaped default
unless that loss of information is the documented contract.

## Compose guardrails

Prefer the existing `Result` methods to repeated extraction and rewrapping:

| Operation | Role and contract |
|---|---|
| `ensure(predicate, make_error)` | Check an `Ok` payload by borrowing it. Keep it on acceptance; construct an error only on rejection. An existing `Err` skips both callbacks. |
| `flat_map(next)` | Move a success into a dependent computation returning another `Result` with the same stored error type. An `Err` skips the callback. |
| `map(transform)` | Move a success into a value transformation. An `Err` passes through unchanged. Prefer a pure, non-raising transformation in the functional core. |
| `map_err(transform_error)` | Deliberately translate the stored error at an abstraction boundary without changing success. Preserve information needed by callers. |
| `or_else(recover)` | Attempt explicitly justified recovery from a stored error. Retain failures that the recovery policy does not handle. |

Order dependent checks to stop at the first failure. For independent checks where
all errors are useful, choose the library's error-accumulating validation
combinators explicitly. Error accumulation and concurrent execution are separate
choices; a Result validation combinator need not schedule any threads.

Pass an error factory to `ensure`; do not compute expensive diagnostics eagerly
before the guard. Callback invocation may be conditional while argument and
capture construction is still eager. Likewise, put dependent work inside the
callback, not in a value computed before the chain starts.

Native callback errors and stored `Err` values are separate channels in this
nightly API. Raising from a callback propagates that native error; `ensure`,
`map_err` and `or_else` do not automatically convert or recover it as a stored
error. Adapt a raising API explicitly at the boundary when the library contract
requires a `Result`. Do not stringify or catch every failure indiscriminately.

`ensure` keeps the original success type. For invariants that must survive across
API boundaries, follow [validated type construction](type-design.md).
A Result chain is eager; short-circuiting does not undo earlier effects. Apply
the [effect lifecycle rules](effects-concurrency.md) when a guard observes or
protects external state.

## Prefer readable method chains

Use method chaining as the default for linear transformations and guardrails.
Start with direct `Result` methods when they express the flow. Use
`fp.functions.pipeline` when its selected container operations or whole-value
stages clarify a larger composition. Prefer supported methods to introducing a
custom fluent wrapper or repeatedly unwrapping a container between stages.

Name the small functions that implement each stage. Put longer chains on separate
lines in execution order. Consume a named owned value explicitly, such as
`result^.ensure(predicate, make_error).flat_map(next)` or `pipeline(value^)`.
Move-only payloads must remain usable without making them `Copyable` for syntax.

In a selected Result pipeline, `.map` and `.flat_map` operate on success, while
`.then` receives the entire carrier, including an `Err`. Use `.then` only when the
stage deliberately handles that whole value or changes the container family.
Finish with `.get()` when the caller needs the full carrier, or an explicit
handling terminal at the appropriate boundary. `.get()` does not defer or rerun
an eager pipeline. An IO chain instead builds a program for its interpreter.

Break a chain into named values where branching, resource acquisition, commit,
concurrency or debugging needs an explicit boundary. Prefer clarity to a fixed
chain-length rule. Do not add `.copy()`, extra collections, repeated `.get()` and
rewrapping, hidden logging or a new interpreter invocation just to keep chaining.
Eager collection chains may allocate intermediates; use the documented lazy
iteration or consuming folds when that avoids needless movement.

The [executable example](../examples/result_guardrails.mojo) checks accepted input,
rejection at two stages, exact stored-error preservation, skipped callbacks and
lazy error construction. It also demonstrates selective recovery, error mapping,
whole-carrier `.then` and native-error propagation. The contracts come from upstream
[Result operations](https://github.com/Spellbound-Mojo/fp_mojo/blob/7d9465af1b4df96a4a3244c955605d01a63a7de5/docs/content/tutorial/results.md)
and [pipelines](https://github.com/Spellbound-Mojo/fp_mojo/blob/7d9465af1b4df96a4a3244c955605d01a63a7de5/docs/content/tutorial/pipelines.md).
