# Choose a callback by lifetime and receiver

Start with a named ordinary function. Use another form only when it needs state
or a different lifetime. Match the operation's payload and result types first.

| Need | Form | Example |
|---|---|---|
| Stateless calculation | Ordinary `def` passed directly | `double` |
| Access local state during a synchronous/scoped operation | Native closure with explicit captures; keep owners alive | `add_offset` |
| Reuse owned configuration without changing the callback | `Unary`, method `call(self, var value)` | `Offset` |
| Update callback state across repeated sequential calls | `MutableUnary`, method `call_mut(mut self, var value)` | `Count`; lend with `mut_ref(counter)` to inspect it afterward |
| Transfer captured data into a single invocation, including async work | `OnceUnary`, method `call_once(deinit self, var value)` | `OwnedSum` |
| Inspect a payload while retaining it for the next stage | Borrowing function or `BorrowCallable`, method `invoke(self, ref value)` | `Positive` used by `ensure` |

All six forms are exercised in [callback_selection.mojo](../examples/callback_selection.mojo).
The parameterless equivalents are `Thunk`, `MutableThunk` and `OnceThunk`;
binary callbacks use the corresponding binary protocols. Consult their actual
signatures before changing arity; the unary example does not qualify every shape.

## Keep two ownership decisions separate

The callback **receiver** controls access to its stored state. The callback
**payload** controls access to the argument. A shared `Unary` can consume its
argument; a consuming `BorrowOnceCallable` can borrow its argument. Neither
repeatability nor a shared receiver proves purity.

Use `shared_ref` or `mut_ref` only for a callback that already supports the
corresponding repeatable calls. These adapters retain the owner's lifetime;
they do not turn `OnceUnary` into a repeatable callback. Finish the operation
before accessing callback state through another alias.

## Async callbacks must own what they retain

For async IO, use a plain noncapturing function or an owned library callable.
Native capturing closures and borrowed callback views are rejected at the
qualified revision. A struct with a captured reference still has a borrow;
moving the struct is not a lifetime or transfer-safety proof.

Move buffers into callable fields when the next step becomes their sole owner.
For shared mutation, use the coordination primitives from the
[concurrency recipes](concurrency-recipes.md). Apply the
[worker-safety contract](effects-concurrency.md) to the full reachable state.
Use synchronous IO when the operation must preserve scoped borrows.

For a method that currently captures `self`, follow the
[service-to-operation rewrite](async-programming.md#replace-a-borrowed-service-callback-with-an-owned-operation).

## Check reuse costs and failures

An iterator normally keeps one callback for the operation; it does not need a
new copied callback for each element. `partial` is a specific exception for its
bound arguments: it copies them when constructed and on each call. Use an owned
callable for a large buffer or move-only capture instead.

Match the exact native error type and return family. A native raise is not
automatically a stored Result error. Use [Result handling](guardrails-chaining.md)
for that boundary and [compiler repair](compiler-repair.md) when admission fails.
Do not add generic adapters, erased types or `Copyable` to all callbacks as a
default; start with the smallest working form above.
