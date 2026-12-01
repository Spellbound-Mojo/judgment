"""Owned effect results and the synchronous Store host boundary."""
from fp.callables import OnceUnary
from fp.data import Result
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import IO, IORuntimeConfig, Profile, run
from termbank import Budget
from .errors import StoreError, StoreErrorKind


def _run_store_io[T: Movable & Deinitable](var action: IO[T, StoreError]) raises StoreError -> T:
    """Drive an owned action to completion, preserving its typed failure."""
    # A synchronous API must not silently allocate a work-stealing runtime,
    # or move caller-owned state before a worker-pool admission can fail.
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    var outcome = run(action^, config)
    if not outcome:
        raise StoreError(StoreErrorKind.IO, "Store IO ended without a result")
    var result = outcome.take()
    try:
        return result^.raise_on_err()
    except failure:
        var errors = failure^.into_errors().into_list()
        var first = errors[0].copy()
        for i in range(1, len(errors)):
            first.message += String("; cleanup: ", errors[i])
        raise first^


@fieldwise_init
struct _BudgetResult[T: Movable & Deinitable](Movable):
    var result: Result[Self.T, StoreError]
    var remaining: UInt64

    def value(deinit self) raises StoreError -> Self.T:
        return self.result^.raise_on_err()

    def take(deinit self, mut budget: Budget) raises StoreError -> Self.T:
        budget.remaining = self.remaining
        return self.result^.raise_on_err()


@fieldwise_init
struct _SpentResult[T: Movable & Deinitable](Movable, ThreadTransferable):
    """An owned worker outcome whose work is merged into the caller's current allowance."""

    var result: Result[Self.T, StoreError]
    var spent: UInt64

    def take(deinit self, mut budget: Budget) raises StoreError -> Self.T:
        # Concurrent work cannot restore a saved remaining balance: the caller may have spent more meanwhile.
        if self.spent > budget.remaining:
            raise StoreError(StoreErrorKind.LIMIT, "codec work exceeds the remaining budget")
        budget.remaining -= self.spent
        return self.result^.raise_on_err()


@fieldwise_init
struct _BudgetValue[T: Movable & Deinitable](OnceUnary):
    comptime Arg = _BudgetResult[Self.T]
    comptime Out = Self.T
    comptime Error = StoreError

    def call_once(deinit self, var value: Self.Arg) raises StoreError -> Self.T:
        return value^.value()
