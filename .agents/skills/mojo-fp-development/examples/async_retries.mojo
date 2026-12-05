"""Retry an idempotent scripted read within one deadline; retain final diagnostics."""
from fp.callables import OnceThunk, OnceUnary
from fp.data import Result
from fp.effects import EffectFailure, Outcome
from fp.effects.async_runtime import IO, Duration, Ref, TestControl
from async_races import complete, value, error_code, Emit
from std.testing import assert_equal, assert_true


comptime TRANSIENT = 10
comptime PERMANENT = 20
comptime CLEANUP = 30
comptime DEADLINE = 40
comptime INVALID_POLICY = 50
comptime ReadResult = Result[Int, EffectFailure[Int]]


@fieldwise_init
struct Endpoint(Copyable):
    # Test double for an idempotent read; calls is observation, not retry state.
    var calls: Ref[Int]
    var fail_until: Int
    var code: Int
    var cancel: Bool
    var bad_cleanup: Bool


def endpoint(fail_until: Int, code: Int = TRANSIENT, cancel: Bool = False, bad_cleanup: Bool = False) -> Endpoint:
    return Endpoint(Ref(0), fail_until, code, cancel, bad_cleanup)


def increment(var count: Int) -> Tuple[Int, Int]:
    return (count + 1, count + 1)


@fieldwise_init
struct Reply(OnceUnary):
    var endpoint: Endpoint
    comptime Arg = Int
    comptime Out = IO[Int, Int]

    def call_once(deinit self, var attempt: Int) -> Self.Out:
        var reply: Self.Out
        if self.endpoint.cancel:
            reply = IO[NoneType, Int].canceled().map(Emit(0))
        elif attempt <= self.endpoint.fail_until:
            reply = Self.Out.raise_error(self.endpoint.code)
        else:
            reply = Self.Out.pure(42)
        if self.endpoint.bad_cleanup:
            return reply^.guarantee(IO[NoneType, Int].raise_error(CLEANUP))
        return reply^


def attempt(source: Endpoint) -> IO[Int, Int]:
    return source.calls.modify[Int, Int](increment).flat_map(Reply(source.copy()))


def success_is_not_retryable(value: Int) -> Bool:
    return False


def retryable(failure: EffectFailure[Int]) -> Bool:
    return not failure.canceled and len(failure.errors) == 1 and failure.errors.first() == TRANSIENT


@fieldwise_init
struct Retry(OnceThunk):
    var endpoint: Endpoint
    var remaining: Int
    var backoff: Duration
    comptime Out = IO[ReadResult, Int]

    def call_once(deinit self) -> Self.Out:
        return attempt(self.endpoint).attempt().flat_map(
            Decide(self.endpoint^, self.remaining, self.backoff^)
        )


@fieldwise_init
struct Decide(OnceUnary):
    var endpoint: Endpoint
    var remaining: Int
    var backoff: Duration
    comptime Arg = ReadResult
    comptime Out = IO[ReadResult, Int]

    def call_once(deinit self, var result: ReadResult) -> Self.Out:
        if self.remaining == 1 or not result.fold(success_is_not_retryable, retryable):
            return Self.Out.pure(result^)
        # Only this explicitly retryable failure is replaced by a later attempt.
        var pause = self.backoff.copy()
        return Self.Out.defer(Retry(self.endpoint^, self.remaining - 1, self.backoff^)).delay_by(pause)


def read_with_retry(var source: Endpoint, attempts: Int, backoff: Duration, budget: Duration) -> IO[ReadResult, Int]:
    if attempts < 1:
        return IO[ReadResult, Int].raise_error(INVALID_POLICY)
    return IO[ReadResult, Int].defer(Retry(source^, attempts, backoff.copy())).timeout_after(
        budget, IO[ReadResult, Int].raise_error(DEADLINE)
    )


def stored_failure(var result: ReadResult) raises -> EffectFailure[Int]:
    assert_true(result.is_err())
    var stored = result^.swap().to_optional()
    return stored.take()


def check_outcomes() raises:
    var backoff = Duration.seconds(1)
    var budget = Duration.seconds(20)
    var success = endpoint(2)
    var result = value(complete(read_with_retry(success.copy(), 4, backoff, budget)))
    assert_true(result.is_ok())
    var answer = result^.to_optional()
    assert_equal(answer.take(), 42)
    assert_equal(value(complete(success.calls.get[Int]())), 3)

    var permanent = endpoint(99, PERMANENT)
    var failure = stored_failure(value(complete(read_with_retry(permanent.copy(), 4, backoff, budget))))
    assert_equal(failure.errors.first(), PERMANENT)
    assert_equal(value(complete(permanent.calls.get[Int]())), 1)

    var exhausted = endpoint(99)
    var last = stored_failure(value(complete(read_with_retry(exhausted.copy(), 2, backoff, budget))))
    assert_equal(last.errors.first(), TRANSIENT)
    assert_equal(value(complete(exhausted.calls.get[Int]())), 2)

    var bad = endpoint(99, bad_cleanup=True)
    var combined = stored_failure(value(complete(read_with_retry(bad.copy(), 4, backoff, budget))))
    assert_equal(combined.canceled, False)
    assert_equal(combined^.into_errors().into_list(), [TRANSIENT, CLEANUP])
    assert_equal(value(complete(bad.calls.get[Int]())), 1)

    var canceled = endpoint(0, cancel=True)
    var canceled_outcome = complete(read_with_retry(canceled.copy(), 4, backoff, budget))
    assert_equal(Bool(canceled_outcome), False)
    assert_equal(value(complete(canceled.calls.get[Int]())), 1)

    var dirty_cancel = endpoint(0, cancel=True, bad_cleanup=True)
    var dirty = complete(read_with_retry(dirty_cancel.copy(), 4, backoff, budget))
    assert_true(Bool(dirty))
    var native_result = dirty.take()
    var stored = native_result^.swap().to_optional()
    var cancel_failure = stored.take()
    assert_equal(cancel_failure.canceled, True)
    assert_equal(cancel_failure.errors.first(), CLEANUP)
    assert_equal(value(complete(dirty_cancel.calls.get[Int]())), 1)

    var invalid = endpoint(0)
    assert_equal(error_code(complete(read_with_retry(invalid.copy(), 0, backoff, budget))), INVALID_POLICY)
    assert_equal(value(complete(invalid.calls.get[Int]())), 0)


def check_budget_and_backoff_cancel() raises:
    var backoff = Duration.seconds(3)
    var budget = Duration.seconds(5)
    var source = endpoint(99)
    var control = TestControl(read_with_retry(source.copy(), 100, backoff, budget))
    var start = control.now()
    control.tick_all()
    var elapsed = control.now().since(start).to_nanoseconds()
    var completed = control.is_completed()
    var outcome = control^.results()
    assert_true(completed)
    assert_equal(error_code(outcome^), DEADLINE)
    assert_equal(elapsed, 5_000_000_000)
    assert_equal(value(complete(source.calls.get[Int]())), 2)

    var waiting = endpoint(99)
    var cancel_control = TestControl(read_with_retry(waiting.copy(), 100, backoff, budget))
    cancel_control.tick()
    var initially_completed = cancel_control.is_completed()
    cancel_control.request_cancel()
    cancel_control.tick_all()
    var canceled_outcome = cancel_control^.results()
    assert_equal(initially_completed, False)
    assert_equal(Bool(canceled_outcome), False)
    assert_equal(value(complete(waiting.calls.get[Int]())), 1)


def main() raises:
    check_outcomes()
    check_budget_and_backoff_cancel()
