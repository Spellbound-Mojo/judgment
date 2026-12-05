"""Explicit race policies, a first-success report, and timeouts that drain cleanup."""
from fp.callables import OnceUnary
from fp.data import Left, Right
from fp.effects import EffectFailure, Outcome
from fp.effects.async_runtime import IO, Duration, Poll, RacePairResult, RaceResult, RaceWinner, Ref, TestControl
from fp.functions import pipeline
from std.testing import assert_equal, assert_true


@fieldwise_init
struct Emit(OnceUnary):
    var value: Int
    comptime Arg = NoneType
    comptime Out = Int

    def call_once(deinit self, var unit: NoneType) -> Int:
        return self.value


@fieldwise_init
struct Reject(OnceUnary):
    var code: Int
    comptime Arg = NoneType
    comptime Out = IO[Int, Int]

    def call_once(deinit self, var unit: NoneType) -> Self.Out:
        return IO[Int, Int].raise_error(self.code)


def later(seconds: Int, result: Int) raises -> IO[Int, Int]:
    return IO[NoneType, Int].sleep(Duration.seconds(seconds)).map(Emit(result))


def fail_later(seconds: Int, code: Int) raises -> IO[Int, Int]:
    return IO[NoneType, Int].sleep(Duration.seconds(seconds)).flat_map(Reject(code))


def cancel_now(var unit: NoneType) -> IO[Int, Int]:
    return IO[NoneType, Int].canceled().map(Emit(0))


def cancel_later(seconds: Int) raises -> IO[Int, Int]:
    return IO[NoneType, Int].sleep(Duration.seconds(seconds)).flat_map(cancel_now)


@fieldwise_init
struct Masked(OnceUnary):
    var program: IO[Int, Int]
    comptime Arg = Poll[Int]
    comptime Out = IO[Int, Int]

    def call_once(deinit self, var poll: Poll[Int]) -> Self.Out:
        # Test a short masked region, not a recommended wrapper for whole jobs.
        return self.program^


def increment(var value: Int) -> Int:
    return value + 1


@fieldwise_init
struct MarkCleaned(OnceUnary):
    var count: Ref[Int]
    comptime Arg = NoneType
    comptime Out = IO[NoneType, Int]

    def call_once(deinit self, var unit: NoneType) -> Self.Out:
        return self.count.update[Int](increment)


def complete[T: Movable & Deinitable](var program: IO[T, Int]) raises -> Outcome[T, Int]:
    var control = TestControl(program^)
    control.tick_all()
    var completed = control.is_completed()
    if not completed:
        control.request_cancel()
        control.tick_all()
    var outcome = control^.results()
    assert_true(completed, "unexpected pending program")
    return outcome^


def value[T: Movable & Deinitable](var outcome: Outcome[T, Int]) raises -> T:
    # Assertions and partial extraction below are test helpers only.
    assert_true(Bool(outcome))
    var result = outcome.take()
    assert_true(result.is_ok())
    var success = result^.to_optional()
    return success.take()


def some(value: Int) -> Optional[Int]:
    return Optional(value)


def absent(errors: EffectFailure[Int]) -> Optional[Int]:
    return None


def success_value(outcome: Outcome[Int, Int]) -> Optional[Int]:
    if not outcome:
        return None
    return outcome.value().fold(some, absent)


def error_code[T: Movable & Deinitable](var outcome: Outcome[T, Int]) raises -> Int:
    assert_true(Bool(outcome))
    var result = outcome.take()
    assert_true(result.is_err())
    var stored = result^.swap().to_optional()
    var errors = stored.take()
    assert_equal(len(errors.errors), 1)
    return errors.errors.first()


@fieldwise_init
struct FirstSuccessReport(Movable):
    # Completion order, not source order. Keep all failures/cancellation flags.
    var first: Outcome[Int, Int]
    var second: Outcome[Int, Int]


@fieldwise_init
struct CollectOutcomes(OnceUnary):
    var first: Outcome[Int, Int]
    comptime Arg = Outcome[Int, Int]
    comptime Out = FirstSuccessReport

    def call_once(deinit self, var second: Self.Arg) -> Self.Out:
        return FirstSuccessReport(self.first^, second^)


def settle(var pair: RacePairResult[Int, Int, Int]) -> IO[FirstSuccessReport, Int]:
    comptime Winner = RaceWinner[Int, Int, Int]
    var winner: Winner
    # This closed Left/Right result contains an owned fiber. Guarded unwrap moves
    # it out; a borrowing fp.match clause cannot transfer that ownership.
    if pair.isa[Left[Winner]]():
        winner = pair^.unwrap[Left[Winner]]().into_payload()
    else:
        winner = pair^.unwrap[Right[Winner]]().into_payload()
    var first = winner.take_outcome()
    var other = winner^.into_loser()
    if first and first.value().is_ok():
        var stop = other.cancel()
        var joined = other^.join().map(CollectOutcomes(first^))
        return pipeline(stop^).product_r(joined^).get()
    # A rejected/canceled candidate must not cancel a still-promising candidate.
    return other^.join().map(CollectOutcomes(first^))


def first_success_report(var left: IO[Int, Int], var right: IO[Int, Int]) -> IO[FirstSuccessReport, Int]:
    return left^.race_pair(right^).flat_map(settle)


def selected(report: FirstSuccessReport) -> Optional[Int]:
    var first = success_value(report.first)
    if first:
        return first^
    return success_value(report.second)


def race_value(var result: RaceResult[Int, Int]) -> Int:
    if result.isa[Left[Int]]():
        return result^.unwrap[Left[Int]]().into_payload()
    return result^.unwrap[Right[Int]]().into_payload()


def check_races() raises:
    # Neither built-in race waits past a failure to search for success.
    assert_equal(error_code(complete(fail_later(1, 11).race_first(later(2, 42)))), 11)
    assert_equal(error_code(complete(fail_later(1, 11).race(later(2, 42)))), 11)

    # A masked peer can survive the cancellation request during draining.
    var survives = IO[Int, Int].uncancelable(Masked(later(2, 42)))
    var preferred = complete(cancel_later(1).race(survives^))
    assert_equal(race_value(value(preferred^)), 42)
    var ignored = IO[Int, Int].uncancelable(Masked(later(2, 42)))
    var first = complete(cancel_later(1).race_first(ignored^))
    assert_equal(Bool(first), False)

    var recovered = value(complete(first_success_report(fail_later(1, 11), later(2, 42))))
    var recovered_value = selected(recovered)
    assert_equal(recovered_value.take(), 42)
    assert_true(recovered.first.value().is_err())
    var none = value(complete(first_success_report(fail_later(1, 11), fail_later(2, 12))))
    assert_equal(Bool(selected(none)), False)
    assert_true(none.first.value().is_err())
    assert_true(none.second.value().is_err())

    var cleaned = Ref(0)
    var loser = IO[Int, Int].never().guarantee(cleaned.update[Int](increment))
    var report = value(complete(first_success_report(later(1, 9), loser^)))
    var report_value = selected(report)
    assert_equal(report_value.take(), 9)
    assert_equal(Bool(report.second), False)
    assert_equal(value(complete(cleaned.get[Int]())), 1)

    var bad_cleanup = IO[Int, Int].never().guarantee(IO[NoneType, Int].raise_error(77))
    var diagnostic = value(complete(first_success_report(later(1, 9), bad_cleanup^)))
    var diagnostic_value = selected(diagnostic)
    assert_equal(diagnostic_value.take(), 9)
    assert_true(diagnostic.second.value().is_err())
    # A selected value does not make cleanup failure disappear from the report.

    var parent_cleaned = Ref(0)
    var left = IO[Int, Int].never().guarantee(parent_cleaned.update[Int](increment))
    var right = IO[Int, Int].never().guarantee(parent_cleaned.update[Int](increment))
    var parent = TestControl(first_success_report(left^, right^))
    parent.tick()
    var initially_completed = parent.is_completed()
    parent.request_cancel()
    parent.tick_all()
    var completed = parent.is_completed()
    var canceled_outcome = parent^.results()
    assert_equal(initially_completed, False)
    assert_true(completed)
    assert_equal(Bool(canceled_outcome), False)
    assert_equal(value(complete(parent_cleaned.get[Int]())), 2)


def check_timeouts() raises:
    var cleaned = Ref(0)
    var cleanup_time = Duration.seconds(2)
    var timeout = Duration.seconds(5)
    var cleanup = IO[NoneType, Int].sleep(cleanup_time).flat_map(MarkCleaned(cleaned.copy()))
    var source = IO[Int, Int].never().guarantee(cleanup^)
    var control = TestControl(source^.timeout_to(timeout, cleaned.get[Int]()))
    control.tick()
    control.advance_and_tick(timeout)
    var at_deadline = control.is_completed()
    control.advance_and_tick(cleanup_time)
    var after_cleanup = control.is_completed()
    if not after_cleanup:
        control.request_cancel()
        control.tick_all()
    var outcome = control^.results()
    assert_equal(at_deadline, False)
    assert_true(after_cleanup)
    assert_equal(value(outcome^), 1)

    var survives = IO[Int, Int].uncancelable(Masked(later(2, 42)))
    assert_equal(value(complete(survives^.timeout_to(Duration.seconds(1), IO[Int, Int].pure(7)))), 42)
    var ignored = IO[Int, Int].uncancelable(Masked(later(2, 42)))
    assert_equal(value(complete(ignored^.timeout_after(Duration.seconds(1), IO[Int, Int].pure(7)))), 7)
    var bad = IO[Int, Int].never().guarantee(IO[NoneType, Int].raise_error(77))
    assert_equal(error_code(complete(bad^.timeout_to(Duration.seconds(1), IO[Int, Int].pure(7)))), 77)


def main() raises:
    check_races()
    check_timeouts()
