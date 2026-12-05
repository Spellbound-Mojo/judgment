"""A controlled callback adapter: withdrawal, late/duplicate delivery and ownership."""
from fp.callables import OnceThunk, OnceUnary
from fp.data import Result, Ok
from fp.effects import EffectFailure, Outcome
from fp.effects.async_runtime import IO, Completion, IORuntimeConfig, Profile, TestControl, run
from async_races import value
from std.atomic import Atomic
from std.ffi import external_call
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true


def thread_id() -> UInt64:
    # Test instrumentation for this example's qualified POSIX host.
    return external_call["pthread_self", UInt64]()


@fieldwise_init
struct Payload(Movable):
    var stamp: Int
    var destroyed: ArcPointer[Atomic[Int]]

    def __deinit__(deinit self):
        _ = self.destroyed[].fetch_add(1)


def offered(stamp: Int, destroyed: ArcPointer[Atomic[Int]]) -> Outcome[Payload, Int]:
    return Optional(Result[Payload, EffectFailure[Int]](Ok(Payload(stamp, destroyed.copy()))))


struct FakeApi(Movable):
    # Test harness ONLY: registration, withdrawal and slot access stay on the
    # TestControl thread. Foreign delivery receives a separate Completion copy.
    var saved: Optional[Completion[Payload, Int]]
    var registrations: Int
    var withdrawals: Int

    def __init__(out self):
        self.saved = None
        self.registrations = 0
        self.withdrawals = 0


@fieldwise_init
struct Register(OnceUnary):
    var api: ArcPointer[FakeApi]
    var destroyed: ArcPointer[Atomic[Int]]
    var fail: Bool
    var immediate: Bool
    comptime Arg = Completion[Payload, Int]
    comptime Out = NoneType
    comptime Error = Int

    def call_once(deinit self, var done: Self.Arg) raises Int -> NoneType:
        self.api[].registrations += 1
        self.api[].saved = Optional(done.copy())
        if self.immediate:
            _ = done.complete(offered(7, self.destroyed))
        if self.fail:
            raise 70
        return None


@fieldwise_init
struct Withdraw(OnceThunk):
    var api: ArcPointer[FakeApi]
    var fail: Bool
    comptime Out = NoneType
    comptime Error = Int

    def call_once(deinit self) raises Int -> NoneType:
        self.api[].withdrawals += 1
        # Retain the harness's saved Completion to simulate a stale delivery.
        # A real adapter unregisters/drains the native source here.
        if self.fail:
            raise 80
        return None


def bridge(api: ArcPointer[FakeApi], destroyed: ArcPointer[Atomic[Int]], registration_fails: Bool = False, withdrawal_fails: Bool = False, immediate: Bool = False) -> IO[Payload, Int]:
    return IO[Payload, Int].async(
        Register(api.copy(), destroyed.copy(), registration_fails, immediate),
        IO[NoneType, Int].delay(Withdraw(api.copy(), withdrawal_fails)),
    )


@fieldwise_init
struct Deliver(OnceThunk):
    var done: Completion[Payload, Int]
    var destroyed: ArcPointer[Atomic[Int]]
    var stamp: Int
    comptime Out = Tuple[Bool, Int, UInt64]

    def call_once(deinit self) -> Self.Out:
        var admitted = self.done.complete(offered(self.stamp, self.destroyed))
        # Rejected payload destruction must finish before complete returns.
        return (admitted, self.destroyed[].load(), thread_id())


def deliver(done: Completion[Payload, Int], destroyed: ArcPointer[Atomic[Int]], stamp: Int) -> Outcome[Tuple[Bool, Int, UInt64], Int]:
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    return run(IO[Tuple[Bool, Int, UInt64], Int].blocking(Deliver(done.copy(), destroyed.copy(), stamp)), config)


def consume(var payload: Payload) -> Int:
    return payload.stamp


def check_success_and_duplicate() raises:
    var api = ArcPointer(FakeApi())
    var destroyed = ArcPointer(Atomic(Int(0)))
    var caller = thread_id()
    var control = TestControl(bridge(api, destroyed))
    control.tick()
    var initially_completed = control.is_completed()
    var done = api[].saved.value().copy()
    var first = deliver(done, destroyed, 1)
    var duplicate = deliver(done, destroyed, 2)
    control.tick_all()
    var outcome = control^.results()
    assert_equal(initially_completed, False)
    var admitted = value(first^)
    var rejected = value(duplicate^)
    assert_equal(admitted[0], True)
    assert_equal(admitted[1], 0)
    assert_true(admitted[2] != caller)
    assert_equal(rejected[0], False)
    assert_equal(rejected[1], 1)
    assert_true(rejected[2] != caller)
    assert_equal(api[].registrations, 1)
    assert_equal(api[].withdrawals, 1)
    assert_equal(consume(value(outcome^)), 1)
    assert_equal(destroyed[].load(), 2)


def check_cancel(admit_before_cancel: Bool, withdrawal_fails: Bool = False) raises:
    var api = ArcPointer(FakeApi())
    var destroyed = ArcPointer(Atomic(Int(0)))
    var control = TestControl(bridge(api, destroyed, withdrawal_fails=withdrawal_fails))
    control.tick()
    var done = api[].saved.value().copy()
    var admitted = False
    if admit_before_cancel:
        admitted = done.complete(offered(3, destroyed))
    control.request_cancel()
    control.tick_all()
    var outcome = control^.results()
    if withdrawal_fails:
        var result = outcome.take()
        var stored = result^.swap().to_optional()
        var failure = stored.take()
        assert_equal(failure.canceled, True)
        assert_equal(failure.errors.first(), 80)
    else:
        assert_equal(Bool(outcome), False)
    assert_equal(admitted, admit_before_cancel)
    assert_equal(api[].withdrawals, 1)
    var late = value(deliver(done, destroyed, 4))
    assert_equal(late[0], False)
    assert_equal(late[1], 2 if admit_before_cancel else 1)


def check_failures(registration_fails: Bool, withdrawal_fails: Bool, immediate: Bool) raises:
    var api = ArcPointer(FakeApi())
    var destroyed = ArcPointer(Atomic(Int(0)))
    var control = TestControl(bridge(api, destroyed, registration_fails, withdrawal_fails, immediate))
    control.tick_all()
    var outcome = control^.results()
    assert_equal(api[].withdrawals, 1)
    assert_equal(destroyed[].load(), 1 if immediate else 0)
    var result = outcome.take()
    assert_true(result.is_err())
    var stored = result^.swap().to_optional()
    var failure = stored.take()
    var expected = List[Int]()
    if registration_fails:
        expected.append(70)
    if withdrawal_fails:
        expected.append(80)
    assert_equal(failure^.into_errors().into_list(), expected)


def check_unopened() raises:
    var api = ArcPointer(FakeApi())
    var destroyed = ArcPointer(Atomic(Int(0)))
    var control = TestControl(bridge(api, destroyed))
    control.request_cancel()
    control.tick_all()
    var outcome = control^.results()
    assert_equal(Bool(outcome), False)
    assert_equal(api[].registrations, 0)
    assert_equal(api[].withdrawals, 0)


def main() raises:
    check_success_and_duplicate()
    check_cancel(False)
    check_cancel(True)
    check_cancel(False, True)
    check_failures(True, False, False)
    check_failures(False, True, True)
    check_failures(True, True, True)
    check_unopened()
