"""Fresh resource loans, suspended release, and exact failure/cancellation exits."""
from fp.callables import OnceThunk
from fp.data import Result, Ok, Err, NonEmptyList
from fp.effects import EffectFailure, ExitCase, IOContext
from fp.effects.async_runtime import IO, Resource, TestControl
from fp.effects.async_runtime.protocols import ScopedMachine, CleanupMachine, Signal, Step, Wait
from std.atomic import Atomic
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true


struct Ledger(Movable):
    # Test instrumentation, independent of the scoped resource's lifetime.
    var acquired: Atomic[Int]
    var reads: Atomic[Int]
    var released: Atomic[Int]
    var destroyed: Atomic[Int]
    var exit_tag: Atomic[Int]

    def __init__(out self):
        self.acquired = Atomic(Int(0))
        self.reads = Atomic(Int(0))
        self.released = Atomic(Int(0))
        self.destroyed = Atomic(Int(0))
        self.exit_tag = Atomic(Int(0))


@fieldwise_init
struct Buffer(Movable):
    var values: List[Int]
    var ledger: ArcPointer[Ledger]

    def __deinit__(deinit self):
        _ = self.ledger[].destroyed.fetch_add(1)


@fieldwise_init
struct Acquire(OnceThunk):
    var ledger: ArcPointer[Ledger]
    var fail: Bool
    comptime Out = Buffer
    comptime Error = Int

    def call_once(deinit self) raises Int -> Buffer:
        if self.fail:
            raise 10
        _ = self.ledger[].acquired.fetch_add(1)
        return Buffer(List[Int]([2, 4]), self.ledger^)


@fieldwise_init
struct Scan(ScopedMachine):
    var position: Int
    var total: Int
    var fail: Bool
    var park: Bool
    comptime Input = Buffer
    comptime Value = Int
    comptime Error = Int

    def poll[p: ImmOrigin](mut self, ref[p] buffer: Buffer, context: IOContext[Int]) -> Step[Int, Int]:
        if context.canceled():
            return .ready(None)
        if self.park:
            return .pending(Wait.never())
        if self.position < len(buffer.values):
            self.total += buffer.values[self.position]
            self.position += 1
            _ = buffer.ledger[].reads.fetch_add(1)
            return .pending(Wait())
        if self.fail:
            return .ready(Optional(Result[Int, EffectFailure[Int]](Err(EffectFailure(NonEmptyList(11), False)))))
        return .ready(Optional(Result[Int, EffectFailure[Int]](Ok(self.total))))


@fieldwise_init
struct Release(CleanupMachine):
    var gate: Signal
    var observed: Optional[UInt64]
    var fail: Bool
    comptime Input = Buffer
    comptime Error = Int

    def poll[p: ImmOrigin](mut self, ref[p] buffer: Buffer, exit: ExitCase[Int], context: IOContext[Int]) -> Step[NoneType, Int]:
        if not self.observed:
            self.observed = Optional(self.gate.revision())
        if self.gate.revision() == self.observed.value():
            return .pending(Wait.changed(self.gate, self.observed.value()))
        _ = buffer.ledger[].released.fetch_add(1)
        buffer.ledger[].exit_tag.store(100 if exit.is_success() else 200 if exit.is_error() else 300)
        if self.fail:
            return .ready(Optional(Result[NoneType, EffectFailure[Int]](Err(EffectFailure(NonEmptyList(12), False)))))
        return .ready(Optional(Result[NoneType, EffectFailure[Int]](Ok(NoneType()))))


def check(acquire_fails: Bool, body_fails: Bool, release_fails: Bool, cancel: Bool) raises:
    var ledger = ArcPointer(Ledger())
    var gate = Signal()
    var resource = Resource[Buffer, Int].make_case(
        IO[Buffer, Int].delay(Acquire(ledger.copy(), acquire_fails)),
        Release(gate.copy(), None, release_fails),
    )
    var control = TestControl(resource^.use_scoped(Scan(0, 0, body_fails, cancel)))
    control.tick()
    if cancel:
        control.request_cancel()
        control.tick()
    var before_release = control.is_completed()
    var destroyed_before_release = ledger[].destroyed.load()
    gate.notify()
    control.tick_all()
    var completed = control.is_completed()
    var outcome = control^.results()
    assert_true(completed)
    assert_equal(before_release, acquire_fails)
    assert_equal(destroyed_before_release, 0)
    assert_equal(ledger[].acquired.load(), 0 if acquire_fails else 1)
    assert_equal(ledger[].released.load(), 0 if acquire_fails else 1)
    assert_equal(ledger[].destroyed.load(), 0 if acquire_fails else 1)
    if acquire_fails or body_fails or release_fails:
        assert_true(Bool(outcome))
        var result = outcome.take()
        assert_true(result.is_err())
        var stored = result^.swap().to_optional()
        var failure = stored.take()
        assert_equal(failure.canceled, cancel)
        var errors = failure^.into_errors().into_list()
        var expected = List[Int]()
        if acquire_fails:
            expected.append(10)
        else:
            if body_fails:
                expected.append(11)
            if release_fails:
                expected.append(12)
        assert_equal(errors, expected)
    elif cancel:
        assert_equal(Bool(outcome), False)
    else:
        var result = outcome.take()
        var stored = result^.to_optional()
        assert_equal(stored.take(), 6)
    if not acquire_fails:
        assert_equal(ledger[].reads.load(), 0 if cancel else 2)
        assert_equal(ledger[].exit_tag.load(), 300 if cancel else 200 if body_fails else 100)


def main() raises:
    comptime assert not conforms_to(Buffer, Copyable)
    check(False, False, False, False)
    check(False, True, False, False)
    check(False, False, True, False)
    check(False, True, True, False)
    check(False, False, False, True)
    check(False, False, True, True)
    check(True, False, True, False)
