"""Bound native chunks, yield between them, and keep one owned buffer."""
from fp.algebra import tail_rec_m
from fp.callables import OnceThunk, OnceUnary, Unary
from fp.data import ControlFlow, Continue, Break
from fp.effects.async_runtime import Async, IO, IORuntimeConfig, Profile, TestControl, run
from async_races import value
from std.atomic import Atomic
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true


comptime CHUNK = 64


@fieldwise_init
struct Work(Movable):
    var values: List[Int]
    var position: Int


def advance(var work: Work) -> Work:
    var stop = work.position + min(CHUNK, len(work.values) - work.position)
    while work.position < stop:
        work.values[work.position] = max(work.values[work.position], 0)
        work.position += 1
    return work^


@fieldwise_init
struct Chunk(OnceUnary):
    var work: Work
    var observed: ArcPointer[Atomic[Int]]
    comptime Arg = NoneType
    comptime Out = ControlFlow[Work, Work]

    def call_once(deinit self, var unit: NoneType) -> Self.Out:
        var next = advance(self.work^)
        _ = self.observed[].fetch_add(1)  # Test-only progress observation.
        if next.position == len(next.values):
            return Self.Out(Break(next^))
        return Self.Out(Continue(next^))


@fieldwise_init
struct NextChunk(Unary):
    var observed: ArcPointer[Atomic[Int]]
    comptime Arg = Work
    comptime Out = IO[ControlFlow[Work, Work], Int]

    def call(self, var work: Work) -> Self.Out:
        return IO[NoneType, Int].cede().map(Chunk(work^, self.observed.copy()))


def compute(var values: List[Int], observed: ArcPointer[Atomic[Int]]) -> IO[Work, Int]:
    return tail_rec_m[Async[Int]](Work(values^, 0), NextChunk(observed.copy()))


@fieldwise_init
struct Finalized(OnceThunk):
    var count: ArcPointer[Atomic[Int]]
    comptime Out = NoneType

    def call_once(deinit self) -> NoneType:
        _ = self.count[].fetch_add(1)
        return None


def check_profile(config: IORuntimeConfig) raises:
    for size in List[Int]([0, 1, 63, 64, 65, 4097]):
        var input = List[Int]()
        for i in range(size):
            input.append(-1 if i % 2 == 0 else i)
        var storage = Int(input.unsafe_ptr())
        var observed = ArcPointer(Atomic(Int(0)))
        var result = value(run(compute(input^, observed), config))
        assert_equal(Int(result.values.unsafe_ptr()), storage)
        assert_equal(result.position, size)
        assert_equal(observed[].load(), max(1, (size + CHUNK - 1) // CHUNK))
        for i in range(size):
            assert_equal(result.values[i], 0 if i % 2 == 0 else i)


def check_cancel() raises:
    var input = List[Int]()
    for _ in range(4096):
        input.append(-1)
    var observed = ArcPointer(Atomic(Int(0)))
    var finalized = ArcPointer(Atomic(Int(0)))
    var config = IORuntimeConfig(cancelation_check_threshold=1, auto_yield_threshold=1)
    var control = TestControl(
        compute(input^, observed).guarantee(IO[NoneType, Int].delay(Finalized(finalized.copy()))), config
    )
    var polls = 0
    while observed[].load() == 0 and not control.is_completed() and polls < 10000:
        _ = control.tick_one()
        polls += 1
    var before_cancel = observed[].load()
    control.request_cancel()
    control.tick_all()
    var completed = control.is_completed()
    var outcome = control^.results()
    assert_true(completed)
    assert_equal(before_cancel, 1)
    assert_equal(observed[].load(), 1)
    assert_equal(Bool(outcome), False)
    assert_equal(finalized[].load(), 1)


def main() raises:
    comptime assert CHUNK > 0
    comptime assert not conforms_to(Work, Copyable)
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    check_profile(config)
    config.profile = Profile.work_stealing(2)
    check_profile(config)
    check_cancel()
