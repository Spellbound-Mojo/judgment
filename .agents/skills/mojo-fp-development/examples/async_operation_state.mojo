"""A stateless factory allocates coordinated state separately for each operation."""
from fp.callables import OnceThunk, OnceUnary
from fp.effects import Outcome, assert_thread_transferable
from fp.effects.async_runtime import IO, IORuntimeConfig, Profile, Ref, run
from std.testing import assert_equal, assert_true


def increment(var count: Int) -> Int:
    return count + 1


@fieldwise_init
struct ReadCount(OnceUnary):
    var count: Ref[Int]
    comptime Arg = Tuple[NoneType, NoneType]
    comptime Out = IO[Int, Int]

    def call_once(deinit self, var finished: Self.Arg) -> Self.Out:
        # Int is small and Copyable; Ref.get would copy a large payload too.
        return self.count.get[Int]()


@fieldwise_init
struct FreshCount(OnceThunk):
    comptime Out = IO[Int, Int]

    def call_once(deinit self) -> Self.Out:
        # This factory runs on entry. Each operation receives a new cell.
        var count = Ref(0)
        var children = count.update[Int](increment).both(count.update[Int](increment))
        return children^.flat_map(ReadCount(count^))


def new_operation() -> IO[Int, Int]:
    return IO[Int, Int].defer(FreshCount())


def value[T: Movable & Deinitable](var outcome: Outcome[T, Int]) raises -> T:
    # Test-only extraction; preserve all outcome cases in library interfaces.
    assert_true(Bool(outcome))
    var result = outcome.take()
    assert_true(result.is_ok())
    var success = result^.to_optional()
    return success.take()


def check_profile(config: IORuntimeConfig) raises:
    # Construct both programs before running either. Their children share only
    # their own operation's cell, so both operations must finish with two.
    var first = new_operation()
    var second = new_operation()
    var counts = value(run(first^.both(second^), config))
    assert_equal(counts[0], 2)
    assert_equal(counts[1], 2)
    assert_equal(value(run(new_operation(), config)), 2)


def main() raises:
    assert_thread_transferable[ReadCount]()
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    check_profile(config)
    config.profile = Profile.work_stealing(2)
    check_profile(config)
