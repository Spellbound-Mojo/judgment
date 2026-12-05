"""Bound active jobs and release owned scopes on success, error and cancellation."""
from fp.algebra import par_traverse_n
from fp.callables import OnceUnary, Unary
from fp.effects import EffectFailure, Outcome, assert_thread_transferable, fold_outcome
from fp.effects.async_runtime import IO, IORuntimeConfig, Profile, Ref, Resource, run
from std.testing import assert_equal, assert_true


@fieldwise_init
struct Counts(Copyable):
    var active: Int
    var peak: Int
    var acquired: Int
    var released: Int


def enter(var counts: Counts) -> Counts:
    counts.active += 1
    counts.peak = max(counts.peak, counts.active)
    counts.acquired += 1
    return counts^


def leave(var counts: Counts) -> Counts:
    counts.active -= 1
    counts.released += 1
    return counts^


@fieldwise_init
struct Lease(Movable):
    var value: Int
    var counts: Ref[Counts]


@fieldwise_init
struct Acquired(OnceUnary):
    var value: Int
    var counts: Ref[Counts]
    comptime Arg = NoneType
    comptime Out = Lease

    def call_once(deinit self, var unit: NoneType) -> Lease:
        return Lease(self.value, self.counts^)


def release(lease: Lease) -> IO[NoneType, Int]:
    return lease.counts.update[Int](leave)


@fieldwise_init
struct Square(OnceUnary):
    var value: Int
    comptime Arg = NoneType
    comptime Out = Int

    def call_once(deinit self, var unit: NoneType) -> Int:
        return self.value * self.value


def use(lease: Lease) -> IO[Int, Int]:
    return IO[NoneType, Int].cede().map(Square(lease.value))


def fail(lease: Lease) -> IO[Int, Int]:
    return IO[Int, Int].raise_error(9)


def cancel(lease: Lease) -> IO[Int, Int]:
    return IO[NoneType, Int].canceled().map(Square(lease.value))


def resource(value: Int, counts: Ref[Counts]) -> Resource[Lease, Int]:
    var acquire = counts.update[Int](enter).map(Acquired(value, counts.copy()))
    # Resource masks the acquire/register handoff and owns the release action.
    return Resource[Lease, Int].make(acquire^, release)


@fieldwise_init
struct StartJobs(Unary, Copyable):
    var counts: Ref[Counts]
    comptime Arg = Int
    comptime Out = IO[Int, Int]
    comptime Error = Never

    def call(self, var value: Int) -> IO[Int, Int]:
        return resource(value, self.counts).use(use)


def value[T: Movable & Deinitable](var outcome: Outcome[T, Int]) raises -> T:
    # Test-only assertion helper; expected failure paths use fold_outcome below.
    assert_true(Bool(outcome), "unexpected cancellation")
    var success = outcome.take().to_optional()
    assert_true(Bool(success), "unexpected failure")
    return success.take()


def success_tag(var result: Int) -> Int:
    return result


def failure_tag(var errors: EffectFailure[Int]) -> Int:
    return -errors.errors.first()


def canceled_tag() -> Int:
    return -2


def check_profile(config: IORuntimeConfig) raises:
    var counts = Ref(Counts(0, 0, 0, 0))
    var jobs = par_traverse_n(2, List[Int]([5, 6, 7, 8]), StartJobs(counts.copy()))
    var results = value(run(jobs^, config))
    assert_equal(len(results), 4)
    for i in range(4):
        # Result order is input order, regardless of scheduling order.
        assert_equal(results[i], (5 + i) * (5 + i))
    var completed = value(run(counts.get[Int](), config))
    assert_equal(completed.active, 0)
    assert_equal(completed.acquired, 4)
    assert_equal(completed.released, 4)
    assert_true(completed.peak >= 1 and completed.peak <= 2)

    var failed = run(resource(1, counts).use(fail), config)
    assert_equal(fold_outcome(failed^, success_tag, failure_tag, canceled_tag), -9)
    var canceled = run(resource(1, counts).use(cancel), config)
    assert_equal(fold_outcome(canceled^, success_tag, failure_tag, canceled_tag), -2)
    var final = value(run(counts.get[Int](), config))
    assert_equal(final.active, 0)
    assert_equal(final.acquired, 6)
    assert_equal(final.released, 6)


def main() raises:
    assert_thread_transferable[StartJobs]()
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    check_profile(config)
    config.profile = Profile.work_stealing(2)
    check_profile(config)
