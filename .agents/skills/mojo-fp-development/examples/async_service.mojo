"""A configuration-only service builds independent IO with owned request buffers."""
from fp.callables import OnceThunk, OnceUnary
from fp.data import ok
from fp.effects import Outcome, assert_thread_transferable
from fp.effects.async_runtime import IO, IORuntimeConfig, Profile, run
from std.testing import assert_equal, assert_true


@fieldwise_init
struct Batch(Movable):
    var request_id: Int
    var values: List[Int]


@fieldwise_init
struct InvalidBatch(Movable):
    var request_id: Int
    var size: Int


comptime BatchIO = IO[Batch, InvalidBatch]


def acceptable(batch: Batch) -> Bool:
    # Bound this teaching example's native callback; larger work needs chunks.
    return 1 <= len(batch.values) <= 64


def invalid(batch: Batch) -> InvalidBatch:
    return InvalidBatch(batch.request_id, len(batch.values))


def normalize(var batch: Batch, floor: Int) -> Batch:
    # Pure with respect to the caller: the buffer has one owner.
    for ref value in batch.values:
        value = max(value, floor)
    return batch^


@fieldwise_init
struct Normalize(OnceThunk):
    var batch: Batch
    var floor: Int
    comptime Out = Batch

    def call_once(deinit self) -> Batch:
        return normalize(self.batch^, self.floor)


@fieldwise_init
struct Schedule(OnceUnary):
    var floor: Int
    comptime Arg = Batch
    comptime Out = BatchIO

    def call_once(deinit self, var batch: Batch) -> BatchIO:
        return BatchIO.delay(Normalize(batch^, self.floor))


def reject(var error: InvalidBatch) -> BatchIO:
    return BatchIO.raise_error(error^)


def prepare(var batch: Batch, floor: Int) -> BatchIO:
    # Validation is pure and immediate; normalization runs when IO is executed.
    return ok[InvalidBatch](batch^).ensure(acceptable, invalid).fold_owned(
        Schedule(floor), reject
    )


@fieldwise_init
struct Processor(Movable):
    # Configuration only. No current request, scratch, last result or fiber.
    var floor: Int

    def submit(self, var batch: Batch) -> BatchIO:
        # Snapshot one scalar. The returned IO retains neither self nor a loan.
        return prepare(batch^, self.floor)


def build_pair(var left: Batch, var right: Batch) -> IO[Tuple[Batch, Batch], InvalidBatch]:
    var service = Processor(0)
    return service.submit(left^).both(service.submit(right^))


def value[T: Movable & Deinitable](var outcome: Outcome[T, InvalidBatch]) raises -> T:
    # Test-only extraction; library callers handle success, failure and cancel.
    assert_true(Bool(outcome))
    var result = outcome.take()
    assert_true(result.is_ok())
    var success = result^.to_optional()
    return success.take()


def check_profile(config: IORuntimeConfig) raises:
    var left = Batch(10, List[Int]([-4, 2, 7]))
    var right = Batch(20, List[Int]([8, -3]))
    var left_storage = Int(left.values.unsafe_ptr())
    var right_storage = Int(right.values.unsafe_ptr())
    var program = build_pair(left^, right^)
    # The service in build_pair is already gone; only operation data remains.
    var outputs = value(run(program^, config))
    assert_equal(outputs[0].request_id, 10)
    assert_equal(outputs[1].request_id, 20)
    assert_equal(outputs[0].values, [0, 2, 7])
    assert_equal(outputs[1].values, [8, 0])
    assert_equal(Int(outputs[0].values.unsafe_ptr()), left_storage)
    assert_equal(Int(outputs[1].values.unsafe_ptr()), right_storage)

    # Configuration mutation here is sequential, before either program runs.
    var service = Processor(0)
    var first = service.submit(Batch(30, List[Int]([-1, 2])))
    service.floor = 5
    var second = service.submit(Batch(40, List[Int]([-1, 2])))
    var snapshots = value(run(first^.both(second^), config))
    assert_equal(snapshots[0].values, [0, 2])
    assert_equal(snapshots[1].values, [5, 5])

    for size in List[Int]([0, 65]):
        var invalid_values = List[Int]()
        for _ in range(size):
            invalid_values.append(-1)
        var failed = run(service.submit(Batch(50, invalid_values^)), config)
        assert_true(Bool(failed))
        var result = failed.take()
        assert_true(result.is_err())
        var stored = result^.swap().to_optional()
        var failure = stored.take()
        assert_equal(len(failure.errors), 1)
        assert_equal(failure.errors.first().request_id, 50)
        assert_equal(failure.errors.first().size, size)
        assert_equal(failure.canceled, False)
    var after_failure = value(run(service.submit(Batch(60, List[Int]([3]))), config))
    assert_equal(after_failure.values, [5])

    var maximum = List[Int]()
    for _ in range(64):
        maximum.append(-1)
    var boundary = value(run(service.submit(Batch(70, maximum^)), config))
    assert_equal(len(boundary.values), 64)
    for element in boundary.values:
        assert_equal(element, 5)


def main() raises:
    comptime assert not conforms_to(Batch, Copyable)
    assert_thread_transferable[Normalize]()
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    check_profile(config)
    config.profile = Profile.work_stealing(2)
    check_profile(config)
