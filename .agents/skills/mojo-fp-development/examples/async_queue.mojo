"""Bounded FIFO, explicit end-of-stream, backpressure and blocked cancellation."""
from fp.callables import OnceUnary
from fp.effects import Outcome
from fp.effects.async_runtime import IO, IORuntimeConfig, Profile, Queue, Ref, TestControl, run
from std.testing import assert_equal, assert_true


@fieldwise_init
struct Offer(OnceUnary):
    var queue: Queue[Optional[Int]]
    var next: Int
    var last: Int
    comptime Arg = NoneType
    comptime Out = IO[NoneType, Int]

    def call_once(deinit self, var unit: NoneType) -> Self.Out:
        if self.next > self.last:
            # One terminal marker for this example's single consumer.
            return self.queue.offer[Int](Optional[Int]())
        return self.queue.offer[Int](Optional(self.next)).flat_map(
            Offer(self.queue^, self.next + 1, self.last)
        )


@fieldwise_init
struct Collect(OnceUnary):
    var queue: Queue[Optional[Int]]
    var values: List[Int]
    comptime Arg = Optional[Int]
    comptime Out = IO[List[Int], Int]

    def call_once(deinit self, var item: Optional[Int]) -> Self.Out:
        if not item:
            return IO[List[Int], Int].pure(self.values^)
        self.values.append(item.take())
        # The next callback owns the same buffer; no prefix copies.
        return self.queue.take[Int]().flat_map(Collect(self.queue^, self.values^))


def increment(var value: Int) -> Int:
    return value + 1


def discard(var value: Int) -> NoneType:
    return None


def value[T: Movable & Deinitable](var outcome: Outcome[T, Int]) raises -> T:
    # Test-only helper; production code must handle all outcome branches.
    assert_true(Bool(outcome), "unexpected cancellation")
    var result = outcome.take()
    assert_true(result.is_ok(), "unexpected failure")
    var success = result^.to_optional()
    return success.take()


def check_pipeline(config: IORuntimeConfig) raises:
    var queue = Queue[Optional[Int]](2)
    var cleaned = Ref(0)
    var producer = IO[NoneType, Int].pure(None).flat_map(Offer(queue.copy(), 1, 4))
    var consumer = queue.take[Int]().flat_map(Collect(queue^, List[Int]()))
    var pair = value(run(
        producer^.guarantee(cleaned.update[Int](increment)).both(
            consumer^.guarantee(cleaned.update[Int](increment))
        ), config
    ))
    # Inspect the tuple in place instead of copying its List out.
    assert_equal(pair[1], [1, 2, 3, 4])
    assert_equal(value(run(cleaned.get[Int](), config)), 2)


def check_backpressure(config: IORuntimeConfig) raises:
    var queue = Queue[Int](1)
    _ = value(run(queue.offer[Int](1), config))
    var control = TestControl(queue.offer[Int](2))
    control.tick()
    var initially_completed = control.is_completed()
    var size = run(queue.size[Int](), config)
    var offered = run(queue.try_offer[Int](3), config)
    var taken = run(queue.take[Int](), config)
    control.tick()
    var completed = control.is_completed()
    if not completed:
        control.request_cancel()
        control.tick_all()
    var outcome = control^.results()
    # TestControl is linear: consume it before an assertion can throw.
    assert_equal(initially_completed, False)
    assert_equal(value(size^), 1)
    var rejected = value(offered^)
    assert_true(Bool(rejected))
    assert_equal(rejected.take(), 3)
    assert_equal(value(taken^), 1)
    assert_true(completed)
    _ = value(outcome^)
    assert_equal(value(run(queue.take[Int](), config)), 2)


def check_blocked_cancel(config: IORuntimeConfig, offering: Bool) raises:
    var queue = Queue[Int](1)
    var cleaned = Ref(0)
    var blocked: IO[NoneType, Int]
    if offering:
        _ = value(run(queue.offer[Int](1), config))
        blocked = queue.offer[Int](2)
    else:
        blocked = queue.take[Int]().map(discard)
    var control = TestControl(blocked^.guarantee(cleaned.update[Int](increment)))
    control.tick()
    var initially_completed = control.is_completed()
    control.request_cancel()
    control.tick_all()
    var completed = control.is_completed()
    var outcome = control^.results()
    assert_equal(initially_completed, False)
    assert_true(completed)
    assert_equal(Bool(outcome), False)
    assert_equal(value(run(cleaned.get[Int](), config)), 1)
    if offering:
        assert_equal(value(run(queue.take[Int](), config)), 1)
    assert_equal(Bool(value(run(queue.try_take[Int](), config))), False)
    _ = value(run(queue.offer[Int](9), config))
    assert_equal(value(run(queue.take[Int](), config)), 9)


def main() raises:
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    check_pipeline(config)
    check_backpressure(config)
    check_blocked_cancel(config, True)
    check_blocked_cancel(config, False)
    config.profile = Profile.work_stealing(2)
    check_pipeline(config)
