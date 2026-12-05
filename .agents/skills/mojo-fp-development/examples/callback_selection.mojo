"""Select callback lifetime, receiver access and payload ownership separately."""
from fp.callables import BorrowCallable, MutableUnary, OnceUnary, Unary, mut_ref
from fp.data import ok
from fp.effects import assert_thread_transferable
from fp.effects.async_runtime import IO, IORuntimeConfig, Profile, run
from fp.functions import pipeline
from fp.iteration import iterated
from std.testing import assert_equal, assert_true


def double(var value: Int) -> Int:
    return value * 2


@fieldwise_init
struct Offset(Unary):
    var amount: Int
    comptime Arg = Int
    comptime Out = Int

    def call(self, var value: Int) -> Int:
        return value + self.amount


@fieldwise_init
struct Count(MutableUnary):
    var calls: Int
    comptime Arg = Int
    comptime Out = Int

    def call_mut(mut self, var value: Int) -> Int:
        self.calls += 1
        return value


@fieldwise_init
struct Positive(BorrowCallable):
    comptime Payload = Int
    comptime Result = Bool

    def invoke(self, ref value: Int) -> Bool:
        return value > 0


def invalid(value: Int) -> Int:
    return value


@fieldwise_init
struct OwnedSum(OnceUnary):
    var values: List[Int]
    comptime Arg = NoneType
    comptime Out = Int

    def call_once(deinit self, var unit: NoneType) -> Int:
        var total = 0
        for value in self.values:
            total += value
        return total


def main() raises:
    # Spell the collection type when passing a literal to pipeline.
    var doubled = pipeline[List[Int]]([1, 2, 3]).map(double).get()
    assert_equal(doubled, [2, 4, 6])

    # This synchronous closure keeps its local capture's lifetime.
    var offset = 5
    def add_offset(var value: Int) {offset} -> Int:
        return value + offset

    var shifted = ok[Int](3).map(add_offset).ensure(Positive(), invalid)
    assert_true(shifted.is_ok())
    var shifted_value = shifted^.to_optional()
    assert_equal(shifted_value.take(), 8)

    var values = iterated(range(1, 4)).map(Offset(10)).to_list()
    assert_equal(values, [11, 12, 13])
    var counter = Count(0)
    var counted = iterated(range(1, 4)).map(mut_ref(counter)).to_list()
    assert_equal(counter.calls, 3)
    assert_equal(counted, [1, 2, 3])

    # Async storage owns the callable and its data, without a borrowed closure.
    assert_thread_transferable[OwnedSum]()
    var config = IORuntimeConfig()
    config.profile = Profile.work_stealing(2)
    var input: List[Int] = [1, 2, 3]
    var outcome = run(IO[NoneType, Int].cede().map(OwnedSum(input^)), config)
    assert_true(Bool(outcome))
    var result = outcome.take()
    assert_true(result.is_ok())
    var sum = result^.to_optional()
    assert_equal(sum.take(), 6)
