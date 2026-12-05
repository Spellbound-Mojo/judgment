"""Two small recipes: compose owned state updates and consume a lazy chain."""
from fp.effects import State, inspect, modify
from fp.functions import pipeline
from fp.iteration import iterated
from std.iter import iter
from std.testing import assert_equal


def advance(counter: Int) -> Int:
    return counter + 1


@fieldwise_init
struct WorkState(Movable):
    var values: List[Int]
    var completed: Int


def finish_one(var state: WorkState) -> WorkState:
    state.completed += 1
    return state^


def completed(state: WorkState) -> Int:
    return state.completed


def positive(value: Int) -> Bool:
    return value > 0


def double(var value: Int) -> Int:
    return value * 2


def add(var total: Int, var value: Int) -> Int:
    return total + value


def selected_total(var values: List[Int]) -> Int:
    # No intermediate collection: the fold pulls from filter and map.
    return (
        iterated(values^)
        .filter(positive)
        .map(double)
        .fold_left(add, 0)
    )


def main() raises:
    # Build two updates before running them on one initial state.
    var updates = (
        pipeline(modify[State[Int]](advance))
        .product_r(modify[State[Int]](advance))
    )
    assert_equal(updates^.run_state(10), 12)

    # A non-Copyable state can be updated and inspected without cloning it.
    var initial = WorkState(List[Int]([4, 5, 6]), 0)
    var storage = Int(initial.values.unsafe_ptr())
    var observed = (
        pipeline(modify[State[WorkState]](finish_one))
        .product_r(inspect[State[WorkState]](completed))
        .run(initial^)
    )
    assert_equal(observed[0], 1)
    assert_equal(Int(observed[1].values.unsafe_ptr()), storage)

    assert_equal(selected_total(List[Int]([-1, 1, 3])), 8)
    assert_equal(selected_total(List[Int]()), 0)

    # Test-only instrumentation: construction does no work, and take stops early.
    var examined = 0
    def counted_positive(value: Int) {mut examined} -> Bool:
        examined += 1
        return value > 0

    var source: List[Int] = [-1, 1, 3]
    var first = iterated(iter(source)).filter(counted_positive).take(1)
    assert_equal(examined, 0)
    var prefix = first^.to_list()
    assert_equal(prefix, [1])
    assert_equal(examined, 2)
    assert_equal(source, [-1, 1, 3])
