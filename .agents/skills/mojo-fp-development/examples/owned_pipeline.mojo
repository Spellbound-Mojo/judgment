"""Move one buffer through pure transformations with exclusive local mutation."""
from fp.functions import pipeline
from std.testing import assert_equal


@fieldwise_init
struct Batch(Movable):
    # Deliberately not Copyable: the pipeline must transfer ownership.
    var values: List[Int]


def double(var batch: Batch) -> Batch:
    for i in range(len(batch.values)):
        batch.values[i] *= 2
    return batch^


def offset(var batch: Batch) -> Batch:
    for i in range(len(batch.values)):
        batch.values[i] += 1
    return batch^


def total(batch: Batch) -> Int:
    # Read-only borrowing does not require a copy of the batch.
    var result = 0
    for value in batch.values:
        result += value
    return result


def main() raises:
    var input = Batch(List[Int]([1, 2, 3]))
    # Record identity only; never dereference a pointer after its owner moves.
    var original_storage = Int(input.values.unsafe_ptr())
    var output = pipeline(input^).then(double).then(offset).get()
    assert_equal(Int(output.values.unsafe_ptr()), original_storage)
    assert_equal(total(output), 15)
    assert_equal(output.values[0], 3)
    assert_equal(output.values[2], 7)
