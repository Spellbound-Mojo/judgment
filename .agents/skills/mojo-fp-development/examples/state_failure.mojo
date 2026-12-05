"""Choose explicitly whether failure returns the updated owned state."""
from fp.algebra import ResultFamily, fail
from fp.data import Result
from fp.effects import ResultT, State, StateT, lift, put, run
from fp.functions import pipeline
from std.testing import assert_equal


@fieldwise_init
struct Rejected(Movable):
    var code: Int


comptime DomainResult = Result[Int, Rejected]
comptime Keep = ResultT[State[Int], Rejected]
comptime Discard = StateT[ResultFamily[Rejected], Int]


def main() raises:
    # ResultT[State]: return both the failure and the final state.
    var preserving = (
        pipeline[Keep](lift[Keep](put[State[Int]](15)))
        .product_r(fail[Keep, Int](Rejected(7)))
        .get()
    )
    var kept = run[State[Int]](preserving^, 10)
    comptime assert type_of(kept) == Tuple[DomainResult, Int]
    assert_equal(kept[0].is_err(), True)
    assert_equal(kept[1], 15)

    # StateT[Result]: a failure has no returned state. This is not rollback.
    var discarded = (
        pipeline(put[Discard](15))
        .product_r(fail[Discard, Int](Rejected(7)))
        .run(10)
    )
    comptime assert type_of(discarded) == Result[Tuple[Int, Int], Rejected]
    assert_equal(discarded.is_err(), True)
