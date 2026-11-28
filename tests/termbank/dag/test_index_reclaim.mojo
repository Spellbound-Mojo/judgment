"""TD1.10 retirement compaction retains live epochs and credits each allocation once."""
from std.testing import assert_equal
from termbank.dag.index import SegmentIndex


def run() raises:
    # A reader entered epoch 3 while the writer has advanced to epoch 5.
    var epochs: List[UInt64] = [5, 4]
    var meter: List[UInt64] = [48, 4096]
    var index = SegmentIndex(8, 32, 1, epochs.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin](),
                             1, max_segments=4, merge=False)
    index.bind_meter(meter.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]())
    index._retired.append([10, 11])
    index._retired.append([20])
    index._retired.append([30, 31, 32])
    index._retired_at = [1, 3, 2]
    for _ in range(3):
        index._dead.append(List[UInt64]())
    index._dead_at = [1, 3, 2]
    index.reclaim()
    assert_equal(meter[0], UInt64(8))
    assert_equal(len(index._retired), 1)
    assert_equal(index._retired[0][0], UInt64(20))
    assert_equal(index._retired_at[0], UInt64(3))
    assert_equal(len(index._dead), 1)
    assert_equal(index._dead_at[0], UInt64(3))
    index.reclaim()
    assert_equal(meter[0], UInt64(8), "a retained allocation is not credited")
    epochs[1] = 0
    index.reclaim()
    assert_equal(meter[0], UInt64(0))
    assert_equal(len(index._retired), 0)
    assert_equal(len(index._dead), 0)
    index.reclaim()
    assert_equal(meter[0], UInt64(0), "repeated sweeps do not credit twice")
    assert_equal(epochs[0], UInt64(5), "keep the epoch allocation alive through every sweep")


def main() raises:
    run()
