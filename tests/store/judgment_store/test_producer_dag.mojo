"""The producer's sink over termbank.dag's writer: names deduplicate, and the bank's refusals become Store errors."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank
from judgment_store import StoreError, StoreErrorKind
from judgment_store._producer import _Step
from judgment_store._producer_dag import _DagWriterSink


def run() raises:
    """Run the test's checks."""
    var bank = DagBank()
    var sink = _DagWriterSink(bank.writer())
    var budget = Budget(UInt64.MAX)
    var a = sink.name("demo.tt".as_bytes(), budget)
    var b = sink.name("demo.uu".as_bytes(), budget)
    var c = sink.name("demo.tt".as_bytes(), budget)
    assert_equal(a, c, "a name is one POOL row")
    assert_true(a != b, "two names, two rows")
    # A proof row whose conclusion names no node is refused by the bank, as a Store error.
    var ops = List[UInt64]()
    ops.append(12345)
    var refused = False
    try:
        _ = sink.commit(0x00, ops, _Step(999, 0, 0, 0, 0, 0), budget)
    except e:
        refused = e.kind == StoreErrorKind.LIBRARY
    assert_true(refused, "a dangling operand is refused")
    # An operand beyond the bank's 32-bit ids is refused before the bank sees it.
    ops[0] = UInt64(1) << 40
    refused = False
    try:
        _ = sink.commit(0x00, ops, _Step(0, 0, 0, 0, 0, 0), budget)
    except e:
        refused = e.kind == StoreErrorKind.LIMIT
    assert_true(refused, "an operand above 2^32")
    # Theories: the empty vector, deduplicated.
    var t = sink.theory(List[UInt32](), 0, UInt64.MAX, budget)
    assert_equal(sink.theory(List[UInt32](), 0, UInt64.MAX, budget), t, "one theory row")
    _ = sink.publish()


def main() raises:
    run()
    print("producer dag sink: names, refusals")
