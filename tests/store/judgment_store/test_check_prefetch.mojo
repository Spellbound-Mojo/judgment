"""Owned lookahead warms spilled columns, joins on completion and tolerates early teardown."""
from std.tempfile import mkdtemp
from fp.effects.async_runtime import BlockingPool
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import AnswerRow, DagBank, DagLimits, DeclId, FactRow, NodeId, TheoryId, Verdict
from judgment_store._check_dag import _BankChunks
from judgment_store._check_driver import _check_config


def main() raises:
    var limits = DagLimits()
    limits.cache_bytes = 1 << 20
    limits.reader_slots = 1
    var bank = DagBank(limits=limits, spill_path=mkdtemp() + "/lookahead")
    var writer = bank.writer()
    var budget = Budget(UInt64.MAX)
    _ = writer.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), budget)
    var head = writer.register_head(String("literal").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), budget)
    for i in range((1 << 17) + 1):
        _ = writer.intern_node(head, UInt64(i), Span(List[NodeId]()), budget)
    var top = writer.publish()
    var view = bank.check_view()
    # Storage fixture only: no claim that these raw literal rows are kernel judgments.
    _ = bank.submit(Verdict(view, 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    assert_true(writer.spill() > 0, "the fixture has real spilled column pages")
    view = bank.check_view()
    var before = bank.spill_misses()
    var config = _check_config(1)
    config.blocking_pool = BlockingPool(max_workers=1, idle_timeout=config.blocking_idle_timeout)
    var planner = _BankChunks(view, 0, top, config)
    # Queueing lookahead must not reserve another epoch on this caller.
    # Its worker can wait for this lease, which is released after next returns.
    var lease = view.guarded()
    var chunk = planner.next()
    _ = lease^
    assert_true(Bool(chunk) and Bool(planner.prefetch), "lookahead is connected to chunk planning")
    var completed = planner.prefetch.take().join()
    assert_true(Bool(completed) and completed.value() > 0, "owned fp job completed page probes")
    assert_true(bank.spill_misses() > before, "lookahead filled real spilled pages")
    assert_true(bank.spill_misses() - before <= UInt64(view.prefetch_capacity()), "lookahead stays within its frame share")
    assert_equal(view.node(NodeId(1024)).payload, 1024, "prefetched bytes retain their meaning")
    # Launch a second job and leave it to the owner's cancellation/join path.
    _ = planner.next()
    _ = planner^
    bank.reclaim()
    assert_equal(view.node(NodeId(4096)).payload, 4096, "teardown releases only its lease")
    print("checker prefetch: real spill pages, bounded owned job, joined teardown passed")
