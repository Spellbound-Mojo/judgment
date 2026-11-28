"""The construction engine over a workspace (P5): it truncates with the workspace's mark (G9).

The engine's name caches record what it declared and interned. After a
failed call the session truncates the workspace and the engine to marks
taken together; the caches must then forget every row above the mark, so
that a name declared after it can be declared again, and building the
same thing again gives the same rows.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, Workspace
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Constructor, DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core import WriterSource
from judgment_core.checker.theory import check_theory


def _verify(mut bank: DagBank, mut w: ArcPointer[DagWriter]) raises:
    # The core prefix decided and checked, so that a workspace lies over it.
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts the core")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var cv = bank.check_view()
    var verdict = check_dag_chunk(DagCheckView(cv), Chunk(0, top), Budget(UInt64.MAX), s)
    assert_equal(len(verdict.refused), 0, "the core passes")
    _ = bank.submit(rows_verdict(cv, verdict))


def _name(mut c: Constructor, text: StaticString) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    return UInt64(c.w[].intern_bytes(text.as_bytes(), b).index)


def test_truncate_forgets() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    _verify(bank, w)
    var ws = ArcPointer(bank.workspace(w[].view()))
    var c = Constructor(WriterSource(ws), ScratchLimits(1 << 16, 1 << 28), b)
    c.log_caches()
    var nat = c.type_application(c.type_operator(_name(c, "nat"), b), List[UInt64](), b)
    var zero = c.constant_term(c.constant(_name(c, "zero"), b), nat, b)
    var wm = ws[].mark()
    var before = wm.seq
    var cm = c.mark()
    # A call that declares k := zero and a new type operator, then fails: both are dropped.
    var k1 = c.define_constant(_name(c, "k"), zero, b)
    var tree = c.type_operator(_name(c, "tree"), b)
    assert_true(ws[].mark().seq > before, "the call appended rows")
    ws[].truncate(wm)
    c.truncate(cm)
    assert_equal(ws[].mark().seq, before, "the workspace is back at its mark")
    # The same calls again give the same rows: the caches held nothing of the dropped ones.
    var k2 = c.define_constant(_name(c, "k"), zero, b)
    assert_equal(k2.index, k1.index, "the same declaration row")
    assert_equal(c.type_operator(_name(c, "tree"), b), tree, "the same type operator")
    # Truncated again, k can be defined differently: a stale cache would refuse a second definition of k.
    ws[].truncate(wm)
    c.truncate(cm)
    var suc = c.constant_term(c.constant(_name(c, "suc"), b), c.type_application(c.type_operator(_name(c, "->"), b), [nat, nat], b), b)
    var k3 = c.define_constant(_name(c, "k"), c.application(suc, zero, b), b)
    assert_true(k3.index >= k1.index, "k defined again after the truncation")
    _ = bank.committed()


def test_bank_engine_unlogged() raises:
    # The converter's engine never logs: its caches only grow, and truncate is refused.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var cm = c.mark()
    _ = c.type_operator(_name(c, "nat"), b)
    assert_equal(len(c.types.log), 0, "nothing logged")
    var refused = False
    try:
        c.truncate(cm)
    except:
        refused = True
    assert_true(refused, "an unlogged engine is not truncated")


def test_provider_bucket_rollback() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    _verify(bank, w)
    var ws = ArcPointer(bank.workspace(w[].view()))
    var c = Constructor(WriterSource(ws), ScratchLimits(1 << 16, 1 << 28), b)
    c.log_caches()
    var p = c.constant_term(c.constant(_name(c, "p"), b), UInt64(c.core.prop), b)
    var first = c.axiom_named(_name(c, "first"), p, b)
    assert_equal(c.statement_provider(List[UInt64](), p, b).value()[0], first.index)
    var providers = c.providers.get(-1).value()
    var cached = 0
    for bucket in c.l1_index.d.values():
        cached += len(bucket)
    var wm = ws[].mark()
    var cm = c.mark()
    # A distinct declaration with the same statement grows the already-warm bucket.
    _ = c.axiom_named(_name(c, "second"), p, b)
    assert_equal(c.statement_provider(List[UInt64](), p, b).value()[0], first.index)
    var grown = 0
    for bucket in c.l1_index.d.values():
        grown += len(bucket)
    assert_equal(grown, cached + 1)
    ws[].truncate(wm)
    c.truncate(cm)
    var restored = 0
    for bucket in c.l1_index.d.values():
        restored += len(bucket)
        for candidate in bucket:
            assert_true(candidate < providers, "no rolled-back provider remains in a warm bucket")
    assert_equal(restored, cached)
    assert_equal(c.statement_provider(List[UInt64](), p, b).value()[0], first.index)
    _ = c.axiom_named(_name(c, "second"), p, b)
    assert_equal(c.statement_provider(List[UInt64](), p, b).value()[0], first.index)


def test_term_type() raises:
    # term_type gives a well-typed term's type, and refuses an ill-typed one (its info has no type).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var nat = c.type_application(c.type_operator(_name(c, "nat"), b), List[UInt64](), b)
    var nn = c.type_application(c.type_operator(_name(c, "->"), b), [nat, nat], b)
    var suc = c.constant_term(c.constant(_name(c, "suc"), b), nn, b)
    var zero = c.constant_term(c.constant(_name(c, "zero"), b), nat, b)
    assert_equal(c.term_type(c.application(suc, zero, b), b), nat, "suc(zero) : nat")
    var true_ = UInt64(w[].view().core().true_)
    var refused = False
    try:
        _ = c.term_type(c.application(suc, true_, b), b)
    except:
        refused = True
    assert_true(refused, "suc(True) is ill-typed")


def run() raises:
    """Run the test's checks."""
    test_term_type()
    test_truncate_forgets()
    test_provider_bucket_rollback()
    test_bank_engine_unlogged()
    print("test_construct_workspace: ok")


def main() raises:
    run()
