"""Bounded hypothesis ordering and segment-chain detection from commit order."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DagWriter, DECL_TYPE_CONSTRUCTOR, NodeId, NONE, TheoryId
from judgment_core import core_prefix, DagCheckView
from judgment_core.checker_base import RefusalKind
from judgment_core.checker.construct import _sort_hypothesis_ids
from judgment_core.checker.theory import _chain
from judgment_core.checker_scratch import Scratch, ScratchLimits


def test_hypothesis_order() raises:
    var s = Scratch(ScratchLimits(1 << 16, 1 << 24))
    var ids = List[NodeId]()
    for i in range(4095, -1, -1):
        ids.append(NodeId(UInt32(i // 2)))
    _sort_hypothesis_ids(s, ids)
    assert_equal(len(ids), 4096, "duplicates must reach HSET validation")
    for i in range(len(ids)):
        assert_equal(ids[i].index, UInt32(i // 2))
    assert_true(s.charged < 4096 * 40, "reverse order fits n log n work")
    assert_equal(s.temporary_bytes, UInt64(0))
    var before = s.charged
    _sort_hypothesis_ids(s, ids)
    assert_equal(s.charged - before, UInt64(4096 * 3), "sorted input is linear")
    var small = Scratch(ScratchLimits(0, 8))
    var pair: List[NodeId] = [NodeId(2), NodeId(1)]
    var refused = False
    try:
        _sort_hypothesis_ids(small, pair)
    except e:
        refused = e.kind == RefusalKind.CAPACITY
    assert_true(refused)
    assert_equal(pair[0].index, UInt32(2))
    assert_equal(small.temporary_bytes, UInt64(0))
    small.limits.max_bytes = 1 << 20
    small.steps = 1
    refused = False
    try:
        _sort_hypothesis_ids(small, pair)
    except e:
        refused = e.kind == RefusalKind.LIMIT
    assert_true(refused)
    assert_equal(small.temporary_bytes, UInt64(0))


def _entries(mut w: DagWriter, theory: TheoryId) raises -> List[UInt32]:
    var view = w.view()
    var out = List[UInt32]()
    for i in range(view.theory_count(theory)):
        var e = view.theory_entry(theory, i)
        out.append(e[0].index)
        out.append(e[1])
    return out^


def test_segment_order() raises:
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var core = core_prefix(w, b)
    var root = TheoryId(core.root)
    var first = w.new_segment(root)
    var name = w.intern_bytes(String("chain.A").as_bytes(), b)
    _ = w.declare(DECL_TYPE_CONSTRUCTOR, first, root, Span([name.index, UInt32(0)]))
    var entries = _entries(w, root)
    entries.extend([first.index, UInt32(1)])
    var prefix = w.intern_theory(Span(entries), 0, TheoryId(NONE), b)
    name = w.intern_bytes(String("chain.B").as_bytes(), b)
    _ = w.declare(DECL_TYPE_CONSTRUCTOR, first, prefix, Span([name.index, UInt32(0)]))
    # The newest segment covers A, but its base predates B in the older segment.
    var second = w.new_segment(prefix)
    name = w.intern_bytes(String("chain.C").as_bytes(), b)
    _ = w.declare(DECL_TYPE_CONSTRUCTOR, second, prefix, Span([name.index, UInt32(0)]))
    entries.extend([second.index, UInt32(1)])
    var covered = w.intern_theory(Span(entries), 0, TheoryId(NONE), b)
    var s = Scratch(ScratchLimits(1 << 16, 1 << 24))
    assert_true(_chain(DagCheckView(w.view()), s, UInt64(covered.index)))
    entries[len(entries) - 3] = 2
    var uncovered = w.intern_theory(Span(entries), 0, TheoryId(NONE), b)
    assert_true(not _chain(DagCheckView(w.view()), s, UInt64(uncovered.index)))
    # A later segment based on the whole join now covers both entries.
    var third = w.new_segment(uncovered)
    name = w.intern_bytes(String("chain.D").as_bytes(), b)
    _ = w.declare(DECL_TYPE_CONSTRUCTOR, third, uncovered, Span([name.index, UInt32(0)]))
    entries.extend([third.index, UInt32(1)])
    var joined = w.intern_theory(Span(entries), 0, TheoryId(NONE), b)
    assert_true(_chain(DagCheckView(w.view()), s, UInt64(joined.index)))
    var separate = w.new_segment(root)
    name = w.intern_bytes(String("chain.E").as_bytes(), b)
    _ = w.declare(DECL_TYPE_CONSTRUCTOR, separate, root, Span([name.index, UInt32(0)]))
    entries.extend([separate.index, UInt32(1)])
    var unrelated = w.intern_theory(Span(entries), 0, TheoryId(NONE), b)
    assert_true(not _chain(DagCheckView(w.view()), s, UInt64(unrelated.index)))


def run() raises:
    test_hypothesis_order()
    test_segment_order()


def main() raises:
    run()
