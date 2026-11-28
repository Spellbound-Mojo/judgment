"""K1.5, TD1.7 and KC1.10: `is_ancestor` over a DAG bank's frames agrees with a walk along parent links, on every pair,
and charges one unit per link its jump-pointer walk follows."""
from std.random import random_ui64, seed
from std.testing import assert_equal
from termbank import Budget
from termbank.dag import CtxId, DagBank, DeclId, NodeId, TheoryId, ENTRY_ASSUME
from judgment_core.checker import DagCheckView
from judgment_core.checker_facts import is_ancestor
from judgment_core.checker_scratch import Scratch, ScratchLimits


def _by_parents(parents: List[UInt32], a: UInt32, b: UInt32) -> Bool:
    """The reference: `a` is `b` or met by following `b`'s parents, one link at a time."""
    var x = Int(b)
    while True:
        if x == Int(a):
            return True
        if x == 0:
            return False
        x = Int(parents[x])


def _old_charge(v: DagCheckView, a: UInt32, b: UInt32) raises -> UInt64:
    """The units the per-link walk charged before: one per link from `b` down to `a`'s depth."""
    var da = v.ctx_depth(a)
    var x = b
    var n: UInt64 = 0
    if v.ctx_depth(x) < da:
        return 0
    while v.ctx_depth(x) > da:
        n += 1
        var j = v.ctx_jump(x)
        x = j if v.ctx_depth(j) >= da and j != x else v.ctx_parent(x)
    return n


def test_every_pair() raises:
    """A random tree of frames, chains up to hundreds deep: every ordered pair agrees with the reference."""
    seed(186)
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var lit = w.register_head("lit".as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var d0 = w.intern_dset(Span(List[UInt64]()), b)
    var empty = w.intern_context(CtxId.none(), root, d0)
    var n = w.intern_node(lit, 0, Span(List[NodeId]()), b)
    var parents: List[UInt32] = [0]
    var frames = 700
    for i in range(1, frames):
        # Mostly the newest frame, so that chains grow deep; sometimes any earlier frame, so that they branch.
        var p = UInt32(i - 1) if random_ui64(0, 3) != 0 else UInt32(random_ui64(0, UInt64(i - 1)))
        # A proposition of its own, since one proposition over one frame is one assume frame.
        var f = w.assume(CtxId(p), w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b), d0)
        assert_equal(Int(f.index), i, "dense frame ids")
        parents.append(p)
    _ = empty
    var v = DagCheckView(w.view())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var yes = 0
    for a in range(frames):
        for c in range(frames):
            var expected = _by_parents(parents, UInt32(a), UInt32(c))
            var left = s.steps
            assert_equal(is_ancestor(v, s, UInt32(a), UInt32(c)), expected, String("frames ", a, " and ", c))
            # Budgets are unchanged: the walk charges what the per-link walk charged (KC1.10).
            assert_equal(left - s.steps, _old_charge(v, UInt32(a), UInt32(c)), String("charge ", a, " and ", c))
            if expected:
                yes += 1
    # The sample is dense in both answers.
    assert_equal(yes > frames * 20, True, "deep chains")


def run() raises:
    """Run the test's checks."""
    test_every_pair()
    print("test_is_ancestor: ok")


def main() raises:
    run()
