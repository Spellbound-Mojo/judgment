"""Y-9 graph traversal, sorted theory lookup and persistent binder lookup regressions."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from checker_support import MemBank, MemView
from termbank.dag import DECL_CLASS, DECL_CLASS_RELATION
from judgment_core.checker_answers import _normalize, class_below, in_theory
from judgment_core.checker_base import DEP_DECL, SCRATCH_BIT, RefusalKind, dep_item
from judgment_core.checker_facts import _env_push, _env_lookup
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker_sorts import initially_below


def _class(mut b: MemBank, parents: List[UInt32]) -> UInt32:
    var c = b.decl(DECL_CLASS, 0, UInt32(len(b.d_kind) + 1), 0)
    var ops: List[UInt32] = [0, UInt32(len(parents))]
    for p in parents:
        ops.append(p)
    b.d_ops[Int(c)] = ops^
    return c


def test_graph_order_and_normalization() raises:
    var bank = ArcPointer(MemBank())
    _ = _class(bank[], [])
    _ = _class(bank[], [0])
    _ = _class(bank[], [0])
    _ = _class(bank[], [1, 2])
    _ = _class(bank[], [])
    for target in range(1, 3):
        var r = bank[].decl(DECL_CLASS_RELATION, 0, UInt32(len(bank[].d_kind) + 1), 0)
        bank[].d_ops[Int(r)] = [4, UInt32(target)]
    var theory = UInt64(bank[].theory([UInt64(7)]))
    var v = MemView(bank, bank[].top())
    var s = Scratch(ScratchLimits(0, 1 << 20))
    s.words.append(999)
    assert_true(initially_below(v, s, 3, 0))
    assert_true(not initially_below(v, s, 4, 0))
    assert_true(class_below(v, s, theory, 4, 0, True))
    assert_equal(s.set_words, [dep_item(DEP_DECL, 5)], "first FIFO relation path supplies the evidence")
    assert_true(not class_below(v, s, theory, 0, 4, True))
    assert_equal(s.words, [UInt64(999)])
    assert_equal(s.temporary_bytes, UInt64(0))
    for reverse in range(2):
        var classes: List[UInt32] = [0, 3, 3, 4, 1] if reverse == 0 else [1, 4, 3, 3, 0]
        _normalize(v, s, theory, classes)
        assert_equal(classes, [UInt32(3), UInt32(4)])
    var semantic: List[UInt32] = [1, 4, 1]
    _normalize(v, s, theory, semantic)
    assert_equal(semantic, [UInt32(1), UInt32(4)], "semantic relations do not change structural sorts")
    s.steps = 1
    var single: List[UInt32] = [3]
    _normalize(v, s, theory, single)
    assert_equal(s.steps, UInt64(0), "a singleton never traverses its ancestors")
    s.steps = 2
    single = [3, 3]
    _normalize(v, s, theory, single)
    assert_equal(single, [UInt32(3)])
    assert_equal(s.steps, UInt64(0), "duplicate copies of one class need only deduplication")
    s.steps = UInt64.MAX
    var empty = List[UInt32]()
    _normalize(v, s, theory, empty)
    assert_equal(len(empty), 0)
    s.limits.max_bytes = 0
    var refused = False
    try:
        _ = initially_below(v, s, 3, 4)
    except e:
        refused = e.kind == RefusalKind.CAPACITY
    assert_true(refused)
    assert_equal(s.words, [UInt64(999)], "failed walks restore caller temporaries")
    assert_equal(s.temporary_bytes, UInt64(0))
    _ = bank[].top()


def test_theory_binary_lookup() raises:
    var bank = ArcPointer(MemBank())
    var segments: List[UInt32] = [0, 1, 3, 7, UInt32.MAX]
    var vector: List[UInt64] = [2, (UInt64(3) << 32) | 5, (UInt64(7) << 32) | 1,
                                (UInt64(UInt32.MAX) << 32) | 9]
    for segment in segments:
        for position in range(1, 11):
            _ = bank[].decl(DECL_CLASS, segment, UInt32(position), 0)
    var row = UInt64(bank[].theory(vector.copy()))
    var empty = UInt64(bank[].theory([]))
    var v = MemView(bank, bank[].top())
    var s = Scratch(ScratchLimits(0, 1 << 20))
    s.set_words = vector.copy()
    var scratch = s.add_set(0) | SCRATCH_BIT
    for i in range(len(segments)):
        var count = 2 if i == 0 else 0 if i == 1 else 5 if i == 2 else 1 if i == 3 else 9
        for position in range(1, 11):
            var declaration = UInt32(10 * i + position - 1)
            var before = s.charged
            assert_equal(in_theory(v, s, row, declaration), position <= count)
            assert_equal(in_theory(v, s, scratch, declaration), position <= count)
            assert_equal(s.charged - before, UInt64(8), "lookup path does not affect the vector-length charge")
            assert_true(not in_theory(v, s, empty, declaration))
    _ = bank[].top()


def test_binder_jumps_and_rewind() raises:
    var s = Scratch(ScratchLimits(0, 1 << 24))
    var mark = s.mark()
    var envs: List[Int] = [0]
    for depth in range(1, 1025):
        var parent = envs[depth - 1]
        var env = _env_push(s, parent, UInt64(depth))
        envs.append(env)
        assert_equal(_env_push(s, parent, UInt64(depth)), env)
        for offset in [0, depth // 2, depth - 1]:
            var before = s.charged
            assert_equal(_env_lookup(s, env, offset), UInt64(depth - offset))
            assert_equal(s.charged - before, UInt64(offset))
    var branch = _env_push(s, envs[512], 9999)
    assert_equal(_env_lookup(s, branch, 0), UInt64(9999))
    assert_equal(_env_lookup(s, branch, 512), UInt64(1))
    assert_equal(_env_lookup(s, envs[513], 0), UInt64(513))
    s.truncate(mark)
    assert_equal(_env_push(s, 0, 77), 1)
    assert_equal(_env_lookup(s, 1, 0), UInt64(77))
    s.reset()
    assert_equal(_env_push(s, 0, 88), 1)
    s.reset()
    s.limits.max_bytes = 73
    var refused = False
    try:
        _ = _env_push(s, 0, 88)
    except e:
        refused = e.kind == RefusalKind.CAPACITY
    assert_true(refused)
    assert_equal(len(s.envs), 0)


def run() raises:
    test_graph_order_and_normalization()
    test_theory_binary_lookup()
    test_binder_jumps_and_rewind()


def main() raises:
    run()
