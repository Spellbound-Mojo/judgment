"""Shared type DAGs, renamed-apart unification, and scratch-independent end caches (G3, G15, Y-3b)."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true, assert_false
from termbank import Budget
from termbank.dag import DagBank, DagWriter, HeadId, NodeId
from judgment_core.checker import core_prefix, DagCheckView
from judgment_core.checker_base import Ref, RefusalKind
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker_terms import make_node, t_child
from judgment_core.checker.overloading import same, match_item, unifiable, _freeze, _thaw, _key, _resolve


def _arrow(mut writer: DagWriter, a: UInt32, b: UInt32, mut budget: Budget) raises -> UInt32:
    var head = writer.view().core().arrow
    return writer.intern_node(HeadId(head), 0, [NodeId(a), NodeId(b)], budget).index


def test_shared_types_and_cache() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    var setup = Budget(UInt64.MAX)
    _ = core_prefix(writer[], setup)
    var core = writer[].view().core()
    var name = writer[].intern_bytes("memo.A".as_bytes(), setup)
    var empty = List[NodeId]()
    var alpha = writer[].intern_node(HeadId(core.tvar), UInt64(name.index), Span(empty), setup).index
    var p = alpha
    var q = core.prop
    for _ in range(24):
        p = _arrow(writer[], p, p, setup)
        q = _arrow(writer[], q, q, setup)
    var view = DagCheckView(writer[].view())
    var s = Scratch(ScratchLimits(0, 1 << 24))
    var keys = List[Ref]()
    var values = List[Ref]()
    s.steps = 2000
    assert_true(match_item(view, s, Ref(p), Ref(q), keys, values))
    assert_equal(keys, [Ref(alpha)])
    assert_equal(values, [Ref(core.prop)])
    assert_true(unifiable(view, s, Ref(p), Ref(q)))
    assert_true(unifiable(view, s, Ref(alpha), Ref(q)), "one negative occurs query visits the shared DAG once")
    assert_equal(s.temporary_bytes, UInt64(0))

    s.steps = UInt64.MAX
    s.below_node = 0
    var mark = s.mark()
    var root = Ref(core.prop)
    for _ in range(24):
        var at = len(s.refs)
        s.refs.append(root)
        s.refs.append(root)
        root = make_node(view, s, core.arrow, 0, 0, at)
    s.steps = 2000
    assert_true(same(view, s, root, Ref(q)), "view and scratch references are different namespaces")
    var code = _freeze(view, s, [Ref(core.prop), root, root])
    assert_true(len(code) < 24 * 10, "the end cache retains sharing across children and roots")
    s.truncate(mark)
    for _ in range(2):
        s.steps = 5000
        var thawed = _thaw(view, s, code)
        assert_equal(len(thawed), 3)
        assert_equal(thawed[0], Ref(core.prop))
        assert_equal(thawed[1], thawed[2])
        assert_equal(t_child(view, s, thawed[1], 0), t_child(view, s, thawed[1], 1))
        assert_true(same(view, s, thawed[1], Ref(q)))
        assert_equal(s.temporary_bytes, UInt64(0))
        s.truncate(mark)


def test_binding_conflicts_and_limits() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    var setup = Budget(UInt64.MAX)
    _ = core_prefix(writer[], setup)
    var core = writer[].view().core()
    var empty = List[NodeId]()
    var an = writer[].intern_bytes("A".as_bytes(), setup)
    var bn = writer[].intern_bytes("B".as_bytes(), setup)
    var a = writer[].intern_node(HeadId(core.tvar), UInt64(an.index), Span(empty), setup).index
    var b = writer[].intern_node(HeadId(core.tvar), UInt64(bn.index), Span(empty), setup).index
    var aa = _arrow(writer[], a, a, setup)
    var bb = _arrow(writer[], b, b, setup)
    var cycle = _arrow(writer[], b, bb, setup)
    var ground = _arrow(writer[], core.prop, core.prop, setup)
    var inconsistent = _arrow(writer[], core.prop, ground, setup)
    var pair = _arrow(writer[], a, b, setup)
    var view = DagCheckView(writer[].view())
    var s = Scratch(ScratchLimits(0, 1 << 20))
    assert_true(unifiable(view, s, Ref(a), Ref(aa)), "identical variable ids on opposite sides are renamed apart")
    assert_false(unifiable(view, s, Ref(aa), Ref(cycle)), "a later equation exposes an occurs cycle")
    assert_false(same(view, s, Ref(a), Ref(b)), "equality still compares variable payloads")
    var keys: List[Ref] = [Ref(a), Ref(a)]
    var values: List[Ref] = [Ref(ground), Ref(core.prop)]
    assert_true(match_item(view, s, Ref(a), Ref(core.prop), keys, values), "last seeded binding wins")
    keys.clear()
    values.clear()
    assert_false(match_item(view, s, Ref(aa), Ref(inconsistent), keys, values))
    keys.clear()
    values.clear()
    assert_true(match_item(view, s, Ref(pair), Ref(inconsistent), keys, values))
    assert_equal(keys, [Ref(b), Ref(a)], "the existing LIFO binding order is stable")
    assert_equal(values, [Ref(ground), Ref(core.prop)])
    assert_equal(s.temporary_bytes, UInt64(0))
    for limited in range(2):
        var small = Scratch(ScratchLimits(0, UInt64(32 if limited else 1 << 20)))
        small.steps = UInt64.MAX if limited else 1
        var refused = False
        try:
            _ = unifiable(view, small, Ref(aa), Ref(ground))
        except e:
            refused = e.kind == (RefusalKind.CAPACITY if limited else RefusalKind.LIMIT)
        assert_true(refused)
        assert_equal(small.temporary_bytes, UInt64(0), "temporary reservations restore even on refusal")


def test_malformed_end_cache() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(writer[], budget)
    var view = DagCheckView(writer[].view())
    var bad: List[List[UInt64]] = [[], [1], [1, 2, 0], [1, 3, 0], [0, 0], [UInt64.MAX], [1, 0, UInt64(UInt32.MAX)], [1, 0, 1000000],
        [1, 1, UInt64.MAX, 0, 0], [1, 1, 0, 0, UInt64.MAX], [1, 1, 0, 0, 1, 2, 0]]
    for code in bad:
        var s = Scratch(ScratchLimits(0, 1 << 20))
        var refused = False
        try:
            _ = _thaw(view, s, code)
        except e:
            refused = e.kind == RefusalKind.DECLARATION
        assert_true(refused, "malformed internal cache fails closed")
        assert_equal(s.temporary_bytes, UInt64(0))


def test_alias_compression() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    var setup = Budget(UInt64.MAX)
    _ = core_prefix(writer[], setup)
    var core = writer[].view().core()
    var empty = List[NodeId]()
    var variables = List[Ref]()
    for i in range(32):
        var name = String("alias", i)
        var text = writer[].intern_bytes(name.as_bytes(), setup)
        variables.append(Ref(writer[].intern_node(HeadId(core.tvar), UInt64(text.index), Span(empty), setup).index))
    var bound = Dict[Int, Tuple[Int, Ref]]()
    for i in range(31):
        bound[_key(i % 2, variables[i])] = ((i + 1) % 2, variables[i + 1])
    bound[_key(1, variables[31])] = (0, Ref(core.prop))
    var view = DagCheckView(writer[].view())
    var s = Scratch(ScratchLimits(0, 1 << 20))
    assert_equal(_resolve(bound, 0, variables[0], view, s, core.tvar), (0, Ref(core.prop)))
    var before = s.charged
    assert_equal(_resolve(bound, 0, variables[0], view, s, core.tvar), (0, Ref(core.prop)))
    assert_true(s.charged - before <= 2, "the repeated resolution follows one compressed alias")


def run() raises:
    test_shared_types_and_cache()
    test_binding_conflicts_and_limits()
    test_malformed_end_cache()
    test_alias_compression()


def main() raises:
    run()
