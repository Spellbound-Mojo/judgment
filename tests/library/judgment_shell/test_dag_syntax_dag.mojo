"""Selected syntax graphs over a session (`syntax_dag`)."""
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from judgment_shell import (
    Expr, LibError, LibErrorKind, Session, SyntaxSelector, TermView, arrow, lambda_, syntax_dag, view,
)


struct _Select(SyntaxSelector):
    var mode: Int

    def __init__(out self, mode: Int):
        self.mode = mode

    def select(mut self, s: Session, term: Expr, mut budget: Budget) raises LibError -> Optional[List[Int]]:
        if self.mode == 1:
            return None
        if self.mode == 2:
            var slots: List[Int] = [1]
            return Optional(slots^)
        if self.mode == 3:
            var slots: List[Int] = [-1]
            return Optional(slots^)
        var slots = List[Int]()
        var inspected = view(s, term, budget)
        if inspected.kind() == TermView.APPLY:
            for i in range(len(inspected.apply()[1])):
                slots.append(i + 1)
        if self.mode == 4 and len(slots) == 2:
            var reordered: List[Int] = [slots[1], slots[0], slots[1]]
            return Optional(reordered^)
        return Optional(slots^)


def test_syntax_dag() raises:
    var d = Session()
    var prop = d.prop_type()
    var a = d.symbol("a", prop)
    var z = d.symbol("z", prop)
    var pair = d.symbol("pair", arrow(prop, arrow(prop, prop)))
    var left = pair(a, z)
    var top = pair(left, left)
    var budget = Budget(1_000_000)
    var selector = _Select(0)
    var graph = syntax_dag(d, [top, z, top], selector, budget).value().copy()
    assert_equal(len(graph.nodes), 4, "a diamond's nodes")
    assert_true(graph.roots == [3, 1, 3], "repeated roots share rows")
    assert_true(graph.nodes[2].children == [0, 1], "operand order")
    assert_true(graph.nodes[3].children == [2, 2], "repeated edges")
    var reverse = syntax_dag(d, [top, z], selector, budget, reverse_roots=True).value().copy()
    assert_true(reverse.roots == [3, 0], "reverse visitation keeps the roots' order")
    assert_equal(reverse.nodes[0].term.node(), z.node(), "the last root first")
    var swapped = _Select(4)
    var reordered = syntax_dag(d, [left], swapped, budget).value().copy()
    assert_true(reordered.nodes[2].children == [0, 1, 0], "selected slots control order and multiplicity")
    assert_equal(reordered.nodes[0].term.node(), z.node(), "the first selected child first")
    var measured = Budget(1_000_000)
    _ = syntax_dag(d, [top], selector, measured)
    var used = UInt64(1_000_000) - measured.remaining
    for allowance in range(Int(used)):
        var limited = Budget(UInt64(allowance))
        var got = -1
        try:
            _ = syntax_dag(d, [top], selector, limited)
        except e:
            got = Int(e.kind.code)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), String("an allowance of ", allowance))
    var got = -1
    try:
        _ = syntax_dag(d, [top], selector, budget, 2)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "capacity")
    var x = d.bound_var("x", prop)
    var abstraction = lambda_(x, x)
    for mode in [2, 3]:
        var bad = _Select(mode)
        got = -1
        try:
            _ = syntax_dag(d, [abstraction], bad, budget)
        except e:
            got = Int(e.kind.code)
        assert_equal(got, Int(LibErrorKind.UNSUPPORTED.code), "a binding edge is refused, whatever the slot")
    got = -1
    var bad_slot = _Select(3)
    try:
        _ = syntax_dag(d, [left], bad_slot, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "a bad slot")
    var decline = _Select(1)
    assert_false(Bool(syntax_dag(d, [left], decline, budget)), "a declining selector returns none")
    print("test_dag_syntax_dag: ok")


def main() raises:
    test_syntax_dag()
