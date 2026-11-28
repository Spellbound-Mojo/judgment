"""Foundation instance proposals preserve DAG sharing and distinguish binder depths (LG2)."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true, assert_false
from termbank import Budget
from termbank.dag import DagBank, HeadId, NodeId
from judgment_core.checker import core_prefix
from judgment_store._foundation_match import _Instance, _match_statement


def run() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    var setup = Budget(UInt64.MAX)
    _ = core_prefix(writer[], setup)
    var core = writer[].view().core()
    var empty = List[NodeId]()
    var name = writer[].intern_bytes("foundation.A".as_bytes(), setup)
    var alpha = writer[].intern_node(HeadId(core.tvar), UInt64(name.index), Span(empty), setup).index
    var p = alpha
    var q = core.prop
    for _ in range(24):
        p = writer[].intern_node(HeadId(core.arrow), 0, [NodeId(p), NodeId(p)], setup).index
        q = writer[].intern_node(HeadId(core.arrow), 0, [NodeId(q), NodeId(q)], setup).index
    var params: List[UInt64] = [UInt64(alpha)]
    var instance = _Instance()
    var budget = Budget(500)
    assert_true(_match_statement(writer[].view(), Span(params), UInt64(p), 0, UInt64(q), instance, budget))
    assert_equal(instance.types, [UInt64(core.prop)])
    var wrong = writer[].intern_node(HeadId(core.arrow), 0, [NodeId(core.prop), NodeId(q)], setup).index
    var pair = writer[].intern_node(HeadId(core.arrow), 0, [NodeId(alpha), NodeId(alpha)], setup).index
    budget = Budget(500)
    assert_false(_match_statement(writer[].view(), Span(params), UInt64(pair), 0, UInt64(wrong), instance, budget))
    budget = Budget(500)
    assert_false(_match_statement(writer[].view(), Span(params), UInt64(pair), 0, UInt64(core.prop), instance, budget),
                "a new attempt does not reuse successful pairs")

    # The same pair is a stripped variable first (right child), then rigid beneath a lambda (left child).
    var b0 = writer[].intern_node(HeadId(core.bvar), 0, Span(empty), setup)
    var inner = writer[].intern_node(HeadId(core.lam), 0, [NodeId(core.prop), b0], setup)
    var bad_inner = writer[].intern_node(HeadId(core.lam), 0, [NodeId(core.prop), NodeId(core.prop)], setup)
    var body = writer[].intern_node(HeadId(core.arrow), 0, [inner, b0], setup)
    var abstraction = writer[].intern_node(HeadId(core.lam), 0, [NodeId(core.prop), body], setup)
    var statement = writer[].intern_node(HeadId(core.forall_), 0, [NodeId(core.prop), abstraction], setup)
    var bad_target = writer[].intern_node(HeadId(core.arrow), 0, [bad_inner, NodeId(core.prop)], setup)
    var good_target = writer[].intern_node(HeadId(core.arrow), 0, [inner, NodeId(core.prop)], setup)
    var no_params = List[UInt64]()
    budget = Budget(500)
    assert_false(_match_statement(writer[].view(), Span(no_params), UInt64(statement.index), 1,
                                  UInt64(bad_target.index), instance, budget), "memo keys retain binder depth")
    budget = Budget(500)
    assert_true(_match_statement(writer[].view(), Span(no_params), UInt64(statement.index), 1,
                                 UInt64(good_target.index), instance, budget))
    assert_equal(instance.terms, [UInt64(core.prop)])


def main() raises:
    run()
