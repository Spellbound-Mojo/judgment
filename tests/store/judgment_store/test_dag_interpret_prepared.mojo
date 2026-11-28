"""Prepared IN-1 tables: work reuse, owner-scope lifetimes and fresh binder environments."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_shell import Expr, LibErrorKind, Session, arrow
from judgment_store import prepare_interpretation, transport_scoped_term
from store.judgment_store.dag_interpret_fixture import _core


def test_cross_session_preparation() raises:
    var base = _core()
    var source = Session.open(base, work=10000000)
    var target = Session.open(base, work=10000000)
    var images = List[Tuple[Expr, Expr]]()
    for i in range(24):
        var p = source.symbol(String("P", i), arrow(source.prop_type(), source.prop_type()))
        var q = target.symbol(String("Q", i), arrow(target.prop_type(), target.prop_type()))
        images.append((p, q))
    var x = source.fix(source.base(), "x", source.prop_type())
    var y = target.fix(target.base(), "y", target.prop_type())
    var first_term = images[0][0](x[1])
    var second_term = images[1][0](x[1])
    var expected = images[1][1](y[1])
    var source_scope = source.transaction()
    var target_scope = target.transaction()
    var prepare_work = Budget(1000000)
    var prepared = prepare_interpretation(source, target, base, images, prepare_work)
    var first_work = Budget(1000000)
    _ = prepared.scoped_term(source, target, base, x[0], y[0], first_term, [(x[1], y[1])], first_work)
    var second_work = Budget(1000000)
    var second = prepared.scoped_term(source, target, base, x[0], y[0], second_term, [(x[1], y[1])], second_work)
    assert_equal(second.node(), expected.node())
    var cold_work = Budget(1000000)
    var cold = transport_scoped_term(source, target, base, x[0], y[0], second_term, images,
                                     [(x[1], y[1])], cold_work)
    assert_equal(cold.node(), expected.node())
    var warm = UInt64(1000000) - second_work.remaining
    var cold_cost = UInt64(1000000) - cold_work.remaining
    var preparation = UInt64(1000000) - prepare_work.remaining
    assert_true(warm < cold_cost, "second operand skips signature scan and image-table validation")
    assert_true(preparation > warm, "preparation accounts for the image-table work")
    print("prepared work: prepare=", preparation, " first=", UInt64(1000000) - first_work.remaining,
          " second=", warm, " cold=", cold_cost)
    var budget = Budget(1000000)
    var kind = prepared.type_(source, target, base, source.prop_type(), budget)
    assert_equal(kind.node(), target.prop_type().node())
    # Source readback closes first. Only explicitly retained target handles survive.
    source_scope.discard()
    var retained = target_scope.commit(expressions=[second], types=[kind])
    assert_equal(retained.expressions()[0].node(), expected.node())
    var use = target.assume(y[0], retained.expressions()[0])
    assert_equal(target.hypothesis(use).statement().node(), expected.node())
    var code = -1
    try:
        _ = prepared.type_(source, target, base, source.prop_type(), budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code), "closed owning transaction invalidates prepared tables")

    source_scope = source.transaction()
    target_scope = target.transaction()
    var abandoned = prepare_interpretation(source, target, base, images, budget)
    # This result reuses a constant that already existed before the transaction.
    var borrowed_node = abandoned.term(source, target, base, images[0][0], budget)
    source_scope.discard()
    target_scope.discard()
    code = -1
    try:
        _ = borrowed_node.node()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "discard invalidates even a result reusing an older node")
    _ = images[0][1].node()
    source_scope = source.transaction()
    target_scope = target.transaction()
    code = -1
    try:
        _ = abandoned.term(source, target, base, images[0][0], budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code), "new transactions cannot revive the old prepared state")
    source_scope.discard()
    target_scope.discard()


def test_shared_session_preparation() raises:
    var base = _core()
    var session = Session.open(base)
    var prop = session.prop_type()
    var p = session.symbol("P", arrow(prop, prop))
    var q = session.symbol("Q", arrow(prop, prop))
    var x = session.fix(session.base(), "x", prop)
    var y = session.fix(session.base(), "y", prop)
    var z = session.fix(session.base(), "z", prop)
    var operand = p(x[1])
    var budget = Budget(1000000)
    var code = -1
    try:
        _ = prepare_interpretation(session, session, base, [(p, q)], budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code), "preparation requires an owning transaction")
    var tx = session.transaction()
    var prepared = prepare_interpretation(session, session, base, [(p, q)], budget)
    var at_y = prepared.scoped_term(session, session, base, x[0], y[0], operand, [(x[1], y[1])], budget)
    var at_z = prepared.scoped_term(session, session, base, x[0], z[0], operand, [(x[1], z[1])], budget)
    assert_equal(at_y.node(), q(y[1]).node())
    assert_equal(at_z.node(), q(z[1]).node())
    assert_true(at_y.node() != at_z.node(), "term memo is not reused across local environments")
    var closed = prepared.term(session, session, base, p(session.true_()), budget)
    assert_equal(closed.node(), q(session.true_()).node())
    var kind = prepared.type_(session, session, base, prop, budget)
    tx.discard()
    code = -1
    try:
        _ = kind.node()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "a cached base type result belongs to the transaction")
    tx = session.transaction()
    var fresh = prepare_interpretation(session, session, base, [(p, q)], budget)
    _ = session.symbol("new_declaration", prop)
    code = -1
    try:
        _ = fresh.term(session, session, base, p, budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code), "a changed signature invalidates prepared mappings")
    tx.discard()


def run() raises:
    test_cross_session_preparation()
    test_shared_session_preparation()
    print("PASS prepared interpretation mappings and transaction lifetimes")


def main() raises:
    run()
