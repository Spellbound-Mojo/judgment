"""IN-1 syntax transport under existing proof frames, independently checked in the target."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_shell import (
    Expr, Frame, LibErrorKind, Session, Snapshot, arrow, lambda_, let_, require_scope, transport_fix,
)
from judgment_store import transport_scoped_term
from store.judgment_store.dag_interpret_fixture import _binary_base, _core, _decls, _top


def test_predicate_under_fix() raises:
    var base = _core()
    var source = Session.open(base)
    var target = Session.open(base)
    var p = source.symbol("P", arrow(source.prop_type(), source.prop_type()))
    var q = target.symbol("Q", arrow(target.prop_type(), target.prop_type()))
    var x = source.fix(source.base(), "x", source.prop_type())
    var y = target.fix(target.base(), "y", target.prop_type())
    var original = p(x[1])
    var expected = q(y[1])
    var source_top = _top(source)
    var declarations = _decls(target)
    var budget = Budget(100000)
    var result = transport_scoped_term(source, target, base, x[0], y[0], original,
                                       [(p, q)], [(x[1], y[1])], budget)
    assert_equal(result.node(), expected.node(), "P(x) translates to independently constructed Q(y)")
    assert_equal(_top(source), source_top, "source readback is discarded")
    assert_equal(_decls(target), declarations, "expression transport publishes no declaration")
    var assumption = target.assume(y[0], result)
    assert_equal(target.hypothesis(assumption).statement().node(), expected.node(), "result is usable at the supplied target frame")


def run() raises:
    test_predicate_under_fix()
    test_binders_and_environments()
    test_scoped_refusals_and_retry()
    test_wide_scope_budget()
    print("PASS scoped terms: fixed predicates, binders, sharing, ancestry, rollback and retry")


def test_binders_and_environments() raises:
    var base = _binary_base()
    var source = Session.open(base)
    var target = Session.open(base)
    var p = source.symbol("P", arrow(source.prop_type(), source.prop_type()))
    var q = target.symbol("Q", arrow(target.prop_type(), target.prop_type()))
    var budget = Budget(1000000)
    # The display hints of outer and inner source locals are both x.
    var x = transport_fix(source, source.base(), source.prop_type(), budget)
    var y = target.fix(target.base(), "y", target.prop_type())
    var inner = transport_fix(source, x[0], source.prop_type(), budget)
    var target_inner = target.fix(y[0], "z", target.prop_type())
    var shared = p(x[1])
    var target_shared = q(y[1])
    var body = source.import_symbol("g")(shared, inner[1])
    var expected_body = target.import_symbol("g")(target_shared, target_inner[1])
    var abstraction = lambda_(inner[1], body)
    var expected_lambda = lambda_(target_inner[1], expected_body)
    var result = transport_scoped_term(source, target, base, x[0], y[0], abstraction,
                                       [(p, q)], [(x[1], y[1])], budget)
    assert_equal(result.node(), expected_lambda.node(), "fixed local below same-named lambda binder")
    # shared occurs in the outer value environment and again in the inner body environment.
    var let_val = let_(source, inner[1], shared, body, budget)
    var expected_let = let_(target, target_inner[1], target_shared, expected_body, budget)
    var let_result = transport_scoped_term(source, target, base, x[0], y[0], let_val,
                                           [(p, q)], [(x[1], y[1])], budget)
    assert_equal(let_result.node(), expected_let.node(), "one shared subterm in two binder environments")
    var argument = target.true_()
    var used = target.assume(y[0], result(argument))
    assert_equal(target.hypothesis(used).statement().node(), expected_lambda(argument).node())
    require_scope(target, y[0], let_result, budget)


def _refused(source: Session, target: Session, base: Snapshot, sf: Frame, tf: Frame,
             term: Expr, constants: List[Tuple[Expr, Expr]], locals: List[Tuple[Expr, Expr]],
             expected: LibErrorKind, allowance: UInt64 = 1000000) raises:
    var source_top = _top(source)
    var target_top = _top(target)
    var source_decls = _decls(source)
    var target_decls = _decls(target)
    var budget = Budget(allowance)
    var code = -1
    try:
        _ = transport_scoped_term(source, target, base, sf, tf, term, constants, locals, budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(expected.code), String("scoped refusal with allowance ", allowance))
    assert_equal(_top(source), source_top, "source rollback")
    assert_equal(_top(target), target_top, "target rollback")
    assert_equal(_decls(source), source_decls, "no source declaration leaks")
    assert_equal(_decls(target), target_decls, "no target declaration leaks")


def test_scoped_refusals_and_retry() raises:
    var base = _core()
    var source = Session.open(base, work=10000000)
    var target = Session.open(base, work=10000000)
    var foreign = Session.open(base)
    var p = source.symbol("P", arrow(source.prop_type(), source.prop_type()))
    var q = target.symbol("Q", arrow(target.prop_type(), target.prop_type()))
    var x = source.fix(source.base(), "x", source.prop_type())
    var sibling_x = source.fix(source.base(), "sibling_x", source.prop_type())
    var y = target.fix(target.base(), "y", target.prop_type())
    var sibling_y = target.fix(target.base(), "sibling_y", target.prop_type())
    var wrong = target.fix(y[0], "wrong", arrow(target.prop_type(), target.prop_type()))
    var term = p(x[1])
    _refused(source, target, base, x[0], y[0], term, [(p, q)], [], LibErrorKind.SHAPE)
    _refused(source, target, base, x[0], y[0], term, [(p, q)], [(sibling_x[1], y[1])], LibErrorKind.SHAPE)
    _refused(source, target, base, x[0], y[0], term, [(p, q)], [(x[1], sibling_y[1])], LibErrorKind.SHAPE)
    _refused(source, target, base, x[0], wrong[0], term, [(p, q)], [(x[1], wrong[1])], LibErrorKind.SHAPE)
    _refused(source, target, base, x[0], foreign.base(), term, [(p, q)], [(x[1], y[1])], LibErrorKind.WRONG_KERNEL)
    _refused(source, target, base, foreign.base(), y[0], term, [(p, q)], [(x[1], y[1])], LibErrorKind.WRONG_KERNEL)
    var tx = target.transaction()
    var stale = target.fix(y[0], "stale", target.prop_type())
    tx.discard()
    _refused(source, target, base, x[0], y[0], term, [(p, q)], [(x[1], stale[1])], LibErrorKind.KERNEL)
    _refused(source, target, base, x[0], stale[0], term, [(p, q)], [(x[1], y[1])], LibErrorKind.KERNEL)
    var budget = Budget(1000000)
    var result = transport_scoped_term(source, target, base, x[0], y[0], term, [(p, q)], [(x[1], y[1])], budget)
    var spent = UInt64(1000000) - budget.remaining
    assert_true(spent > 2)
    _refused(source, target, base, x[0], y[0], term, [(p, q)], [(x[1], y[1])], LibErrorKind.LIMIT, spent - 1)
    budget = Budget(1000000)
    var retry = transport_scoped_term(source, target, base, x[0], y[0], term, [(p, q)], [(x[1], y[1])], budget)
    assert_equal(retry.node(), result.node(), "retry in the same sessions")
    var assumption = target.assume(y[0], retry)
    assert_equal(target.hypothesis(assumption).statement().node(), q(y[1]).node(), "retry is usable under target fix")


def test_wide_scope_budget() raises:
    var source = Session.open(_core(), work=10000000)
    var kind = source.prop_type()
    for _ in range(128):
        kind = arrow(source.prop_type(), kind)
    var f = source.symbol("wide", kind)
    var x = source.fix(source.base(), "x", source.prop_type())
    var arguments = List[Expr]()
    for _ in range(127):
        arguments.append(source.true_())
    arguments.append(x[1])
    var term = f.apply(arguments)
    var budget = Budget(16)
    var code = -1
    try:
        require_scope(source, x[0], term, budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.LIMIT.code), "closed siblings are charged before enqueueing")


def main() raises:
    run()
