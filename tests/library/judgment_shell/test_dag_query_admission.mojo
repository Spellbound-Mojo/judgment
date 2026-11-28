"""Real captured queries preserve checker diagnostics and charge cold/warm literal payloads."""
from std.testing import assert_equal, assert_true
from apn_mojo import Integer
from termbank import Budget
from termbank.dag import FactKey, FactRow, NodeId, PoolId, TheoryId, NONE
from termbank.dag import RULE_EQ_REFL
from judgment_core import LiteralImpl, LiteralValue, RefusalKind
from judgment_core.checker_base import DETAIL_OPEN, NO_OPERAND
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_state import _begin
from judgment_shell._ws_rows import _atom_row, _settle
from judgment_shell._ws_handles import Expr, dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_theory import DagTheory
from judgment_shell._dag_views import dag_view
from library.judgment_shell.ws_literal_fixture import _Int, _binds
from library.judgment_shell.ws_session_fixture import _core


def diagnostic() raises:
    var d = Session.open(_core(), 10_000_000)
    var x = d.bound_var("x", d.prop_type())
    var lam = dag_lambda(x, x)
    # Deliberately malformed input: a loose physical bound child is not a standalone term.
    var bound = d._state[].ws[][].verified_view().child(NodeId(lam.node()), 1).index
    var bad = Expr(d._state, d._state[].epoch, _atom_row(d._state[], bound, "loose"))
    var query = DagTheory(d)
    var budget = Budget(100_000)
    try:
        _ = dag_view(d, query, bad, budget)
        raise LibError(LibErrorKind.FORMAT, "loose syntax passed the real query")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
        assert_true(Bool(error.check_fail))
        assert_equal(error.check_fail.value().kind, RefusalKind.ILL_TYPED)
        assert_equal(error.check_fail.value().detail, DETAIL_OPEN)
        assert_equal(error.check_fail.value().operand, NO_OPERAND)
        assert_true(not error.refusal, "a node query has no proof row")
        assert_true(not error.kernel_kind)
        var copy = error._with_message("consumer context")
        assert_equal(copy.check_fail.value().detail, DETAIL_OPEN)


def literals() raises:
    var z = _Int(Session.open(_core(), 100_000_000))
    var laws = z.literal_laws()
    var add = z.acu_laws(z.add, z.zero, "add")
    var mul = z.acu_laws(z.mul, z.one, "mul")
    var independent = z.d.symbol("independent", dag_arrow(z.t, dag_arrow(z.t, z.t)))
    var extra = z.acu_laws(independent, z.zero, "extra")
    var pair = z.d.symbol("pair", dag_arrow(z.t, dag_arrow(z.t, z.t)))
    _ = z.d.acu_operator(z.add, z.zero, add[0], add[1], add[2])
    _ = z.d.acu_operator(z.mul, z.one, mul[0], mul[1], mul[2])
    var kind = z.d.literal_kind("integers", LiteralImpl.EXACT_INTEGER, z.t, None, _binds(z), laws)
    var capture = DagTheory(z.d)
    var frame = z.d.base()
    _ = z.d.acu_operator(independent, z.zero, extra[0], extra[1], extra[2])
    var digits = String("123456789")
    for _ in range(8):
        digits += digits.copy()
    var literal = z.d.literal(kind, LiteralValue(Integer(digits)))
    var node = literal.node()
    var bank = z.d._state[].ws[][].verified_view()
    var bytes = UInt64(bank.pool_length(PoolId(UInt32(bank.node(NodeId(node)).payload))))
    assert_true(bytes > 512)
    var summary = FactRow(NONE, NONE, NONE, NONE, NONE, NONE, NONE, 0, 0)
    assert_true(not bank.fact(FactKey(NodeId(node), TheoryId(capture._signature)), summary), "cold original-signature fact")
    var short = Budget(bytes // 2)
    try:
        _ = dag_view(z.d, capture, literal, short)
        raise LibError(LibErrorKind.FORMAT, "insufficient payload allowance accepted")
    except error:
        assert_equal(error.kind, LibErrorKind.LIMIT)
    assert_true(not z.d._state[].ws[][].verified_view().fact(FactKey(NodeId(node), TheoryId(capture._signature)), summary))
    z.d._state[].fmt_charge(z.d._state[].budget.remaining - bytes // 2)
    var budget = Budget(10_000_000)
    try:
        _ = dag_view(z.d, capture, literal, budget)
        raise LibError(LibErrorKind.FORMAT, "insufficient session payload allowance accepted")
    except error:
        assert_equal(error.kind, LibErrorKind.LIMIT)
    z.d.add_work(100_000_000)
    budget = Budget(10_000_000)
    var layer = dag_view(z.d, capture, literal, budget)
    assert_equal(String(layer.literal()[1].value()), digits)
    var cold_cost = UInt64(10_000_000) - budget.remaining
    # Warm the old-signature fact through a checked proof row, not an injected cache answer.
    _begin(z.d._state[])
    _ = z.d._state[].engine.nd_row(RULE_EQ_REFL, [UInt64(frame.context()), UInt64(node)], z.d._state[].work, at=frame.context())
    _settle(z.d._state[])
    assert_true(z.d._state[].ws[][].verified_view().fact(FactKey(NodeId(node), TheoryId(capture._signature)), summary),
                "checked row publishes the original-signature fact")
    var warm_short = Budget(bytes // 2)
    try:
        _ = dag_view(z.d, capture, literal, warm_short)
        raise LibError(LibErrorKind.FORMAT, "warm cache bypassed payload charge")
    except error:
        assert_equal(error.kind, LibErrorKind.LIMIT)
    var shared = pair(literal, literal)
    var single_budget = Budget(10_000_000)
    capture._preflight(node, single_budget)
    var single = UInt64(10_000_000) - single_budget.remaining
    var shared_budget = Budget(10_000_000)
    capture._preflight(shared.node(), shared_budget)
    var shared_cost = UInt64(10_000_000) - shared_budget.remaining
    assert_equal(shared_cost, single + 4, "root, two edges, and repeated child visit; payload charged only once")
    budget = Budget(10_000_000)
    _ = dag_view(z.d, capture, shared, budget)
    var exact = Budget(cold_cost)
    assert_equal(String(dag_view(z.d, capture, literal, exact).literal()[1].value()), digits)
    assert_equal(exact.remaining, UInt64(0))


def main() raises:
    diagnostic()
    literals()
    print("PASS query checker provenance and literal payload admission")
