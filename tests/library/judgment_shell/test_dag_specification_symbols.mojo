"""Checked specification metadata drives Constant order, unused filtering, parts and original lifetime (Y-2)."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true
from judgment_shell import LibError, LibErrorKind
from judgment_shell._dag_constants import Constant, dag_constant_from_formal
from judgment_shell._dag_declaration_accessors import dag_specification_symbols
from judgment_shell._dag_interpret_port import constant_key, expr_type
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Specification, dag_arrow, forall, implies
from judgment_shell.ws_session import Session
from library.support.dag_session_state import _EliminationState
from library.support.dag_identity import checked_bank
from termbank.dag import DagBank


def _type(d: Session, value: Expr) raises LibError -> TypeExpr:
    var owner = d._state.copy()
    return expr_type(d, value, owner[].budget)


def _key(d: Session, value: Expr) raises LibError -> UInt64:
    var owner = d._state.copy()
    return constant_key(d, value, owner[].budget)


def _spec(d: Session, prefix: String, erased: Bool = False) raises LibError -> Specification:
    var a = d.type_var(String(prefix, ".A"))
    var b = d.type_var(String(prefix, ".B"))
    var unused = d.type_var(String(prefix, ".Unused"))
    var f = d.symbol(String(prefix, ".function"), dag_arrow(a, b))
    var v = d.symbol(String(prefix, ".value"), a)
    var x = d.bound_var(String(prefix, ".x"), dag_arrow(a, b))
    var y = d.bound_var(String(prefix, ".y"), a)
    var z = d.bound_var(String(prefix, ".z"), d.prop_type())
    var result = d.true_() if erased else ((x == f) & ((y == v) & (z == d.true_())))
    var body = forall(x, forall(y, forall(z,
        implies(x == f, implies(y == v, implies(z == d.true_(), result))))))
    var parameters: List[TypeExpr] = [b, a, unused]
    var law = d.axiom(String(prefix, ".witness"), body, header_params=Optional(parameters^))
    return d.specification([String(prefix, ".chosen_function"), String(prefix, ".chosen_value"),
                            String(prefix, ".chosen_truth")], law)


def test_order_unused_parameters_and_parts() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=50000000)
    var dT = d.declare_type("T")
    for erased in [False, True]:
        var prefix = String("erased" if erased else "ordinary")
        var spec = _spec(d, prefix, erased)
        var current = dag_specification_symbols(d, spec)
        var formals = spec.constants()
        assert_equal(len(current), 3)
        var at = current[0].symbol([dT, d.prop_type()])
        assert_equal(at.format(), String(prefix, ".chosen_function"), "the chosen function at T, Prop")
        assert_equal(_type(d, at).node(), dag_arrow(d.prop_type(), dT).node(), "B,A order, despite A→B encounter")
        assert_equal(_type(d, current[1].symbol([d.prop_type()])).node(), d.prop_type().node())
        assert_equal(current[1].symbol([dT]).format(), String(prefix, ".chosen_value"), "the chosen value at T")
        assert_equal(current[2].symbol().format(), String(prefix, ".chosen_truth"), "all witness parameters unused here")
        assert_equal(_type(d, current[2].symbol()).node(), d.prop_type().node())
        var keys: List[UInt64] = [_key(d, at), _key(d, current[1].symbol([dT])), _key(d, current[2].symbol())]
        for i in range(3):
            assert_equal(keys[i], _key(d, formals[i]), "each Constant preserves its original declaration part")
            assert_equal(keys[i] >> 16, keys[0] >> 16, "the three parts share one specification declaration")
            assert_true(not current[i].is_overloaded())
        assert_true(keys[0] != keys[1] and keys[0] != keys[2] and keys[1] != keys[2])
        assert_equal(len(spec.law().type_params()), 3, "the full law header retains the unused parameter")
        if erased:
            assert_equal(d.cite(spec.law(), [dT, d.prop_type(), dT]).statement().node(), d.true_().node())
        assert_equal(len(spec.law().axioms()), 1, "the law assumes its witness axiom")
        var state = _EliminationState(d)
        var refused = False
        try:
            _ = current[0].symbol([dT, d.prop_type(), dT])
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "filtered unused parameters are not accepted as extra Constant arguments")
        state.unchanged(d)
        current.clear()
        assert_equal(len(dag_specification_symbols(d, spec)), 3, "returned list storage is independent")
    _ = bank.committed()


def test_retained_formals_and_original_lifetime() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=50000000)
    var foreign = Session._over(bank, view, 0, view.top(), work=50000000)
    var prop = d.prop_type()
    var snapshot = d.snapshot()
    var outer = d.transaction()
    var inner = d.transaction()
    var spec = _spec(d, "retained", True)
    var symbols = dag_specification_symbols(d, spec)
    var first = inner.commit(exprs=spec.constants(), facts=[spec.law()])
    var kept = outer.commit(exprs=first.expressions(), facts=first.facts())
    var original_id = kept.facts()[0].declaration()
    var header = kept.facts()[0].type_params()
    var restored = dag_constant_from_formal(d, kept.expressions()[0], header)
    assert_equal(_type(d, restored.symbol([prop, prop])).node(), dag_arrow(prop, prop).node())
    assert_equal(len(header), 3)
    assert_equal(d.cite(kept.facts()[0], [prop, prop, prop]).statement().node(), d.true_().node())
    var state = _EliminationState(d)
    var refused = False
    try:
        _ = dag_specification_symbols(d, spec)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "retained parts do not manufacture a replacement Specification handle")
    state.unchanged(d)
    refused = False
    try:
        _ = symbols[0].symbol([prop, prop])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "original Constant pins are not silently rebound by a transaction commit")
    state.unchanged(d)
    d.rollback(snapshot)
    var replacement = _spec(d, "retained", True)
    assert_equal(replacement.law().declaration(), original_id, "same-name declaration id is deliberately reused")
    state = _EliminationState(d)
    refused = False
    try:
        _ = restored.symbol([prop, prop])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the retained Constant still pins the dropped original generation")
    state.unchanged(d)
    var fresh = dag_specification_symbols(d, replacement)
    assert_equal(_type(d, fresh[0].symbol([prop, prop])).node(), dag_arrow(prop, prop).node())
    var remote = _spec(foreign, "remote")
    state = _EliminationState(d)
    refused = False
    try:
        _ = dag_specification_symbols(d, remote)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    state.unchanged(d)
    _ = bank.committed()


def _limit_attempt(grant: Optional[UInt64] = None) raises -> UInt64:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=50000000)
    var spec = _spec(d, "bounded")
    var state = _EliminationState(d)
    var saved = d.work_remaining()
    if grant:
        assert_true(grant.value() < saved)
        d.spend(saved - grant.value())
    var start = d.work_remaining()
    var result = Optional[List[Constant]]()
    try:
        result = dag_specification_symbols(d, spec)
    except e:
        assert_equal(e.kind, LibErrorKind.LIMIT)
    var cost = start - d.work_remaining()
    d.add_work(saved - d.work_remaining())
    if grant:
        assert_true(not result, "every fresh probe below measured success cost refuses directly with LIMIT")
        state.unchanged(d)
        assert_equal(len(dag_specification_symbols(d, spec)), 3, "the same specification retries after new allowance")
    else:
        assert_true(Bool(result))
        assert_equal(len(result.value()), 3)
    _ = bank.committed()
    return cost


def test_limits_and_same_handle_retry() raises:
    var measured = _limit_attempt()
    assert_true(measured > 3 and measured < 1000000)
    var grants: List[UInt64] = [0, measured // 2, measured - 1]
    for grant in grants:
        _ = _limit_attempt(Optional(grant))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
