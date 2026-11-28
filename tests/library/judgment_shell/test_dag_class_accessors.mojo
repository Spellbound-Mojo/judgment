"""Class Constant readback preserves own order, checked schemes, instance use and original lifetime (Y-8)."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true
from judgment_shell import LibError, LibErrorKind
from judgment_shell._dag_class_accessors import dag_class_parameters
from judgment_shell._dag_constants import Constant
from judgment_shell._dag_interpret_port import constant_key, expr_type
from judgment_shell._dag_views import dag_view
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Class, Expr, dag_arrow
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core
from library.support.dag_identity import checked_bank
from library.support.dag_session_state import _EliminationState
from termbank.dag import DagBank


def _type(d: Session, value: Expr) raises LibError -> TypeExpr:
    var owner = d._state.copy()
    return expr_type(d, value, owner[].budget)


def _key(d: Session, value: Expr) raises LibError -> UInt64:
    var owner = d._state.copy()
    return constant_key(d, value, owner[].budget)


def _hierarchy(d: Session, prefix: String) raises LibError -> Tuple[Class, Expr, Expr, Expr, Expr]:
    var base = d.class_(String(prefix, ".Base"))
    var a = base.type_var(String(prefix, ".A"))
    var inherited = base._parameter(String(prefix, ".inherited"), a)
    var superclass = base.finish(d.true_())
    var child = d.class_(String(prefix, ".Child"))
    child.superclass(superclass)
    var b = child.type_var(String(prefix, ".B"))
    var first = child._parameter(String(prefix, ".first"), b)
    # A separate class between the two own parameters defeats a declaration-range or inherited-parameter scan.
    var elsewhere = d.class_(String(prefix, ".Elsewhere"))
    var e = elsewhere.type_var(String(prefix, ".E"))
    var unrelated = elsewhere._parameter(String(prefix, ".unrelated"), e)
    _ = elsewhere.finish(d.true_())
    var second = child._parameter(String(prefix, ".second"), dag_arrow(b, b))
    return (child.finish(d.true_()), first, second, inherited, unrelated)


def test_own_order_scheme_and_instance_use() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=50000000)
    var t = d.declare_type("T")
    var made = _hierarchy(d, "ordered")
    var current = dag_class_parameters(d, made[0])
    assert_equal(len(current), 2)
    var own = d._class_parameter_declarations(made[0])
    var formals: List[Expr] = [made[1], made[2]]
    var names: List[String] = ["ordered.first", "ordered.second"]
    for i in range(2):
        assert_true(current[i].is_overloaded())
        assert_equal(current[i].symbol([t]).format(), names[i], "the parameter at T")
        assert_equal(_key(d, current[i].symbol([t])), _key(d, formals[i]), "exact own parameter in declaration order")
        assert_equal(_key(d, current[i].symbol([t])) >> 16, UInt64(own[i].declaration()))
        assert_true(_key(d, current[i].symbol([t])) != _key(d, made[3]), "inherited parameter is excluded")
        assert_true(_key(d, current[i].symbol([t])) != _key(d, made[4]), "interleaved unrelated parameter is excluded")
    assert_equal(_type(d, current[0].symbol([t])).node(), t.node())
    assert_equal(_type(d, current[1].symbol([t])).node(), dag_arrow(t, t).node())
    var allowance_owner = d._state.copy()
    var inspected = dag_view(d, made[2], allowance_owner[].budget)
    ref header = inspected.constant()[1]
    assert_equal(len(header), 1, "Y-8's original scheme has exactly the class alpha")
    assert_equal(current[1].symbol(header).node(), made[2].node(), "formal readback preserves the original alpha")
    var actual = d.symbol("actual", dag_arrow(t, t))
    var equation = d.instance_definition(current[1].symbol(header), [t], actual)
    assert_equal(equation.format(), "⊢ ordered.second = actual", "the returned Constant defines the same exact instance")
    assert_equal(d.cite(equation).statement().node(), (current[1].symbol([t]) == actual).node())
    assert_equal(len(equation.axioms()), 0)
    for count in [0, 2]:
        var args = List[TypeExpr]()
        if count:
            args = [t, t]
        var state = _EliminationState(d)
        var refused = False
        try:
            _ = current[0].symbol(args)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "every parameter requires exactly its original single type argument")
        state.unchanged(d)
    current.clear()
    assert_equal(len(dag_class_parameters(d, made[0])), 2, "returned list storage is independent")
    var empty = d.class_("Empty")
    _ = empty.type_var("EmptyAlpha")
    assert_equal(len(dag_class_parameters(d, empty.finish(d.true_()))), 0)
    _ = bank.committed()


def test_foreign_stale_and_reused_declarations() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=50000000)
    var foreign = Session._over(bank, view, 0, view.top(), work=50000000)
    var prop = d.prop_type()
    var remote = _hierarchy(foreign, "remote")
    var state = _EliminationState(d)
    var refused = False
    try:
        _ = dag_class_parameters(d, remote[0])
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    state.unchanged(d)
    var tx = d.transaction()
    var original = _hierarchy(d, "dropped")
    var constants = dag_class_parameters(d, original[0])
    var original_key = _key(d, constants[0].symbol([prop]))
    tx.discard()
    state = _EliminationState(d)
    refused = False
    try:
        _ = dag_class_parameters(d, original[0])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    state.unchanged(d)
    var replacement = _hierarchy(d, "dropped")
    var fresh = dag_class_parameters(d, replacement[0])
    assert_equal(_key(d, fresh[0].symbol([prop])), original_key, "exact declaration id is deliberately reused")
    state = _EliminationState(d)
    refused = False
    try:
        _ = dag_class_parameters(d, original[0])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "same-name replacement does not revive the old Class")
    state.unchanged(d)
    refused = False
    try:
        _ = constants[0].symbol([prop])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "returned Constants pin the original declaration generation")
    state.unchanged(d)
    var alien = foreign.prop_type()
    refused = False
    try:
        _ = fresh[0].symbol([alien])
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    state.unchanged(d)
    assert_equal(_type(d, fresh[0].symbol([prop])).node(), prop.node())
    _ = bank.committed()


def test_retained_declarations_and_reopened_class() raises:
    var d = Session.open(_core(), work=50000000)
    var prop = d.prop_type()
    var outer = d.transaction()
    var inner = d.transaction()
    var made = _hierarchy(d, "retained")
    var original = dag_class_parameters(d, made[0])
    var first = inner.commit(declarations=d._class_parameter_declarations(made[0]))
    var kept = outer.commit(declarations=first.declarations())
    # The shared retention API has no Class channel. Re-import the class through its checked public lookup;
    # its parameter declarations above are independently retained through both generations.
    var class_ = d.import_class("retained.Child")
    var current = dag_class_parameters(d, class_)
    assert_equal(len(current), 2)
    for i in range(2):
        assert_equal(_key(d, current[i].symbol([prop])) >> 16, UInt64(kept.declarations()[i].declaration()))
        assert_equal(_key(d, current[i].symbol([prop])), _key(d, d.parameter_formal(kept.declarations()[i])))
    var state = _EliminationState(d)
    var refused = False
    try:
        _ = dag_class_parameters(d, made[0])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "retaining parameter declarations does not retain the original Class handle")
    state.unchanged(d)
    refused = False
    try:
        _ = original[0].symbol([prop])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    state.unchanged(d)
    var displays: List[String] = [current[0].symbol([prop]).format(), current[1].symbol([prop]).format()]
    var reopened = Session.open(d.seal(), work=50000000)
    var imported = dag_class_parameters(reopened, reopened.import_class("retained.Child"))
    assert_equal(len(imported), 2)
    for i in range(2):
        assert_true(imported[i].is_overloaded())
        assert_equal(imported[i].symbol([reopened.prop_type()]).format(), displays[i])


def _limit_attempt(grant: Optional[UInt64] = None) raises -> UInt64:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=50000000)
    var made = _hierarchy(d, "bounded")
    var before = _EliminationState(d)
    var saved = d.work_remaining()
    if grant:
        assert_true(grant.value() < saved)
        d.spend(saved - grant.value())
    var start = d.work_remaining()
    var result = Optional[List[Constant]]()
    try:
        result = dag_class_parameters(d, made[0])
    except e:
        assert_equal(e.kind, LibErrorKind.LIMIT)
    var cost = start - d.work_remaining()
    d.add_work(saved - d.work_remaining())
    if grant:
        assert_true(not result, "fresh allowances below the measured complete batch cost refuse")
        before.unchanged(d)
        assert_equal(len(dag_class_parameters(d, made[0])), 2, "the same Class retries after replenishing work")
    else:
        assert_true(Bool(result))
        assert_equal(len(result.value()), 2)
    _ = bank.committed()
    return cost


def test_limits_and_same_handle_retry() raises:
    var measured = _limit_attempt()
    assert_true(measured > 3 and measured < 1000000)
    # The final Constant is allocated only after its last charge; cost-1 reaches a late partial-batch refusal.
    var grants: List[UInt64] = [0, measured // 2, measured - 1]
    for grant in grants:
        _ = _limit_attempt(Optional(grant))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
