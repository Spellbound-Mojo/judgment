"""Pinned Constant adaptation and named equality/negation preserve checked identity and old authoring behavior."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank, T_DECL
from judgment_shell import LibErrorKind, Session, arrow, eq, implies, not_
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, dag_arrow, forall, implies
from judgment_shell.ws_session import Session
from judgment_shell._dag_constants import Constant, dag_constant_from_formal
from judgment_shell._dag_declaration_accessors import dag_specification_symbols
from judgment_shell._dag_interpret_port import constant_key, expr_type
from judgment_shell._dag_proof import dag_proof
from library.support.dag_identity import checked_bank
from library.support.dag_session_state import _EliminationState


def _decls(d: Session) raises -> Int:
    return Int(d._state[].ws[][].mark().counts[T_DECL])


def _key(d: Session, expression: Expr) raises -> UInt64:
    var allowance_owner = d._state.copy()
    return constant_key(d, expression, allowance_owner[].budget)


def _type(d: Session, expression: Expr) raises -> TypeExpr:
    var allowance_owner = d._state.copy()
    return expr_type(d, expression, allowance_owner[].budget)


def _refuse(d: Session, formal: Expr, header: List[TypeExpr], kind: LibErrorKind) raises:
    var before = _EliminationState(d)
    var refused = False
    try:
        _ = dag_constant_from_formal(d, formal, header)
    except e:
        refused = e.kind == kind
    assert_true(refused)
    before.unchanged(d)


def test_reordered_ordinary_and_overloaded_formals() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var T = s.declare_type("T")
    var dT = d.declare_type("T")
    var prop = d.prop_type()
    var A = d.type_var("A")
    var B = d.type_var("B")
    var unused = d.type_var("Unused")
    for overloaded in range(2):
        var name = String("adapted", overloaded)
        var old = s.overloaded(name) if overloaded else s.symbol(name)
        var oldB = old.type_var("B")
        var oldA = old.type_var("A")
        var original = old.finish(arrow(oldA, oldB))
        var formal = d.symbol(name, dag_arrow(A, B), overloaded=Bool(overloaded))
        var declarations = _decls(d)
        var current = dag_constant_from_formal(d, formal, [B, unused, A])
        assert_equal(_decls(d), declarations, "adapting existing evidence creates no declaration")
        assert_equal(current.is_overloaded(), original.is_overloaded(), "overload kind comes from the checked declaration")
        var instance = current.symbol([dT, prop])
        var expected = original.symbol([T, s.prop_type()])
        assert_equal(instance.format(), expected.format())
        assert_equal(_type(d, instance).node(), dag_arrow(prop, dT).node(), "filtered B,A header differs from stored A,B")
        assert_equal(instance(d.true_()).format(), expected(s.true_()).format())
        assert_equal(_key(d, instance), _key(d, formal), "instantiation retains the original declaration and part")
        var fallback = dag_constant_from_formal(d, formal, [unused])
        assert_equal(_type(d, fallback.symbol([dT, prop])).node(), dag_arrow(dT, prop).node(),
                     "formal variables absent from the producer header follow in stored order")
        var body = d.symbol(String("body", overloaded), dag_arrow(prop, dT))
        if overloaded:
            var equation = d.instance_definition(formal, [prop, dT], body)
            assert_equal(d.cite(equation).statement().node(), (instance == body).node())
            assert_equal(len(equation.axioms()), 0)
        else:
            var refused = False
            try:
                _ = d.instance_definition(formal, [prop, dT], body)
            except e:
                refused = e.kind == LibErrorKind.SHAPE
            assert_true(refused, "an ordinary source is not promoted to overloaded by adaptation")
    var mono = d.symbol("mono", prop)
    var wrapped = dag_constant_from_formal(d, mono, [unused])
    assert_equal(wrapped.symbol().node(), mono.node(), "all unused producer parameters are filtered")
    _ = bank.committed()


def test_specification_parts_and_witness_header_filtering() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var old_f = s.symbol("pick_function")
    var fA = old_f.type_var("A")
    var fB = old_f.type_var("B")
    var pick_f = old_f.finish(arrow(fA, fB))
    var old_a = s.symbol("pick_value")
    var aA = old_a.type_var("A")
    var pick_a = old_a.finish(aA)
    var dfA = d.type_var("fA")
    var dfB = d.type_var("fB")
    _ = d.symbol("pick_function", dag_arrow(dfA, dfB))
    _ = d.symbol("pick_value", dfA)
    var witness = s.axiom("witness")
    var B = witness.type_var("B")
    var A = witness.type_var("A")
    _ = witness.type_var("Unused")
    var x = witness.var("x", arrow(A, B))
    var y = witness.var("y", A)
    var fx = pick_f.symbol([A, B])
    var ay = pick_a.symbol([A])
    var old_law = witness.finish(implies(x == fx, implies(y == ay, (x == fx) & (y == ay))))
    var old_spec = s.specification(["chosen_function", "chosen_value"], old_law)
    var old_symbols = dag_specification_symbols(s, old_spec)

    var header = dag_proof(d)
    var dB = header.type_var("B")
    var dA = header.type_var("A")
    var unused = header.type_var("Unused")
    var dx = d.bound_var("x", dag_arrow(dA, dB))
    var dy = d.bound_var("y", dA)
    var dfx = d.import_symbol("pick_function", [dA, dB])
    var day = d.import_symbol("pick_value", [dA])
    var parameters: List[TypeExpr] = [dB, dA, unused]
    var body = forall(dx, forall(dy, implies(dx == dfx,
        implies(dy == day, (dx == dfx) & (dy == day)))))
    var law = d.axiom("witness", body, header_params=Optional(parameters.copy()))
    var spec = d.specification(["chosen_function", "chosen_value"], law)
    var formals = spec.constants()
    var declarations = _decls(d)
    var function = dag_constant_from_formal(d, formals[0], parameters)
    var value = dag_constant_from_formal(d, formals[1], parameters)
    assert_equal(_decls(d), declarations)
    var function_key = _key(d, formals[0])
    var value_key = _key(d, formals[1])
    assert_equal(function_key >> 16, value_key >> 16, "specification constants share one declaration")
    assert_true(function_key != value_key, "their checked part identities are distinct")
    var T = s.declare_type("T")
    var dT = d.declare_type("T")
    var instantiated_function = function.symbol([dT, d.prop_type()])
    var instantiated_value = value.symbol([d.prop_type()])
    assert_equal(instantiated_function.format(), old_symbols[0].symbol([T, s.prop_type()]).format())
    assert_equal(instantiated_value.format(), old_symbols[1].symbol([s.prop_type()]).format())
    assert_equal(_type(d, instantiated_function).node(), dag_arrow(d.prop_type(), dT).node())
    assert_equal(_type(d, instantiated_value).node(), d.prop_type().node())
    assert_equal(_key(d, instantiated_function), function_key)
    assert_equal(_key(d, instantiated_value), value_key)
    assert_true(not function.is_overloaded() and not value.is_overloaded())
    assert_equal(len(spec.law().axioms()), 1, "adapting symbols neither adds nor removes the checked witness dependency")
    _ = bank.committed()


def test_formal_validation_and_original_lifetime() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var remote = Session._over(bank, view, 0, view.top(), work=10000000)
    var A = d.type_var("A")
    var B = d.type_var("B")
    var formal = d.symbol("formal", dag_arrow(A, B))
    var prop = d.prop_type()
    _refuse(d, formal, [A, A], LibErrorKind.SHAPE)
    _refuse(d, formal, [prop], LibErrorKind.SHAPE)
    _refuse(d, formal, [remote.type_var("foreign")], LibErrorKind.WRONG_KERNEL)
    _refuse(d, remote.symbol("foreign", remote.prop_type()), List[TypeExpr](), LibErrorKind.WRONG_KERNEL)
    _refuse(d, d.bound_var("local", prop), List[TypeExpr](), LibErrorKind.SHAPE)
    _refuse(d, d.import_symbol("formal", [prop, prop]), List[TypeExpr](), LibErrorKind.SHAPE)
    _refuse(d, d.import_symbol("formal", [A, A]), [A], LibErrorKind.SHAPE)
    var owner = dag_proof(d)
    var other = dag_proof(d)
    var a = owner.type_var("a")
    var b = other.type_var("b")
    _refuse(d, formal, [a, b], LibErrorKind.SHAPE)
    var scope = d.transaction()
    var stale_type = d.type_var("stale")
    scope.discard()
    _refuse(d, formal, [stale_type], LibErrorKind.KERNEL)

    scope = d.transaction()
    var ephemeral = d.symbol("ephemeral", A)
    var expired = dag_constant_from_formal(d, ephemeral, [A])
    var old_key = _key(d, ephemeral)
    scope.discard()
    var replacement = d.symbol("ephemeral", A)
    var live = dag_constant_from_formal(d, replacement, [A])
    assert_equal(_key(d, replacement), old_key, "the declaration and part numbers are deliberately reused")
    var before = _EliminationState(d)
    var refused = False
    try:
        _ = expired.symbol([prop])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the original pin cannot resolve the same-name replacement")
    before.unchanged(d)
    _refuse(d, ephemeral, [A], LibErrorKind.KERNEL)
    assert_equal(live.symbol([prop]).format(), "ephemeral")
    assert_equal(_type(d, live.symbol([prop])).node(), prop.node())
    _ = bank.committed()


def test_adapter_copy_limits_and_retry() raises:
    # This covers the adapter's slots and comparisons. Shared views' type-variable-name byte charges are a
    # separate prerequisite; the short-name fixture does not claim that arbitrary name copies are bounded.
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var A = d.type_var("A")
    var B = d.type_var("B")
    var formal = d.symbol("bounded", dag_arrow(A, B))
    var prop = d.prop_type()
    var parameters: List[TypeExpr] = [B, A]
    for i in range(14):
        parameters.append(d.type_var(String("Unused", i)))
    var before = _EliminationState(d)
    var declarations = _decls(d)
    var result = Optional[Constant]()
    for allowance in range(4096):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var exhausted = False
        try:
            result = dag_constant_from_formal(d, formal, parameters)
        except e:
            exhausted = e.kind == LibErrorKind.LIMIT
        d._state[].budget.remaining = 10000000
        if result:
            assert_true(allowance > 16, "all sixteen producer-header slots are charged")
            break
        assert_true(exhausted, "every short adapter allowance preserves typed LIMIT")
        before.unchanged(d)
        assert_equal(formal.format(), "bounded")
    assert_true(Bool(result), "the same source and header retry within the finite allowance sweep")
    assert_equal(_decls(d), declarations, "successful adaptation also leaves the declaration set unchanged")
    var constant = result.value()
    var T = d.declare_type("T")
    parameters[0] = A
    assert_equal(_type(d, constant.symbol([T, prop])).node(), dag_arrow(prop, T).node(),
                 "the adapter owns its order instead of borrowing the producer list")
    _ = bank.committed()


def test_named_equality_and_negation() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var T = s.declare_type("T")
    var dT = d.declare_type("T")
    var a = s.symbol("a", T)
    var b = s.symbol("b", T)
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)
    var p = s.prop("p")
    var dp = d.symbol("p", d.prop_type())
    var declarations = _decls(d)
    var equality = eq(da, db)
    var negation = not_(dp)
    assert_equal(equality.format(), eq(a, b).format())
    assert_equal(negation.format(), not_(p).format())
    assert_equal(equality.node(), (da == db).node())
    assert_equal(negation.node(), (~dp).node())
    assert_equal(_type(d, equality).node(), d.prop_type().node())
    assert_equal(_type(d, negation).node(), d.prop_type().node())
    assert_equal(_decls(d), declarations, "named constructors create propositions, not declarations or evidence")
    for operation in range(2):
        var old_kind = -1
        try:
            if operation == 0:
                _ = eq(a, p)
            else:
                _ = not_(a)
        except e:
            old_kind = Int(e.kind.code)
        var before = _EliminationState(d)
        var new_kind = -1
        try:
            if operation == 0:
                _ = eq(da, dp)
            else:
                _ = not_(da)
        except e:
            new_kind = Int(e.kind.code)
        assert_true(old_kind >= 0)
        assert_equal(new_kind, old_kind, "ill-typed named constructors preserve the old refusal kind")
        before.unchanged(d)
    var remote = Session._over(bank, view, 0, view.top(), work=10000000)
    var foreign = remote.true_()
    var before = _EliminationState(d)
    var refused = False
    try:
        _ = eq(dp, foreign)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    before.unchanged(d)
    var scope = d.transaction()
    var stale = d.symbol("gone", d.prop_type())
    scope.discard()
    for operation in range(4):
        before = _EliminationState(d)
        if operation >= 2:
            d.spend(d.work_remaining())
        refused = False
        try:
            if operation == 0:
                _ = eq(dp, stale)
            elif operation == 1:
                _ = not_(stale)
            elif operation == 2:
                _ = eq(da, db)
            else:
                _ = not_(dp)
        except e:
            refused = e.kind == (LibErrorKind.KERNEL if operation < 2 else LibErrorKind.LIMIT)
        if operation >= 2:
            d.add_work(10000000)
        assert_true(refused, String("named constructor refusal operation ", operation))
        before.unchanged(d)
        if operation >= 2:
            var saved = s.work_remaining()
            s.spend(saved)
            var old_refused = False
            try:
                if operation == 2:
                    _ = eq(a, b)
                else:
                    _ = not_(p)
            except e:
                old_refused = e.kind == LibErrorKind.LIMIT
            s.add_work(saved)
            assert_true(old_refused, "the old named constructor also refuses a warm zero-budget call")
    assert_equal(eq(da, db).node(), equality.node())
    assert_equal(not_(dp).node(), negation.node())
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
