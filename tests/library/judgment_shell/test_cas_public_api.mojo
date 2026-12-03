"""Public facade inspection, provenance, and CAS support APIs (`judgment` nightly).

Verifies:
- `inspect_expr` across CONSTANT, APPLY, LAMBDA, and LOCAL, plus `Declaration` accessors.
- `inspect_type` across VARIABLE, ARROW, and CONSTRUCTOR.
- `inspect_dag` postorder deduplication on shared diamonds and binder stopping.
- `expr_type`, `compare`, `acu_operators`, `open_binder`, `open_binder_at`, `Step.context`.
- `ClaimTable`, `assume_claim`, `export_claims`, `discharge`, `label`, `EvidenceLabel`,
  `ClaimAttachment` getters, and `Dependency` getters across `Transaction.commit`.
"""
from std.testing import TestSuite, assert_equal, assert_true

from termbank import Budget
from judgment import (
    ClaimAttachment, ClaimTable, Dependency, DependencyClass, EvidenceLabel, EvidenceLevel, ExprView,
    Session, TypeExprView, acu_operators, arrow, assume_claim, compare, discharge, export_claims,
    expr_type, forall, inspect_dag, inspect_expr, inspect_type, label, lambda_, open_binder,
    open_binder_at,
)


def test_inspect_expr_type_and_dag() raises:
    var s = Session(work=50_000_000)
    var budget = Budget(5_000_000)
    var T = s.declare_type("T")
    var K = s.type_constructor("Box", 1)
    var KT = K.apply([T])
    var alpha = s.type_var("a")
    var fn_ty = arrow(T, arrow(T, T))

    # inspect_type: VARIABLE, ARROW, CONSTRUCTOR
    var tv_var = inspect_type(s, alpha, budget)
    assert_equal(Int(tv_var.kind), Int(TypeExprView.VARIABLE))
    assert_equal(tv_var.name, "a")
    assert_equal(len(tv_var.classes), 0)

    var tv_arr = inspect_type(s, fn_ty, budget)
    assert_equal(Int(tv_arr.kind), Int(TypeExprView.ARROW))
    assert_equal(len(tv_arr.args), 2)
    assert_true(tv_arr.args[0].same_as(T))

    var tv_con = inspect_type(s, KT, budget)
    assert_equal(Int(tv_con.kind), Int(TypeExprView.CONSTRUCTOR))
    assert_equal(tv_con.name, "Box")
    assert_true(Bool(tv_con.declaration))
    assert_equal(tv_con.declaration.value().name(), "Box")
    assert_equal(len(tv_con.args), 1)
    assert_true(tv_con.args[0].same_as(T))

    # inspect_expr: CONSTANT, APPLY, LAMBDA, LOCAL
    var a = s.symbol("a", T)
    var z = s.symbol("z", T)
    var pair = s.symbol("pair", fn_ty)

    var va = inspect_expr(s, a, budget)
    assert_equal(Int(va.kind), Int(ExprView.CONSTANT))
    assert_equal(va.name, "a")
    assert_true(Bool(va.declaration))
    assert_equal(va.declaration.value().name(), "a")
    assert_true(va.declaration.value().same_as(va.declaration.value()))

    var left = pair(a, z)
    var top = pair(left, left)
    var vtop = inspect_expr(s, top, budget)
    assert_equal(Int(vtop.kind), Int(ExprView.APPLY))
    assert_true(Bool(vtop.function))
    assert_true(vtop.function.value().same_as(pair))
    assert_equal(len(vtop.args), 2)
    assert_true(vtop.args[0].same_as(left))
    assert_true(vtop.args[1].same_as(left))

    # inspect_dag: diamond deduplication + postorder child indices
    var dag = inspect_dag(s, top, budget)
    assert_equal(len(dag), 5, "unique nodes: pair, a, z, left, top")
    assert_true(dag[len(dag) - 1].term.same_as(top))
    var top_node = dag[len(dag) - 1].copy()
    assert_equal(len(top_node.children), 3, "[fn, arg0, arg1]")
    assert_equal(top_node.children[1], top_node.children[2], "shared left subexpression")
    assert_true(dag[top_node.children[0]].term.same_as(pair))
    assert_true(dag[top_node.children[1]].term.same_as(left))

    # expr_type & compare
    var ty_top = expr_type(s, top, budget)
    assert_true(ty_top.same_as(T))
    var c_az = compare(s, a, z)
    var c_za = compare(s, z, a)
    assert_equal(compare(s, a, a), 0)
    assert_true(c_az != 0 and c_az == -c_za)

    # LAMBDA + open_binder + open_binder_at + LOCAL
    var bv = s.bound_var("x", T)
    var lam = lambda_(bv, pair(bv, a))
    var vlam = inspect_expr(s, lam, budget)
    assert_equal(Int(vlam.kind), Int(ExprView.LAMBDA))
    assert_true(Bool(vlam.type_))
    assert_true(vlam.type_.value().same_as(T))
    # inspect_dag treats lambda as a leaf without crossing binding edge
    var lam_dag = inspect_dag(s, lam, budget)
    assert_equal(len(lam_dag), 1)
    assert_equal(Int(lam_dag[0].view.kind), Int(ExprView.LAMBDA))

    var opened = open_binder(s, s.base(), lam, "x_open", budget)
    var vloc = inspect_expr(s, opened[1], budget)
    assert_equal(Int(vloc.kind), Int(ExprView.LOCAL))
    assert_true(vloc.name.byte_length() > 0)
    var opened_at = open_binder_at(s, s.base(), lam, "x_open_at", budget, internal=True)
    var vloc_at = inspect_expr(s, opened_at[1], budget)
    assert_equal(Int(vloc_at.kind), Int(ExprView.LOCAL))


def test_acu_operators_and_step_context() raises:
    var s = Session(work=50_000_000)
    var budget = Budget(5_000_000)
    assert_equal(len(acu_operators(s, budget)), 0)

    var T = s.declare_type("M")
    var e = s.symbol("e", T)
    var op = s.symbol("op", arrow(T, arrow(T, T)))
    var x = s.bound_var("x", T)
    var y = s.bound_var("y", T)
    var z = s.bound_var("z", T)
    var assoc = s.axiom("assoc", forall(x, forall(y, forall(z, op(op(x, y), z) == op(x, op(y, z))))))
    var comm = s.axiom("comm", forall(x, forall(y, op(x, y) == op(y, x))))
    var unit = s.axiom("unit", forall(x, op(e, x) == x))
    var acu_decl = s.acu_operator(op, e, assoc, comm, unit)
    assert_true(acu_decl.declaration() > 0)

    var ops = acu_operators(s, budget)
    assert_equal(len(ops), 1)
    var op_view = inspect_expr(s, op, budget)
    assert_true(Bool(op_view.declaration))
    assert_equal(ops[0], op_view.declaration.value().declaration())

    # Step.context matches Frame.context
    var P = s.prop("P")
    var f = s.assume(s.base(), P, "hP")
    var st = s.hypothesis(f)
    assert_equal(st.context(), f.context())
    var imp_st = s.imp_intro(f, st)
    assert_equal(imp_st.context(), s.base().context())


def test_claims_provenance_and_transaction_commit() raises:
    var s = Session(work=50_000_000)
    var budget = Budget(5_000_000)
    var P = s.prop("P")
    var Q = s.prop("Q")
    var ax = s.profile_axiom("prof_ax", P)
    var table = ClaimTable(s)

    # Transaction commit preserves open claims; post-commit export_claims preserves guarded provenance
    var tx = s.transaction()
    var hc = assume_claim(s, table, s.base(), Q, "(assert (not Q))", "cvc5", "1.4.1.1", budget)
    var open_step = s.and_intro(s.cite(ax), s.hypothesis(hc))
    var kept = tx.commit(steps=[open_step])
    var committed = kept.steps()[0]
    var open_claims = committed.claims()
    assert_equal(len(open_claims), 1)
    assert_equal(open_claims[0].decider_name(), "cvc5")
    assert_equal(open_claims[0].decider_version(), "1.4.1.1")
    assert_equal(open_claims[0].query_text(), "(assert (not Q))")
    assert_true(open_claims[0].claimed_proposition().same_as(Q))

    var deps = committed.dependencies()
    assert_true(len(deps) >= 1)
    var found_profile_ax = False
    for dep in deps:
        if dep.dependency_class() == DependencyClass.PROFILE_AXIOM:
            found_profile_ax = True
            assert_true(dep.declaration_id() > 0)
    assert_true(found_profile_ax)

    # Export outside transaction so ClaimTable tracks exported guard
    var hc2 = assume_claim(s, table, s.base(), Q, "(assert (not Q))", "cvc5", "1.4.1.1", budget)
    var exported = export_claims(s, table, s.and_intro(s.cite(ax), s.hypothesis(hc2)), [hc2], budget)
    var ev = label(s, table, exported, budget)
    assert_true(ev.level == EvidenceLevel.CHECKED)
    assert_equal(len(ev.claims), 1)
    assert_equal(ev.claims[0].decider_name(), "cvc5")
    var has_external = False
    for cls in ev.classes:
        if cls == DependencyClass.EXTERNAL:
            has_external = True
    assert_true(has_external)

    # Discharging the claimed guard with a checked proof removes the EXTERNAL claim
    var ax_q = s.axiom("ax_q", Q)
    var discharged = discharge(s, table, exported, s.cite(ax_q), budget)
    var ev_dis = label(s, table, discharged, budget)
    assert_equal(len(ev_dis.claims), 0)

    var unchk = EvidenceLabel(EvidenceLevel.UNCHECKED, List[DependencyClass](), List[Dependency](), List[ClaimAttachment]())
    assert_true(unchk.level == EvidenceLevel.UNCHECKED)
    assert_equal(len(unchk.claims), 0)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
