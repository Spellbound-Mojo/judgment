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
from judgment_shell import LibErrorKind
from judgment import (
    ClaimAttachment, ClaimSnapshot, ClaimTable, Dependency, DependencyClass, EvidenceLabel, EvidenceLevel, ExprView,
    Session, TypeExprView, acu_operators, arrow, assume_claim, compare, discharge,
    export_claims, expr_type, forall, inspect_dag, inspect_expr, inspect_type, label, lambda_, open_binder,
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


def test_adversarial_claim_attachment_stale_after_discard() raises:
    var s = Session(work=50_000_000)
    var budget = Budget(5_000_000)
    var Q = s.prop("Q")
    var table = ClaimTable(s)
    var tx = s.transaction()
    var hc = assume_claim(s, table, s.base(), Q, "(assert (not Q))", "cvc5", "1.4.1.1", budget)
    var step = s.hypothesis(hc)
    var claims = step.claims()
    assert_equal(len(claims), 1)
    var att = claims[0].copy()
    tx.discard()

    # After transaction discard, every ClaimAttachment accessor must fail with KERNEL (stale frame/proposition).
    for which in range(6):
        var got_kernel = False
        try:
            if which == 0:
                _ = att.frame_context()
            elif which == 1:
                _ = att.hypothesis_position()
            elif which == 2:
                _ = att.claimed_proposition()
            elif which == 3:
                _ = att.query_text()
            elif which == 4:
                _ = att.decider_name()
            else:
                _ = att.decider_version()
        except e:
            got_kernel = e.kind == LibErrorKind.KERNEL
        assert_true(got_kernel, String("stale ClaimAttachment accessor ", which, " must raise KERNEL"))


def test_adversarial_inspect_atomicity_and_errors() raises:
    var s = Session(work=50_000_000)
    var budget = Budget(5_000_000)
    var T = s.declare_type("T")
    var K = s.type_constructor("LongConstructorName", 1)
    var KT = K.apply([T])
    var a = s.symbol("long_constant_name_alpha", T)
    var z = s.symbol("z", T)
    var pair = s.symbol("pair", arrow(T, arrow(T, T)))
    var left = pair(a, z)
    var top = pair(left, left)

    # 1. Stale Expr with Budget(0) must raise KERNEL, NOT LIMIT.
    var snap = s.snapshot()
    var ephemeral = s.symbol("ephemeral", T)
    s.rollback(snap)
    var zero_budget = Budget(0)
    var stale_kind = LibErrorKind.SHAPE
    try:
        _ = inspect_dag(s, ephemeral, zero_budget)
    except e:
        stale_kind = e.kind
    assert_true(stale_kind == LibErrorKind.KERNEL, "stale Expr with Budget(0) must raise KERNEL")

    # 2. Negative max_nodes raises SHAPE; tight max_nodes raises LIMIT.
    var neg_kind = LibErrorKind.KERNEL
    try:
        _ = inspect_dag(s, top, budget, max_nodes=-1)
    except e:
        neg_kind = e.kind
    assert_true(neg_kind == LibErrorKind.SHAPE)

    var cap_kind = LibErrorKind.KERNEL
    try:
        _ = inspect_dag(s, top, budget, max_nodes=2)
    except e:
        cap_kind = e.kind
    assert_true(cap_kind == LibErrorKind.LIMIT)

    # 3. Tight budget sweep on inspect_dag, inspect_expr, and inspect_type:
    #    every exhaustion must raise LIMIT (never KERNEL) and leave the session usable (G9).
    var dag_ok = False
    for b_amt in range(0, 120):
        var tb = Budget(UInt64(b_amt))
        var got_len = -1
        var failed_non_limit = False
        try:
            var dag = inspect_dag(s, top, tb)
            got_len = len(dag)
        except e:
            if e.kind != LibErrorKind.LIMIT:
                failed_non_limit = True
        assert_true(not failed_non_limit, String("inspect_dag budget=", b_amt, " raised non-LIMIT"))
        if got_len >= 0:
            assert_equal(got_len, 5)
            dag_ok = True
            break
    assert_true(dag_ok, "inspect_dag should succeed within budget sweep")

    var expr_ok = False
    for b_amt in range(0, 60):
        var tb = Budget(UInt64(b_amt))
        var got_name = String()
        var succeeded = False
        var failed_non_limit = False
        try:
            var v = inspect_expr(s, a, tb)
            got_name = v.name.copy()
            succeeded = True
        except e:
            if e.kind != LibErrorKind.LIMIT:
                failed_non_limit = True
        assert_true(not failed_non_limit, String("inspect_expr budget=", b_amt, " raised non-LIMIT"))
        if succeeded:
            assert_equal(got_name, "long_constant_name_alpha")
            expr_ok = True
            break
    assert_true(expr_ok, "inspect_expr should succeed within budget sweep")

    var type_ok = False
    for b_amt in range(0, 60):
        var tb = Budget(UInt64(b_amt))
        var got_name = String()
        var succeeded = False
        var failed_non_limit = False
        try:
            var tv = inspect_type(s, KT, tb)
            got_name = tv.name.copy()
            succeeded = True
        except e:
            if e.kind != LibErrorKind.LIMIT:
                failed_non_limit = True
        assert_true(not failed_non_limit, String("inspect_type budget=", b_amt, " raised non-LIMIT"))
        if succeeded:
            assert_equal(got_name, "LongConstructorName")
            type_ok = True
            break
    assert_true(type_ok, "inspect_type should succeed within budget sweep")

    # Session remains completely intact after all failed inspections.
    var final_dag = inspect_dag(s, top, budget)
    assert_equal(len(final_dag), 5)


def test_adversarial_acu_operators_multi_and_budget() raises:
    var s = Session(work=50_000_000)
    var budget = Budget(5_000_000)
    var T = s.declare_type("M")
    var x = s.bound_var("x", T)
    var y = s.bound_var("y", T)
    var z = s.bound_var("z", T)
    var expected = List[UInt32]()
    for i in range(3):
        var e = s.symbol(String("e", i), T)
        var op = s.symbol(String("op", i), arrow(T, arrow(T, T)))
        var assoc = s.axiom(String("assoc", i), forall(x, forall(y, forall(z, op(op(x, y), z) == op(x, op(y, z))))))
        var comm = s.axiom(String("comm", i), forall(x, forall(y, op(x, y) == op(y, x))))
        var unit = s.axiom(String("unit", i), forall(x, op(e, x) == x))
        _ = s.acu_operator(op, e, assoc, comm, unit)
        expected.append(inspect_expr(s, op, budget).declaration.value().declaration())

    var zero = Budget(0)
    var got_limit = False
    try:
        _ = acu_operators(s, zero)
    except e:
        got_limit = e.kind == LibErrorKind.LIMIT
    assert_true(got_limit, "acu_operators with Budget(0) must raise LIMIT")

    var ops = acu_operators(s, budget)
    assert_equal(len(ops), 3)
    for i in range(3):
        assert_equal(ops[i], expected[i])
        if i > 0:
            assert_true(ops[i - 1] < ops[i])


def test_adversarial_restore_stale_reused_frame_and_closed_acu() raises:
    # 1. ClaimTable.restore must raise KERNEL (not FORMAT) when a stale guard's frame id
    #    has been reused by a new unclaimed assumption after rollback.
    var s = Session(work=50_000_000)
    var budget = Budget(5_000_000)
    var Q = s.prop("Q")
    var table = ClaimTable(s)
    var mark = s.snapshot()
    var hc = assume_claim(s, table, s.base(), Q, "(assert (not Q))", "cvc5", "1.4.1.1", budget)
    var exp = export_claims(s, table, s.hypothesis(hc), [hc], budget)
    var snap = table.inspect(s, exp, budget)
    s.rollback(mark)
    var reused = s.assume(s.base(), Q)
    var step_reused = s.imp_intro(reused, s.hypothesis(reused))
    var restore_kind = LibErrorKind.FORMAT
    try:
        table.restore(s, step_reused, ClaimSnapshot(step_reused.statement(), List[ClaimAttachment](), snap.guards.copy()), budget)
    except e:
        restore_kind = e.kind
    assert_true(restore_kind == LibErrorKind.KERNEL, "stale guard over reused unclaimed frame must raise KERNEL")

    # 2. acu_operators on a closed (merged fork) session raises SHAPE.
    var fork = s.fork(work=5_000_000)
    s.merge(fork)
    var closed_kind = LibErrorKind.KERNEL
    try:
        _ = acu_operators(fork, budget)
    except e:
        closed_kind = e.kind
    assert_true(closed_kind == LibErrorKind.SHAPE, "acu_operators on a closed session must raise SHAPE")


def test_adversarial_round3_export_claims_label_expr_type_and_compare() raises:
    var s = Session(work=50_000_000)
    var s2 = Session(work=50_000_000)
    var budget = Budget(5_000_000)
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var P = s.prop("P")
    var Q = s.prop("Q")
    var table = ClaimTable(s)
    var table2 = ClaimTable(s2)

    # 1. expr_type formats non-empty and rejects foreign/stale handle even with Budget(0).
    var ty_a = expr_type(s, a, budget)
    assert_equal(ty_a.format(), "T")
    var T2 = s2.declare_type("T")
    var a2 = s2.symbol("a", T2)
    var zero = Budget(0)
    var et_kind = LibErrorKind.LIMIT
    try:
        _ = expr_type(s, a2, zero)
    except e:
        et_kind = e.kind
    assert_true(et_kind == LibErrorKind.WRONG_KERNEL, "foreign expr_type with Budget(0) must raise WRONG_KERNEL")

    # 2. export_claims with stale rolled-back fix frame must raise KERNEL (never OOB on st.syntax).
    var hc = assume_claim(s, table, s.base(), Q, "(assert (not Q))", "cvc5", "1.4.1.1", budget)
    var st_q = s.hypothesis(hc)
    var tx = s.transaction()
    var fx = s.fix(s.base(), "v", T)
    tx.discard()
    var stale_fix_kind = LibErrorKind.SHAPE
    try:
        _ = export_claims(s, table, st_q, [fx[0], hc], budget)
    except e:
        stale_fix_kind = e.kind
    assert_true(stale_fix_kind == LibErrorKind.KERNEL, "stale fix frame in export_claims must raise KERNEL")

    # 3. export_claims with foreign fix frame must raise WRONG_KERNEL (never OOB on st.syntax).
    var fx2 = s2.fix(s2.base(), "v2", T2)
    var foreign_fix_kind = LibErrorKind.SHAPE
    try:
        _ = export_claims(s, table, st_q, [fx2[0], hc], budget)
    except e:
        foreign_fix_kind = e.kind
    assert_true(foreign_fix_kind == LibErrorKind.WRONG_KERNEL, "foreign fix frame in export_claims must raise WRONG_KERNEL")

    # 4. export_claims tight budget sweep raises LIMIT cleanly and stays G9-atomic.
    for b_amt in range(0, 12):
        var tb = Budget(UInt64(b_amt))
        var non_limit = False
        var ok = False
        try:
            _ = export_claims(s, table, st_q, [hc], tb)
            ok = True
        except e:
            if e.kind != LibErrorKind.LIMIT:
                non_limit = True
        assert_true(not non_limit, "export_claims budget sweep must only raise LIMIT")
        if ok:
            break

    # 5. label with foreign step raises WRONG_KERNEL even with Budget(0), without spending s2's budget.
    var Q2 = s2.prop("Q")
    var hc2 = assume_claim(s2, table2, s2.base(), Q2, "(assert (not Q))", "cvc5", "1.4.1.1", budget)
    var st2 = s2.hypothesis(hc2)
    var s2_work_before = s2.work_remaining()
    var lbl_kind = LibErrorKind.LIMIT
    var zero2 = Budget(0)
    try:
        _ = label(s, table, st2, zero2)
    except e:
        lbl_kind = e.kind
    assert_true(lbl_kind == LibErrorKind.WRONG_KERNEL, "label with foreign step must raise WRONG_KERNEL")
    assert_equal(s2.work_remaining(), s2_work_before, "label with foreign step must not spend foreign session work")

    # 6. ClaimTable.restore rejects foreign ClaimAttachment with WRONG_KERNEL even when open length differs.
    var snap2 = table2.inspect(s2, st2, budget)
    var st_p = s.imp_intro(s.assume(s.base(), P), s.hypothesis(s.assume(s.base(), P)))
    var rst_kind = LibErrorKind.SHAPE
    try:
        table.restore(s, st_p, ClaimSnapshot(st_p.statement(), snap2.context.copy(), List[ClaimAttachment]()), budget)
    except e:
        rst_kind = e.kind
    assert_true(rst_kind == LibErrorKind.WRONG_KERNEL, "restore with foreign context attachment must raise WRONG_KERNEL")

    # 7. compare bounds Scratch.steps by st.budget.remaining and maps exhaustion to LIMIT.
    var tiny = Session(work=100_000)
    var TT = tiny.declare_type("TT")
    var ta = tiny.symbol("a", TT)
    var tb = tiny.symbol("b", TT)
    var tf = tiny.symbol("f", arrow(TT, arrow(TT, TT)))
    var lhs = tf(tf(ta, tb), tf(ta, tb))
    var rhs = tf(tf(ta, tb), tf(tb, ta))
    var rem = tiny.work_remaining()
    if rem > 0:
        tiny.spend(rem)
    var cmp_kind = LibErrorKind.KERNEL
    try:
        _ = compare(tiny, lhs, rhs)
    except e:
        cmp_kind = e.kind
    assert_true(cmp_kind == LibErrorKind.LIMIT, "compare with tiny session work must raise LIMIT")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
