"""Milestone 2 behavioral tests: checked default-frame selection, Fact shapes, labeled admit,
variadic Expr calls, Arithmetic/ArithmeticLaws, ExprData arithmetic, ClassBuilder/intro-elim,
and the Session/TheorySnapshot/Retained facade.
"""
from std.testing import TestSuite, assert_equal, assert_true

from apn_mojo import Integer, Rational
from termbank import Budget
from judgment_shell import ExprData, LibErrorKind
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_details import _step_frames
from judgment_shell._ws_handles import Expr, Fact, dag_arrow, dag_exists, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_arithmetic import ArithmeticLaws, dag_arithmetic
from judgment_shell._dag_proof import dag_lemma, dag_theorem
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core
from library.judgment_shell.ws_literal_fixture import _Int


def test_default_frame_selection_and_lifecycle() raises:
    var d = Session.open(_core(), work=100000000)
    var T = d.declare_type("T")
    var P = d.prop("P")
    var Q = d.prop("Q")
    # Ordinary session: base() equals empty root().
    assert_equal(d.base().context(), d.root().context())
    # Repeated propositions keep distinct hypothesis frame identities in order.
    var h1 = d.assume(d.root(), P, "h1")
    var h2 = d.assume(h1, Q, "h2")
    var h3 = d.assume(h2, P, "h3")
    d.select_default_frame(h3)
    var b0 = d.base()
    assert_equal(b0.context(), h3.context())
    assert_equal(_step_frames(d._state[], d.hypothesis(h1, b0).proof()), [h1.context()])
    assert_equal(_step_frames(d._state[], d.hypothesis(h3, b0).proof()), [h3.context()])
    # Theory extension rebases the selected default frame, preserving exact hypothesis identities.
    var late = d.symbol("late", T)
    var b1 = d.base()
    assert_true(b1.context() != b0.context(), "rebased onto extended theory")
    var eq_late = d.eq_refl(b1, late)
    assert_equal(eq_late.statement().node(), (late == late).node())
    assert_equal(_step_frames(d._state[], d.hypothesis(h1, b1).proof()), [h1.context()])
    assert_equal(_step_frames(d._state[], d.hypothesis(h2, b1).proof()), [h2.context()])
    assert_equal(_step_frames(d._state[], d.hypothesis(h3, b1).proof()), [h3.context()])
    # Unconditional theorem construction and export remain explicit via root() even after selection.
    var thm = dag_theorem(d, "uncond", late == late)
    thm.rfl()
    var fact = thm.finish()
    assert_equal(len(d.cite(fact).hypotheses()), 0)
    assert_equal(fact.statement_expr().node(), (late == late).node())
    # Snapshot / checkout preserves selection (rebasing onto the snapshot's theory).
    var b_snap = d.base()
    var snap = d.snapshot()
    var h4 = d.assume(d.root(), Q, "h4")
    d.select_default_frame(h4)
    assert_equal(d.base().context(), h4.context())
    d.checkout(snap)
    assert_equal(d.base().context(), b_snap.context())
    # Transaction discard restores selection; retained transaction commit translates it.
    var tx1 = d.transaction()
    var inner_p = d.prop("inner_p")
    var inner_h = d.assume(d.root(), inner_p, "ih")
    d.select_default_frame(inner_h)
    tx1.discard()
    assert_equal(d.base().context(), b_snap.context())
    var tx2 = d.transaction()
    var committed_p = d.prop("committed_p")
    var committed_h = d.assume(d.root(), committed_p, "ch")
    d.select_default_frame(committed_h)
    _ = tx2.commit(exprs=[committed_p])
    var after_commit = d.base()
    assert_true(after_commit.context() != d.root().context())
    # Fork / merge carries the selected default frame.
    var fork = d.fork(work=50000000)
    assert_true(fork.base().context() != fork.root().context())
    var fork_sym = fork.symbol("fork_sym", fork.prop_type())
    var fh = fork.assume(fork.base(), fork_sym, "fh")
    fork.select_default_frame(fh)
    d.merge(fork)
    assert_true(d.base().context() != d.root().context())
    # Foreign and stale frame refusals + budget exhaustion retry.
    var other = Session.open(_core())
    var foreign_f = other.root()
    var got = -1
    try:
        d.select_default_frame(foreign_f)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "foreign frame refuses")
    var tx3 = d.transaction()
    var dead_f = d.assume(d.root(), P, "dead")
    tx3.discard()
    got = -1
    try:
        d.select_default_frame(dead_f)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "stale frame refuses")
    var saved = d.work_remaining()
    d.spend(saved)
    got = -1
    try:
        d.select_default_frame(d.root())
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "exhausted work refuses")
    d.add_work(saved)
    d.select_default_frame(h3)
    # Changed canonical signature refuses base(), while root() still works.
    var z = _Int(Session.open(_core(), work=100000000))
    var zp = z.d.prop("zp")
    var zh = z.d.assume(z.d.root(), zp, "zh")
    z.d.select_default_frame(zh)
    var plus_laws = z.acu_laws(z.add, z.zero, "add")
    _ = z.d.acu_operator(z.add, z.zero, plus_laws[0], plus_laws[1], plus_laws[2])
    got = -1
    try:
        _ = z.d.base()
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "changed canonical signature refuses old default frame")
    _ = z.d.root()


def test_fact_shapes_and_labeled_admit() raises:
    var d = Session.open(_core(), work=100000000)
    var A = d.prop("A")
    var B = d.prop("B")
    var p = dag_lemma(d, "admitted_lemma", implies(A, B))
    _ = p.intro("ha")
    # Invalid empty reason refuses atomically.
    var refused = False
    try:
        p.admit("bad_admit", "")
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    p.admit("hole_ab", "temporary gap for test")
    var fact = p.finish()
    assert_equal(fact.statement_expr().format(), "A → B")
    var step = fact.step()
    assert_equal(step.statement().node(), implies(A, B).node())
    assert_equal(len(step.admissions()), 1)
    assert_true("Admissions (1):" in step.format(details=True))
    assert_true(String(step).byte_length() > 0, "Step Writable formats step")
    assert_equal(len(fact.axioms()), 1, "labeled admission is included in axioms() per spec")
    assert_equal(fact.axioms()[0], "hole_ab")
    var adm = fact.admissions()
    assert_equal(len(adm), 1)
    assert_equal(adm[0], "hole_ab: temporary gap for test")
    var detailed = fact.format(details=True)
    assert_true("Admissions (1):" in detailed, detailed)
    assert_true("reason: temporary gap for test" in detailed, detailed)
    assert_true(String(fact).byte_length() > 0, "Writable formats fact")


def test_variadic_calls_arithmetic_and_expr_data() raises:
    var d = Session.open(_core(), work=100000000)
    var T = d.declare_type("T")
    # 0-arg and 5-arg Expr.__call__.
    var t5 = dag_arrow(T, dag_arrow(T, dag_arrow(T, dag_arrow(T, dag_arrow(T, T)))))
    var f5 = d.symbol("f5", t5)
    var a = d.symbol("a", T)
    assert_equal(a().node(), a.node(), "0-arg call returns self")
    var applied = f5(a, a, a, a, a)
    assert_equal(applied.format(), "f5(a, a, a, a, a)")
    # Symbolic arithmetic binding + Expr operators + ExprData round-trip.
    var zero = d.symbol("zero", T)
    var one = d.symbol("one", T)
    var add = d.symbol("add", dag_arrow(T, dag_arrow(T, T)))
    var mul = d.symbol("mul", dag_arrow(T, dag_arrow(T, T)))
    var neg = d.symbol("neg", dag_arrow(T, T))
    var arith = dag_arithmetic(d, T, zero, one, add, mul, Optional(neg))
    var expr = (a + 2) * (a - 1) + (-a) + (a ** 2)
    assert_equal(expr.format(), "(a + 2) * (a - 1) + -a + a**2")
    var eq0 = a == 0
    assert_equal(eq0.format(), "a = 0")
    assert_equal(arith.number(3).format(), "3")
    # ExprData / Goal.data round-trip with arithmetic and power.
    var pr = dag_theorem(d, "arith_data", (a + 2) == (a ** 2))
    var gdata = pr.current_goal().data()
    var resolved = pr.resolve(gdata.target())
    assert_equal(resolved.node(), ((a + 2) == (a ** 2)).node())
    # Exact integer literal registration through Arithmetic + ArithmeticLaws.
    var z = _Int(Session.open(_core(), work=100000000))
    var za = dag_arithmetic(z.d, z.t, z.zero, z.one, z.add, z.mul, Optional(z.neg))
    var add_laws = z.acu_laws(z.add, z.zero, "add")
    var mul_laws = z.acu_laws(z.mul, z.one, "mul")
    var lit_laws = z.literal_laws()
    var entries: List[Tuple[String, Fact]] = [
        ("add_assoc", add_laws[0]),
        ("add_comm", add_laws[1]),
        ("add_zero", add_laws[2]),
        ("mul_assoc", mul_laws[0]),
        ("mul_comm", mul_laws[1]),
        ("mul_one", mul_laws[2]),
        ("add_inverse", lit_laws[0][1]),
        ("left_distrib", lit_laws[1][1]),
        ("lt_irrefl", lit_laws[2][1]),
        ("lt_trans", lit_laws[3][1]),
        ("lt_total", lit_laws[4][1]),
        ("lt_add", lit_laws[5][1]),
        ("lt_mul", lit_laws[6][1]),
        ("zero_lt_one", lit_laws[7][1]),
        ("le_iff", lit_laws[8][1]),
    ]
    var exact_z = za.integers("int_exact", z.lt, z.le, ArithmeticLaws(entries^))
    var ten = exact_z.number(Integer(10))
    var twenty = exact_z.number("20")
    assert_equal((ten + twenty).node(), exact_z.number(30).node(), "registered exact integer literals fold")


def test_class_builder_and_dag_session_facade() raises:
    var s = Session.open(_core(), work=100000000)
    var T = s.declare_type("T")
    var P = s.prop("P")
    # ClassBuilder parameter -> Constant, bound_var, deduplicated superclasses, Class.intro/elim, of_class.
    var cb1 = s.class_("Base")
    _ = cb1.type_var("a")
    var c1 = cb1.finish(s.true_())
    var cb2 = s.class_("Sub")
    var a2 = cb2.type_var("b")
    cb2.superclass(c1)
    cb2.superclass(c1)
    var param_op = cb2.parameter("sub_op", dag_arrow(a2, a2))
    var x2 = cb2.bound_var("x", a2)
    var c2 = cb2.finish(forall(x2, param_op.symbol([a2])(x2) == param_op.symbol([a2])(x2)))
    assert_equal(len(c2.intro().type_params()), 1)
    assert_equal(len(c2.elim().type_params()), 1)
    assert_equal(len(s.class_parameters(c2)), 1)
    # Prove Base(T) using c1.intro(), register instance, verify of_class prints and works as a witness.
    var p_base = s.theorem("t_is_base", c1.membership(T))
    var gs = p_base.apply(c1.intro())
    gs[0].exact(gs[0].truth())
    s.instance(T, c1, p_base.finish())
    var oc = s.of_class(T, c1)
    assert_true(String(oc).byte_length() > 0, "of_class step is Writable")
    var cb3 = s.class_("BaseAlias")
    _ = cb3.type_var("a")
    var c3 = cb3.finish(s.true_())
    var p_alias = s.theorem("t_is_alias", c3.membership(T))
    var gs3 = p_alias.apply(c3.intro())
    gs3[0].exact(gs3[0].truth())
    s.instance(T, c3, p_alias.finish())
    var raw_cb = s.class_("RawClass")
    _ = raw_cb.type_var("a")
    var raw_c = raw_cb.finish(s.true_())
    var raw_laws = (raw_c.intro(), raw_c.elim())
    assert_equal(len(raw_laws[0].type_params()), 1)
    assert_equal(len(raw_laws[1].type_params()), 1)
    # Subset abstract/represent convenience directly on Subset.
    var t0 = s.symbol("t0", T)
    var sw = s.theorem("t_nonempty")
    var sv = sw.bound_var("sv", T)
    var pred = dag_lambda(sv, sv == t0)
    sw.goal(dag_exists(sv, sv == t0))
    sw.witness(t0)
    sw.rfl()
    var sub = s.subset("SingleT", pred, sw.finish())
    var sp_rt = s.theorem("single_rt")
    var sv0 = sp_rt.var("sv0", sub.kind())
    sp_rt.goal(sub.abstract(sub.represent(sv0)) == sv0)
    _ = sp_rt.apply(sub.abs_rep())
    _ = sp_rt.finish()
    # Session builder entry shapes: symbol(name), overloaded(name), instance_definition(Constant),
    # definition(name), axiom(name), theorem/lemma/proof, transform, find, TheorySnapshot, TransactionHandle.
    var ob = s.overloaded("op")
    var alpha = ob.type_var("alpha")
    var op_const = ob.finish(dag_arrow(alpha, alpha))
    var vx = s.bound_var("vx", T)
    var inst_eq = s.instance_definition(op_const, [T], dag_lambda(vx, vx))
    assert_true(inst_eq.format().byte_length() > 0)
    var ab = s.axiom("ax_p")
    var ax_fact = ab.finish(P == P)
    assert_equal(ax_fact.statement_expr().format(), "P = P")
    var db = s.definition("id_t")
    var id_def = db.finish(dag_lambda(vx, vx))
    var tr = s.transform(id_def.symbol()(t0))
    _ = tr.focus().unfold(id_def)
    assert_equal(tr.evidence().statement().node(), (id_def.symbol()(t0) == t0).node())
    var found = s.find("ax_")
    assert_equal(found, ["ax_p"])
    var snap = s.snapshot()
    assert_equal(snap.fact("ax_p").declaration(), ax_fact.declaration())
    var sp = snap.theorem("from_snap", P == P)
    sp.rfl()
    _ = sp.finish()
    var tx = s.transaction()
    var e_in = s.prop("e_in")
    var kept = tx.commit(expressions=[e_in])
    assert_equal(len(kept.expressions()), 1)
    assert_equal(kept.expressions()[0].format(), "e_in")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
