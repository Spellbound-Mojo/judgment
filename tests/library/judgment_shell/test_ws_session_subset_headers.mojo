"""Declared subset law headers survive retention and drive checked citations (Y-1, Q-8; G6, G9)."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind
from termbank.dag import NodeId
from judgment_shell._ws_rows import _atom_row, _settle, TypeExpr
from judgment_shell._ws_handles import Expr, dag_exists, dag_lambda, forall, implies
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core, _type_names


def _specified_at(session: Session, symbol: Expr, kind: TypeExpr) raises -> Expr:
    # Independent construction at a complete type through the checked kernel constructor.
    var node = symbol.node()
    ref st = session._state[]
    var head = st.ws[][].verified_view().node(NodeId(node)).head.index
    var at = UInt32(st.engine.constant_term(UInt64(head), UInt64(kind.node()), st.work))
    _settle(st)
    return Expr(session._state, st.epoch, _atom_row(st, at, String("expected")))


def test_retained_law_headers() raises:
    var session = Session.open(_core(), work=50000000)
    var n = session.declare_type("N")
    var m = session.declare_type("M")
    var pair = session.type_constructor("Pair", 2)
    var w_a = session.type_var("WitnessA")
    var w_b = session.type_var("WitnessB")
    var witness_var = session.bound_var("w", pair(w_a, w_b))
    var witness = session.axiom("inhabited", dag_exists(witness_var, witness_var == witness_var))
    var outer = session.transaction()
    var inner = session.transaction()
    var builder = session.subset("Swapped")
    var a = builder.type_var("A")
    var b = builder.type_var("B")
    var x = builder.bound_var("x", pair(b, a))
    var subset = builder.finish(dag_lambda(x, x == x), witness)
    assert_true(subset.has_symbol_adapters())
    assert_equal(_type_names(subset.abs_rep().type_params()), "A;B;")
    assert_equal(_type_names(subset.rep_abs().type_params()), "A;B;")
    var inside = inner.commit(subsets=[subset])
    assert_true(not inside.subsets()[0].has_symbol_adapters())
    var kept = outer.commit(subsets=inside.subsets()).subsets()[0]
    assert_true(not kept.has_symbol_adapters())
    assert_equal(_type_names(kept.abs_rep().type_params()), "A;B;")
    assert_equal(_type_names(kept.rep_abs().type_params()), "A;B;")
    var ar = session.cite(kept.abs_rep(), [n, m]).format()
    var ra = session.cite(kept.rep_abs(), [n, m]).format()
    assert_true("∀value:Swapped(N, M)." in ar, ar)
    assert_true("∀value:Pair(M, N)." in ra, ra)
    var code = -1
    try:
        _ = session.cite(kept.rep_abs(), [n])
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code))
    _ = session.cite(kept.rep_abs(), [n, m])
    code = -1
    try:
        _ = subset.has_symbol_adapters()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code))
    code = -1
    try:
        _ = subset.abs_rep().type_params()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code))


def test_specification_erasure_citation() raises:
    var session = Session.open(_core(), work=50000000)
    var pair = session.type_constructor("Pair", 2)
    var a = session.type_var("A")
    var b = session.type_var("B")
    var unused = session.type_var("Unused")
    var z = session.symbol("z", pair(a, b))
    var o = session.symbol("o", a)
    var x = session.bound_var("x", pair(a, b))
    var y = session.bound_var("y", a)
    var header: List[TypeExpr] = [b, a, unused]
    var body = forall(x, forall(y, implies(x == z, implies(y == o, y == o))))
    var witness = session.axiom("partial_witness", body, header_params=header.copy())
    var spec = session.specification(["first", "second"], witness)
    var ta = session.declare_type("TA")
    var tb = session.declare_type("TB")
    var tu = session.declare_type("TU")
    var cited = session.cite(spec.law(), [tb, ta, tu])
    var expected = _specified_at(session, spec.constants()[1], ta) == session.import_symbol("o", [ta])
    assert_equal(cited.statement().node(), expected.node(), "retained A uses the second header argument")
    # A proved witness is stored under renamed key variables, while authoring retains A/B.
    var fx = session.fix(session.base(), "px", pair(a, b))
    var fy = session.fix(fx[0], "py", a)
    var hx = session.assume(fy[0], fx[1] == z, "hx")
    var hy = session.assume(hx, fy[1] == o, "hy")
    var step = session.imp_intro(hx, session.imp_intro(hy, session.hypothesis(hy)))
    var proved = session.prove_step("proved_witness", session.forall_intro(fx[0], session.forall_intro(fy[0], step)))
    var proved_spec = session.specification(["proved_first", "proved_second"], proved)
    var proved_at = session.cite(proved_spec.law(), [ta, tb])
    var proved_expected = _specified_at(session, proved_spec.constants()[1], ta) == session.import_symbol("o", [ta])
    assert_equal(proved_at.statement().node(), proved_expected.node(), "keyed witness uses corresponding A instance")
    # Real session ?0/?1 collide with canonical key names. Opposite source orders share one key.
    var zero = session.type_var("?0")
    var one = session.type_var("?1")
    var expected_var = session.bound_var("expected", pair(ta, tb))
    var collision_expected = forall(expected_var, expected_var == expected_var)
    for i in range(2):
        var source_type = pair(zero, one) if i == 0 else pair(one, zero)
        var fixed = session.fix(session.base(), String("fixed", i), source_type)
        var refl = session.forall_intro(fixed[0], session.eq_refl(fixed[0], fixed[1]))
        var collision_fact = session.prove_step(String("key_name_collision", i), refl)
        var collision_at = session.cite(collision_fact, [ta, tb])
        assert_equal(collision_at.statement().node(), collision_expected.node(), "key spelling is not identity correspondence")
    var trivial = forall(x, forall(y, implies(x == z, implies(y == o, session.true_()))))
    var true_witness = session.axiom("true_witness", trivial, header_params=header.copy())
    var truth = session.specification(["first_true", "second_true"], true_witness)
    var true_step = session.cite(truth.law(), [tb, ta, tu])
    assert_equal(true_step.statement().node(), session.true_().node(), "zero checked pairs for True law")


def run() raises:
    test_retained_law_headers()
    test_specification_erasure_citation()
    print("PASS declared law headers, nested retention, checked citations and erased specification arguments")


def main() raises:
    run()
