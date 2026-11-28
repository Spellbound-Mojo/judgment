"""Proof placement at an intermediate signature with two independently rewriting ACU operators (D-3, D-7)."""
from std.testing import assert_equal, assert_true

from judgment_shell import LibErrorKind
from judgment_shell._dag_derived import _frame_of, move_to
from judgment_shell._ws_details import _step_frames
from judgment_shell._ws_handles import dag_arrow, forall
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_literal_fixture import _Int
from library.judgment_shell.ws_session_fixture import _core


def run() raises:
    var z = _Int(Session.open(_core(), work=50000000))
    var predicate = z.d.symbol("P", dag_arrow(z.t, z.d.prop_type()))
    var a = z.acu_laws(z.add, z.zero, "add")
    var m = z.acu_laws(z.mul, z.one, "mul")
    var quantified = z.d.axiom("all", forall(z.x, predicate(z.mul(z.one, z.add(z.zero, z.x)))))
    var base0 = z.d.base()
    var closed0 = z.d.truth(base0)
    var fixed = z.d.fix(base0, "v", z.t)
    var v = fixed[1]
    var formula0 = predicate(z.mul(z.one, z.add(z.zero, v)))
    var first = z.d.assume(fixed[0], formula0, "first")
    var second = z.d.assume(first, formula0, "second")
    var source = z.d.hypothesis(first, at=second)
    _ = z.d.acu_operator(z.add, z.zero, a[0], a[1], a[2])
    var base1 = z.d.base()
    var frame1 = _frame_of(z.d, z.d.lift(source))
    var term1 = z.mul(z.one, v)
    var formula1 = predicate(term1)
    var closed1 = z.d.truth(base1)
    var claim1 = z.d.use(frame1, quantified, [v])
    assert_equal(claim1.statement().node(), formula1.node())
    var h = z.d.assume(frame1, formula1)
    _ = z.d.acu_operator(z.mul, z.one, m[0], m[1], m[2])
    var formula2 = predicate(v)
    assert_true(formula0.node() != formula1.node() and formula1.node() != formula2.node()
                and formula0.node() != formula2.node())
    var ambient = z.d.lift(source)
    assert_equal(ambient.statement().node(), formula2.node())
    var aux = z.d.truth(base1)
    assert_equal(aux.proof(), closed1.proof())
    z.d.require_expression_signature(base1, aux.statement())
    var closed = z.d.lift_to(closed0, base1)
    assert_equal(_frame_of(z.d, closed).context(), base1.context())
    assert_equal(z.d.transport(closed0, base1, [], []).statement().node(), closed1.statement().node())
    var hyp = z.d.hypothesis(first, at=frame1)
    var use = z.d.use(frame1, quantified, [v])
    var transported = z.d.transport(source, frame1, [(fixed[0], v)], [(first, hyp)])
    var eq = z.d.eq_refl(frame1, term1)
    var aligned = z.d.eq_trans(z.d.eq_sym(eq), eq)
    var replacement = z.d.eq_subst(predicate, aligned, hyp)
    var lifted_function = z.d.eq_refl(frame1, predicate)
    var congruence = z.d.congruence(lifted_function, [eq])
    z.d.require_expression_signature(frame1, congruence.statement())
    var converted = z.d.convert(hyp, formula1)
    var projected = z.d.and_left(z.d.and_intro(replacement, aux))
    var moved = z.d.lift_to(source, frame1)
    var weakened = move_to(z.d, source, h)
    for result in [hyp, use, moved, weakened, transported, replacement, converted, projected]:
        z.d.require_expression_signature(frame1, result.statement())
        assert_equal(result.statement().node(), formula1.node())
    assert_equal(_frame_of(z.d, moved).context(), frame1.context())
    assert_equal(_frame_of(z.d, weakened).context(), h.context())
    assert_equal(_step_frames(z.d._state[], weakened.proof()), [first.context()])
    var basis: List[String] = [String("add.assoc"), String("add.comm"), String("add.unit")]
    assert_equal(moved.axioms(), basis)
    assert_equal(source.statement().node(), formula0.node())
    var refused = False
    try:
        _ = z.d.lift_to(ambient, frame1)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a later proof cannot supply an earlier signature")
    var foreign = Session.open(_core())
    refused = False
    try:
        _ = z.d.lift_to(source, foreign.base())
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    var snap = z.d.snapshot()
    var temporary = z.d.assume(z.d.base(), z.d.true_())
    var stale = temporary.context()
    z.d.checkout(snap)
    var reused = z.d.assume(z.d.base(), z.d.true_())
    assert_equal(reused.context(), stale)
    refused = False
    try:
        _ = z.d.lift_to(closed0, temporary)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "a reused row cannot revive its earlier captured frame")
    var before = z.d.work_remaining()
    _ = z.d.lift_to(source, h)
    var cost = before - z.d.work_remaining()
    var top = z.d._state[].ws[][].view().top()
    z.d.spend(z.d.work_remaining() - (cost - 1))
    refused = False
    try:
        _ = z.d.lift_to(source, h)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    assert_equal(z.d._state[].ws[][].view().top(), top)
    z.d.add_work(cost)
    assert_equal(z.d.lift_to(source, h).statement().node(), formula1.node())
    print("test_ws_session_captured_target: ok")


def main() raises:
    run()
