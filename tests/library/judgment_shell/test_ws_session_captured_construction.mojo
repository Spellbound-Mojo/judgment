"""Author at a captured frame after another registration and place a later theorem by its checked evidence."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind
from judgment_shell._dag_derived import _frame_of
from judgment_shell._dag_equalities import dag_equality
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_literal_fixture import _Int
from library.judgment_shell.ws_session_fixture import _core


def run() raises:
    var z = _Int(Session.open(_core(), work=50000000))
    var laws = z.acu_laws(z.mul, z.one, "mul")
    var frame = z.d.base()
    var held = z.d.fix(frame, "held", z.t)
    var premise = z.d.assume(frame, z.d.false_())
    var term = z.mul(z.one, z.zero)
    var expected = term == term
    var later = z.d.prove_step("derived", z.d.truth(frame))
    var citation = z.d.cite(later)
    var placed = z.d.lift_to(citation, held[0])
    assert_equal(_frame_of(z.d, placed).context(), held[0].context())
    assert_equal(placed.statement().node(), z.d.truth(frame).statement().node())
    assert_equal(len(placed.axioms()), 0)
    var late_frame = _frame_of(z.d, z.d.lift(z.d.hypothesis(premise)))
    var returned = z.d.lift_to(z.d.hypothesis(premise, at=late_frame), premise)
    assert_equal(_frame_of(z.d, returned).context(), premise.context())

    _ = z.d.acu_operator(z.mul, z.one, laws[0], laws[1], laws[2])
    assert_true(z.mul(z.one, z.zero).node() != term.node())
    var equality = dag_equality(z.d, term, term, z.d.eq_refl(frame, term))
    assert_equal(equality.proof.statement().node(), expected.node())
    assert_equal(z.d.apply_at(frame, z.mul, [z.one, z.zero]).node(), term.node())
    var opened = z.d.fix(frame, "opened", z.t)
    z.d.require_expression_signature(opened[0], opened[1])
    var lambda_ = z.d.lambda_at(opened[0], opened[1], opened[1])
    z.d.require_expression_signature(frame, lambda_)
    var generalized = z.d.forall_intro(opened[0], z.d.eq_refl(opened[0], opened[1]))
    z.d.require_expression_signature(frame, generalized.statement())
    var absurd = z.d.hypothesis(premise)
    var closed = z.d.imp_intro(premise, z.d.false_elim(absurd, expected))
    z.d.require_expression_signature(frame, closed.statement())
    var refused = False
    try:
        _ = z.d.equal_at(frame, term, z.mul(z.one, z.zero))
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a newly constructed endpoint cannot be backdated")
    print("test_ws_session_captured_construction: ok")


def main() raises:
    run()
