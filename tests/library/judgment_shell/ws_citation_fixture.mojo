"""Independent endpoint and assumption comparisons for generic citation tests."""
from std.testing import assert_equal
from termbank.dag import ProofId
from judgment_shell._dag_equalities import read_equality
from judgment_shell._ws_handles import Step
from judgment_shell.ws_session import Session


def _same_equation(session: Session, actual: Step, expected: Step) raises:
    var got = read_equality(actual)
    var want = read_equality(expected)
    assert_equal(got.left.node(), want.left.node(), "left endpoint")
    assert_equal(got.right.node(), want.right.node(), "right endpoint")
    assert_equal(actual.statement().node(), expected.statement().node())
    var actual_hypotheses = actual.hypotheses()
    var expected_hypotheses = expected.hypotheses()
    assert_equal(len(actual_hypotheses), len(expected_hypotheses))
    for i in range(len(actual_hypotheses)):
        assert_equal(actual_hypotheses[i].node(), expected_hypotheses[i].node())
    var view = session._state[].ws[][].verified_view()
    var got_hyps = view.proof(ProofId(actual.proof())).hyps
    var want_hyps = view.proof(ProofId(expected.proof())).hyps
    assert_equal(view.hset_count(got_hyps), view.hset_count(want_hyps), "checked hypothesis count")
    for i in range(view.hset_count(got_hyps)):
        assert_equal(view.hset_item(got_hyps, i).index, view.hset_item(want_hyps, i).index)
    var actual_axioms = actual.axioms()
    var expected_axioms = expected.axioms()
    assert_equal(len(actual_axioms), len(expected_axioms))
    for i in range(len(actual_axioms)):
        assert_equal(actual_axioms[i], expected_axioms[i])
