"""Generic Proven citation preserves authored types through checked instantiation (I-5, Q-8; LG1, G6, G9).

A proven generic equation cited with its type arguments given explicitly and with them omitted has the original
citation's endpoints, hypotheses and axiom basis.
"""
from std.testing import assert_equal, assert_true
from termbank.dag import ProofId
from judgment_shell._dag_equalities import read_equality
from judgment_shell._ws_handles import Step, dag_lambda
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core
from library.judgment_shell.ws_citation_fixture import _same_equation


def test_identity_equation() raises:
    var session = Session.open(_core(), work=10000000)
    var a = session.type_var("citation.authored.a")
    var x = session.bound_var("x", a)
    var body = dag_lambda(x, x)
    var identity = session.define("identity", body, transparent=False)
    var expected = identity.symbol([a]) == body
    var original = session.cite(identity.equation())
    assert_equal(original.statement().node(), expected.node())
    assert_equal(len(original.axioms()), 0)
    assert_equal(len(original.hypotheses()), 0)
    var fact = session.prove_step("identity_equation", original)
    assert_true(fact.statement_node() != expected.node(), "the declaration key renamed the authored type")
    _same_equation(session, session.cite(fact, [a]), original)
    _same_equation(session, session.cite(fact), original)
    print("PASS explicit and omitted generic Proven citation: both endpoints, hypotheses and axiom basis")


def run() raises:
    test_identity_equation()


def main() raises:
    run()
