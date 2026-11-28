"""Scalar's profile reopened over a sealed snapshot (P5.2, Scalar item 6: `_DagProfile.reopen`; G6).

A session declares the classical foundation, X1 and X2 (with the rational literal kind) and seals them. A session
opened over the snapshot reopens the profile from the sealing one's roles: every role resolves, by its declared name,
to the snapshot's declaration, in the same order; the reopened roles run an X3 recipe and make rational literals (the
kind found by name, once per construction). A role whose name the snapshot lacks is `NO_MATCH`.
"""
from std.testing import assert_equal, assert_true

from apn_mojo import Rational
from termbank import Budget
from judgment_shell import LibErrorKind, Session, TermView, view as dag_view
from scalar._dag_classical import _DagProfile, _dag_build_classical
from scalar._dag_literal_terms import _rational_literal
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3_recipes import _dag_x3_proof


def test_reopen() raises:
    var d = Session(work=1000000000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)))
    var sealed = d.seal()
    var d2 = Session.open(sealed, work=1000000000)
    var reopened = _DagProfile.reopen(d2, profile)
    assert_equal(len(reopened.order), len(profile.order), "as many roles")
    for i in range(len(profile.order)):
        assert_equal(reopened.order[i], profile.order[i], String("role ", i, "'s name, in order"))
    for item in profile.roles.items():
        assert_equal(reopened.roles[item.key], item.value, String(item.key, "'s position"))
        # Each reopened role is live and names its declaration.
        assert_equal(reopened.name(item.key), profile.entries[item.value].name, item.key)
    var p = _DagProofs(d2, reopened, "test.reopen")
    # An X3 recipe over the reopened roles (annihilate_finite: G2's clauses, X2's field lemmas).
    var law = d2.prove_step("test.annihilate_finite", _dag_x3_proof(d2, p, 0))
    assert_true(d2.cite(law).format().byte_length() > 0, "the law is cited")
    var budget = Budget(1000)
    var half = _rational_literal(d2, p, Rational(1, 2))
    assert_true(dag_view(d2, half, budget).kind() == TermView.LITERAL, "1/2 is a literal")
    var kind = p.rationals.value()
    var two = _rational_literal(d2, p, Rational(2))
    assert_true(dag_view(d2, two, budget).kind() == TermView.LITERAL, "2 is a literal")
    assert_true(p.rationals.value().declaration() == kind.declaration(), "the kind is found once per construction")
    # A role the snapshot lacks.
    var template = reopened.copy()
    template.record("missing", "scalar.no_such_role", d2.import_fact("scalar.G1"))
    var refused = -1
    try:
        _ = _DagProfile.reopen(d2, template)
    except e:
        refused = Int(e.kind.code)
    assert_equal(refused, Int(LibErrorKind.NO_MATCH.code), "a missing role is NO_MATCH")


def main() raises:
    test_reopen()
    print("dag reopen: ok")
