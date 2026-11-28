"""Recognition of classical inputs by statement over a session (NR1.2)."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Fact, Session, arrow, exists, forall, implies
from judgment_shell._dag_views import dag_declarations
from judgment_nat import ClassicalInputs, NatErrorKind, recognize
from scalar._dag_classical import _dag_build_classical

from nat.support.dag_profile import dag_session, declare_profile


def _fact_name(s: Session, fact: Fact) raises -> String:
    var budget = Budget(UInt64.MAX)
    for info in dag_declarations(s, budget):
        if info.decl == fact.declaration():
            return info.name
    raise Error("a fact beyond the session's declarations")


def _dag_names(s: Session) raises -> List[String]:
    var budget = Budget(UInt64.MAX)
    var i: ClassicalInputs
    try:
        i = recognize(s, budget)
    except e:
        assert_true(e.kind == NatErrorKind.MISSING_PRINCIPLE, String(e))
        return List[String]()
    return [i.epsilon, _fact_name(s, i.choice), _fact_name(s, i.funext), i.ind, _fact_name(s, i.infinity),
            i.successor.value() if i.successor else String("-")]


def test_profiles() raises:
    var s0 = dag_session()
    declare_profile(s0, True, 0, True, False)
    var ok = _dag_names(s0)
    assert_equal(ok, List[String](["profile.epsilon", "profile.choice", "profile.funext", "profile.ind",
                                   "profile.infinity", "-"]))
    for bad in [(False, 0, True, False), (True, 1, True, False), (True, 2, True, False),
                (True, 3, True, False), (True, 0, False, False), (True, 0, True, True)]:
        var s = dag_session()
        declare_profile(s, bad[0], bad[1], bad[2], bad[3])
        assert_equal(len(_dag_names(s)), 0, String("refused variant ", bad[0], " ", bad[1], " ", bad[2], " ", bad[3]))


def test_named_form_of_scalar() raises:
    var s = dag_session()
    _ = _dag_build_classical(s)
    var found = _dag_names(s)
    assert_equal(len(found), 6, "Scalar's classical profile recognized")
    assert_true(found[5] != "-", "named form has a successor constant")


def test_witness_form_wins() raises:
    var s = dag_session()
    declare_profile(s)
    var dind = s.import_type("profile.ind")
    var dc = s.symbol("profile.successor", arrow(dind, dind))
    var dx = s.bound_var("named.x", dind)
    var dy = s.bound_var("named.y", dind)
    var dz = s.bound_var("named.z", dind)
    var dw = s.bound_var("named.w", dind)
    _ = s.axiom("profile.named", forall(dx, forall(dy, implies(dc(dx) == dc(dy), dx == dy))) & exists(
        dz, forall(dw, ~(dc(dw) == dz))))
    var found = _dag_names(s)
    assert_equal(len(found), 6)
    assert_equal(found[4], "profile.infinity")
    assert_equal(found[5], "-", "no successor: the witness form wins")


def run() raises:
    """Run the test's checks."""
    test_profiles()
    test_named_form_of_scalar()
    test_witness_form_wins()
    print("dag inputs: ok")


def main() raises:
    run()
