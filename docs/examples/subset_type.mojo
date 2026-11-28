"""Define a singleton type using a proved nonemptiness witness."""

from std.testing import assert_true
from judgment import Session, exists, lambda_


def main() raises:
    var s = Session()
    var prop = s.prop_type()
    var truth = s.true_()

    var witness = s.theorem("singleton_exists")
    var p = witness.bound_var("p", prop)
    var predicate = lambda_(p, p == truth)
    witness.goal(exists(p, p == truth))
    witness.witness(truth)
    witness.rfl()
    var inhabited = witness.finish()
    assert_true(len(inhabited.axioms()) == 0)

    var singleton = s.subset(
        "Singleton", predicate, inhabited,
        abs_name="abs_singleton", rep_name="rep_singleton",
    )
    var element = singleton.abstract(truth)
    var round_trip = s.forall_elim(s.cite(singleton.abs_rep()), element)
    var expected = singleton.abstract(singleton.represent(element)) == element
    assert_true(round_trip.statement().same_as(expected))
    assert_true(len(round_trip.hypotheses()) == 0)
    print("Proved: there exists p:Prop with p = True")
    print("Defined Singleton from that nonempty subset")
    print("Used generated fact: abs(rep(s)) = s")
