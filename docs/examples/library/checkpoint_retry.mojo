"""Restore an exploratory rewrite and retry at a different occurrence."""

from std.testing import assert_true
from judgment import Session, implies


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var R = s.prop("R")
    var start = (P & R) | (P & R)
    var wanted = (P & R) | (Q & R)
    var statement = implies(P == Q, start == wanted)
    var proof = s.theorem("retry_rewrite", statement)
    var equal = proof.intro("equal")
    var saved = proof.checkpoint()
    var t = proof.tactics()

    # This checked rewrite succeeds, but reflexivity cannot finish this route.
    _ = proof.lhs().at(P, occurrence=1).rw(equal)
    var trial = proof.by(t.rfl())
    assert_true(trial.status() == "no_match" and not trial.changed())
    assert_true(proof.target().same_as(((Q & R) | (P & R)) == wanted))
    print("First occurrence:", trial.status())

    # Undo the earlier direct rewrite; by only stages its own tactic program.
    proof.restore(saved)
    assert_true(proof.target().same_as(start == wanted))
    print("Restored original goal:", proof.target().same_as(start == wanted))

    # Restoration invalidates old foci, so select the occurrence afresh.
    _ = proof.lhs().at(P, occurrence=2).rw(equal)
    proof.rfl()
    var theorem = proof.finish()
    assert_true(theorem.statement().same_as(statement))
    assert_true(len(theorem.axioms()) == 0 and len(theorem.admissions()) == 0)
    print(theorem)
    print("Axiom dependencies:", len(theorem.axioms()))
