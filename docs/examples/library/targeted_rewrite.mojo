"""Rewrite one occurrence in a nested expression using explicit evidence."""

from std.testing import assert_true
from judgment import Session, implies


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var R = s.prop("R")
    var before = (~P & R) | (~P & R)
    var after = (~P & R) | (~Q & R)
    var target = implies(P == Q, before == after)
    var proof = s.theorem("rewrite_second", target)
    var h = proof.intro("h")

    _ = proof.lhs().at(P, occurrence=2).to(Q, using=h)
    proof.rfl()
    var theorem = proof.finish()
    assert_true(theorem.statement().same_as(target))
    print(theorem)
