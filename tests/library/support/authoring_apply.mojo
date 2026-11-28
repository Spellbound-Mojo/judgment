"""Checked theorem fixtures for backward application tests."""

from judgment_shell import Fact, Session


def conjunction(mut s: Session) raises -> Fact:
    var proof = s.theorem("conjunction")
    var Left = proof.prop("Left")
    var Right = proof.prop("Right")
    var left = proof.given("left", Left)
    var right = proof.given("right", Right)
    proof.goal(Left & Right)
    proof.exact(proof.conjoin(left, right))
    return proof.finish()


def interleaved(mut s: Session) raises -> Fact:
    var proof = s.theorem("interleaved")
    var A = proof.type_var("A")
    _ = proof.type_var("Unused")
    var first = proof.var("first", A)
    _ = proof.given("first_identity", first == first)
    var last = proof.var("last", A)
    _ = proof.given("last_identity", last == last)
    proof.goal(last == last)
    proof.rfl()
    return proof.finish()
