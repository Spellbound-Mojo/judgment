# output: ⊢ P ∧ Q → Q ∧ P
"""The public entry point reexports the existing authoring types unchanged."""
from judgment import Fact, Session, implies
from judgment_shell import Session as LibrarySession


def swap(mut s: LibrarySession) raises -> Fact:
    var P = s.prop("P")
    var Q = s.prop("Q")
    var proof = s.theorem("swap", implies(P & Q, Q & P))
    var h = proof.intro("h")
    proof.exact(proof.conjoin(proof.right(h), proof.left(h)))
    return proof.finish()


def main() raises:
    var s = Session()
    print(swap(s))
