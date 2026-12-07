# expect: is not a constructor of judgment_shell._dag_proof_infer._EvidenceForm
"""A resolved theorem source cannot carry both a fact and a step."""
from judgment_shell import Fact, Session, Step
from judgment_shell._dag_proof_infer import _ResolvedEvidence


def both(fact: Fact, step: Step) -> _ResolvedEvidence:
    return _ResolvedEvidence((fact, step))


def main() raises:
    var session = Session()
    var P = session.prop("P")
    var proof = session.theorem("source", P == P)
    var step = proof.refl(P)
    proof.exact(step)
    var fact = proof.finish()
    _ = both(fact, step)
