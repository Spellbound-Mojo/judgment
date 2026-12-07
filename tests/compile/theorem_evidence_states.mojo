# output:
"""Both evidence constructors type-check; Library use/apply/rw checks exercise their live handles."""
from judgment_shell import Fact, Session, Step
from judgment_shell._dag_proof_infer import _GivenFact, _GivenStep, _ResolvedEvidence


def from_fact(value: Fact) -> _ResolvedEvidence:
    return _ResolvedEvidence(_GivenFact(value))


def from_step(value: Step) -> _ResolvedEvidence:
    return _ResolvedEvidence(_GivenStep(value))


def main() raises:
    var session = Session()
    var P = session.prop("P")
    var proof = session.theorem("source", P == P)
    var step = proof.refl(P)
    proof.exact(step)
    var fact = proof.finish()
    _ = from_fact(fact)
    _ = from_step(step)
