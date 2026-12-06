# expect: is not a constructor of judgment_shell._dag_proof_tactics._ResolutionPhaseForm
"""The traversal phase requires a named state, not an unrelated Boolean."""
from judgment_shell._dag_proof_tactics import _ResolutionPhase


def main():
    var phase = _ResolutionPhase(False)
    _ = phase
