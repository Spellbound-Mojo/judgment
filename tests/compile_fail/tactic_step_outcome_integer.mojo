# expect: is not a constructor of judgment_shell._dag_proof_tactics._StepOutcomeForm
"""An integer cannot construct a primitive's closed outcome."""
from judgment_shell._dag_proof_tactics import _StepOutcome


def main():
    var outcome = _StepOutcome(Int(0))
    _ = outcome
