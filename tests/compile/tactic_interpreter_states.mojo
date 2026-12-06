# output:
"""Every declared private interpreter state and primitive outcome is constructible."""
from judgment_shell._dag_proof_tactics import (
    _RunStatus, _RunReady, _RunNoMatch,
    _StepOutcome, _StepApplied, _StepNoMatch, _StepSkipped,
)


def main():
    var states = [_RunStatus(_RunReady()), _RunStatus(_RunNoMatch())]
    var outcomes = [_StepOutcome(_StepApplied()), _StepOutcome(_StepNoMatch()), _StepOutcome(_StepSkipped())]
    _ = (states^, outcomes^)
