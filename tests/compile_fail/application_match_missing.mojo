# expect: constructor _ApplyUnfold has no clause that cannot decline
"""Every application consumer must account for unfolding."""
from fp import `match` as _match
from judgment_shell._dag_proof_state import _ApplyArgument, _ApplyEvidence, _ApplyGoal, _DagApplyStep


def argument(step: _ApplyArgument) -> Int:
    return 0


def evidence(step: _ApplyEvidence) -> Int:
    return 1


def goal(step: _ApplyGoal) -> Int:
    return step.goal


def main():
    var step = _DagApplyStep(_ApplyGoal(7))
    _ = _match(step, argument, evidence, goal)
