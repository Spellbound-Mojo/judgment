# output: 7
"""Application steps require one complete payload and remain copyable for snapshots."""
from fp import `match` as _match
from judgment_shell import Expr, Session, Step
from judgment_shell._dag_proof_state import (
    _ApplyArgument, _ApplyEvidence, _ApplyGoal, _ApplyUnfold, _DagApplyStep,
)


def argument(term: Expr) -> _DagApplyStep:
    return _DagApplyStep(_ApplyArgument(term))


def evidence(step: Step) -> _DagApplyStep:
    return _DagApplyStep(_ApplyEvidence(step))


def unfold(term: Expr, definition: Expr) -> _DagApplyStep:
    return _DagApplyStep(_ApplyUnfold(term, definition))


def snapshot(step: _DagApplyStep) -> _DagApplyStep:
    return step.copy()


def argument_value(step: _ApplyArgument) -> Int:
    return 0


def evidence_value(step: _ApplyEvidence) -> Int:
    return 1


def goal_value(step: _ApplyGoal) -> Int:
    return step.goal


def unfold_value(step: _ApplyUnfold) -> Int:
    return 3


def main() raises:
    var session = Session()
    var P = session.prop("P")
    var proof = session.theorem("source", P == P)
    var checked = proof.refl(P)
    _ = snapshot(argument(P))
    _ = snapshot(evidence(checked))
    _ = snapshot(unfold(P, P))
    var step = snapshot(_DagApplyStep(_ApplyGoal(7)))
    print(_match(step, argument_value, evidence_value, goal_value, unfold_value))
