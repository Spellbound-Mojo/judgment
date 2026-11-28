"""Factories for captured proof transformations.

Focus, Transformation and BinderFocus return each other, so their handle types live together in proof rules.
Captured-state helpers live below those types to keep imports acyclic.
"""
from std.memory import ArcPointer

from .errors import LibError, LibErrorKind
from ._ws_state import _rollback
from ._ws_handles import Expr
from ._dag_proof_state import _DagProofState
from ._dag_proof_capture import _captured_expression, _captured_proof
from ._dag_proof_rules import Transformation


def _p_transform(proof: ArcPointer[_DagProofState], goal: Int,
                 expression: Expr) raises LibError -> Transformation:
    """Start the private counterpart of `Proof.transform`, retaining this goal's exact context."""
    var d = proof[]._session()
    var marks = d._marks()
    try:
        if goal < 0 or goal >= len(proof[].goals):
            raise LibError(LibErrorKind.SHAPE, "the selected proof goal does not exist")
        proof[]._open(goal)
        _captured_expression(proof, goal, expression)
        var target = expression == expression
        var captured = _captured_proof(proof, goal, target, proof[].name)
        return Transformation(captured^, expression)
    except e:
        _rollback(d._state[], marks)
        raise e^
