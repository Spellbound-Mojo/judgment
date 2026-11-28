"""Captured proof metadata shared by expression transformations and scoped binder bodies."""
from std.memory import ArcPointer

from .errors import LibError, LibErrorKind
from ._ws_handles import Expr, Frame, _own
from ._dag_proof_state import _DagProofState, _in_scope


def _captured_expression(proof: ArcPointer[_DagProofState], goal: Int, expression: Expr) raises LibError:
    # Validate at this frame even when the enclosing proof has subsequently finished. The caller supplies an
    # existing goal, or goal zero of an isolated captured draft; no current parent selection is consulted.
    proof[]._charge()
    if goal < 0 or goal >= len(proof[].goals):
        raise LibError(LibErrorKind.SHAPE, "the captured proof goal does not exist")
    var frame = proof[].goals[goal].frame
    _captured_expression_at(proof, frame, expression)


def _captured_expression_at(proof: ArcPointer[_DagProofState], frame: Frame,
                            expression: Expr) raises LibError:
    # The caller selects a checked captured frame; binder bodies use a fresh fix below the parent goal.
    _own(proof[].session, frame)
    _own(proof[].session, expression)
    proof[]._rigid_scope(proof[].session[].syntax[expression._row].node)
    _in_scope(proof[].session, frame, expression)
    proof[]._visible(frame, expression)


def _captured_proof(source: ArcPointer[_DagProofState], goal: Int, target: Expr,
                    name: String = "", context: Optional[Frame] = None) raises LibError -> ArcPointer[_DagProofState]:
    # An independent active equality draft in a captured context. Entry-point factories first check that the
    # source goal is open; later calculation steps may use the captured draft after its original parent closes.
    # Charge each copied record/string before allocating a fresh identity. All loops are bounded by captured
    # metadata lengths and every iteration consumes work (G2/G3).
    if goal < 0 or goal >= len(source[].goals):
        raise LibError(LibErrorKind.SHAPE, "the captured proof goal does not exist")
    var frame = context.value() if context else source[].goals[goal].frame
    if context:
        _captured_expression_at(source, frame, target)
    else:
        _captured_expression(source, goal, target)
    source[]._proposition(target, frame)
    source[]._charge(UInt64(len(source[].entries)) + UInt64(len(source[].names))
                     + UInt64(len(source[].local_names)) + UInt64(len(source[].params))
                     + UInt64(len(source[].param_sorts)) + UInt64(len(source[].definitions))
                     + UInt64(name.byte_length()) + 2)
    for entry in source[].entries:
        source[]._charge(UInt64(entry.name.byte_length()) + UInt64(entry.text.byte_length()))
    for key in source[].names.keys():
        source[]._charge(UInt64(key.byte_length()))
    for entry in source[].local_names:
        source[]._charge(UInt64(entry[1].byte_length()))
    for sort in source[].param_sorts:
        source[]._charge(UInt64(sort.byte_length()))
    source[]._charge_bound_copy()
    if source[].session[].proofs == Int.MAX:
        raise LibError(LibErrorKind.LIMIT, "proof identity capacity exhausted")
    var entries = source[].entries.copy()
    var names = source[].names.copy()
    var bound_names = source[].bound_names.copy()
    var bound_contexts = source[].bound_contexts.copy()
    var local_names = source[].local_names.copy()
    var params = source[].params.copy()
    var sorts = source[].param_sorts.copy()
    var definitions = source[].definitions.copy()
    var result = ArcPointer(_DagProofState(source[].session, frame, Optional(target), name, False))
    result[].goals[0].entry = source[].goals[goal].entry
    result[].entries = entries^
    result[].names = names^
    result[].bound_names = bound_names^
    result[].bound_contexts = bound_contexts^
    result[].bound_metadata_cost = source[].bound_metadata_cost
    result[].local_names = local_names^
    result[].params = params^
    result[].param_sorts = sorts^
    result[].definitions = definitions^
    result[].scope = source[].scope
    return result^
