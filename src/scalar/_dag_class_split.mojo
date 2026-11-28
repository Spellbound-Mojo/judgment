"""Carrier case frames over a proof-DAG session: the split of an operand over G1's classes.

Each case is G1's class code (`ClassCase.code`: 0 finite, 1 Indeterminate, 2 ComplexInfinity, 3 directed), the
case's assumption frame (which is also its hypothesis) and, for the directed case, the fixed direction.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Session as _DagSession
from ._primitive_tags import _FINITE, _ZERO, _INDET, _CINF, _DINF
from ._dag_proofs import _DagProofs


@fieldwise_init
struct ClassCase(Copyable):
    """One of the four G1 carrier classification cases (finite, Indeterminate, ComplexInfinity, or directed)."""

    var code: UInt8
    """0 finite, 1 Indeterminate, 2 ComplexInfinity, 3 directed."""
    var frame: DagFrame
    """The case's assumption frame; its hypothesis is the case."""
    var witness: Optional[DagExpr]
    """The fixed finite nonzero direction, for the directed case only."""


def _dag_class_split(d: _DagSession, mut p: _DagProofs, context: DagFrame, x: DagExpr) raises LibError -> List[
    ClassCase
]:
    """G1's four case frames for `x` under `context`; the directed one fixes `z` and assumes
    `(finite z ∧ z ≠ 0) ∧ x = ∞·z`."""
    var s = p.s.copy()
    # Validates x as G1's argument.
    _ = p.clause(d, context, "G1", 0, 5, [x])
    var propositions: List[DagExpr] = [s.op(_FINITE, [x]), s.eq(x, s.op(_INDET, [])), s.eq(x, s.op(_CINF, []))]
    var result = List[ClassCase]()
    for i in range(3):
        result.append(ClassCase(UInt8(i), p.assume(d, context, propositions[i]), None))
    var z = p.fix(d, context, s.scalar, "direction")
    var value = z[1]
    var valid = s.conj([s.op(_FINITE, [value]), s.not_(s.eq(value, s.op(_ZERO, [])))])
    var h = p.assume(d, z[0], s.conj([valid, s.eq(x, s.op(_DINF, [value]))]))
    result.append(ClassCase(UInt8(3), h, Optional(value)))
    return result^
