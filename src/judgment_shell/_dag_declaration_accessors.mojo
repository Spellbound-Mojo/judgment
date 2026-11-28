"""Read a specification's checked constants as `Constant` handles.

Specification symbols preserve the witness's filtered header order; class parameter adaptation lives in
_dag_class_accessors.
"""
from .errors import LibError
from ._ws_state import _rollback
from ._ws_rows import _same
from ._ws_handles import Specification
from .ws_session import Session
from ._dag_constants import Constant, dag_constant_from_formal


def dag_specification_symbols(d: Session, specification: Specification) raises LibError -> List[Constant]:
    """Read the specified constants at their checked per-symbol ordered headers.

    Args:
        d: The owning session.
        specification: A live specification, including its original declaration generation.

    Returns:
        Independent Constant handles in specification order; unused witness parameters are filtered by the
        producer's part metadata. No equation or declaration is added.

    Raises:
        LibError: For a foreign/stale specification or exhaustion. Refusal rolls back authored work; spent
            allowance remains spent. Retaining the formal expressions and law does not retain this specification.
    """
    _same(d._state, specification._state)
    _ = specification.law().declaration()
    var marks = d._marks()
    try:
        var formals = specification.constants()
        d._state[].fmt_charge(UInt64(len(formals)) + 1)
        var result = List[Constant](capacity=len(formals))
        for i in range(len(formals)):
            var parameters = specification.symbol_type_params(i)
            result.append(dag_constant_from_formal(d, formals[i], parameters))
        return result^
    except e:
        _rollback(d._state[], marks)
        raise e^
