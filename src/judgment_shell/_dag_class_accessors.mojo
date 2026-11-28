"""Read back the checked parameters declared by a class.

The declaration list supplies order and ownership; parameter_formal supplies each exact head and original scheme.
No inherited parameter, catalog scan, name lookup or replacement declaration is introduced.
"""
from .errors import LibError
from ._ws_state import _rollback
from ._ws_handles import Class, _own
from .ws_session import Session
from ._dag_constants import Constant, dag_constant_from_formal
from ._dag_views import dag_view


def dag_class_parameters(d: Session, class_: Class) raises LibError -> List[Constant]:
    """Read a class's own overloaded Constants in declaration order, as Class.parameters.

    Args:
        d: The owning session.
        class_: A live class, including its original declaration generation.

    Returns:
        An independent list of pinned Constants, excluding inherited parameters. Each uses the exact original
        ordered formal arguments; Y-8 requires the class's single type variable in every parameter's scheme.

    Raises:
        LibError: For foreign or stale handles, a refused checked formal or exhausted work. Refusal rolls back
            the entire batch's authored work; spent allowance remains spent. This does not retain a Class handle.
    """
    _own(d._state, class_)
    var marks = d._marks()
    try:
        var parameters = d._class_parameter_declarations(class_)
        d._state[].fmt_charge(UInt64(len(parameters)) + 1)
        var result = List[Constant](capacity=len(parameters))
        var allowance_owner = d._state.copy()
        for parameter in parameters:
            var formal = d.parameter_formal(parameter)
            var inspected = dag_view(d, formal, allowance_owner[].budget)
            result.append(dag_constant_from_formal(d, formal, inspected.constant()[1]))
        return result^
    except e:
        _rollback(d._state[], marks)
        raise e^
