"""A session's diagnostic renderer: `show(session, Expr, budget)` over a `Session` and its terms.

`show` renders a session's term through `_show_node`: the core's heads by their short names, connectives infix
and prefix, binders named `x0, x1, …` in traversal order, locals as `v0, v1, …` by first occurrence in the printout
(L1.5), type variables with their sorts, constants with their type and
term arguments, literals by value, and an ellipsis at the node bound. A non-core declaration prints as `name#` and the
session's declaration index (its `DECL` row in the bank). It reads the session's workspace and writes nothing, so it
needs no rollback; it charges what `_show_node` charges: one unit, the traversal, the names read and the text
written.
"""
from termbank import Budget

from .errors import LibError
from ._dag_views import HeadIndex
from ._node_show import _show_node
from ._ws_rows import _same
from ._ws_handles import Expr
from .ws_session import Session


def show(session: Session, e: Expr, mut budget: Budget, max_nodes: Int = 10000) raises LibError -> String:
    """Format expression `e` with bounded work and node count.

    Args:
        session: Owning session.
        e: Expression to format.
        budget: Work allowance.
        max_nodes: Maximum visited nodes.

    Returns:
        Human-readable representation.

    Raises:
        LibError: `WRONG_KERNEL` for another session's term; `KERNEL` for a stale handle or an unreadable node;
            `SHAPE` for a negative bound or a literal that does not decode; `LIMIT` on exhaustion.
    """
    _same(session._state, e._state)
    var node = e.node()
    ref st = e._state[]
    return _show_node(st.ws[][].view(), node, budget, max_nodes)


def show(session: Session, index: HeadIndex, e: Expr, mut budget: Budget,
         max_nodes: Int = 10000) raises LibError -> String:
    """Format expression `e` using a pre-built `HeadIndex`.

    Args:
        session: Owning session.
        index: Head index.
        e: Expression to format.
        budget: Work allowance.
        max_nodes: Maximum visited nodes.

    Returns:
        Human-readable representation.

    Raises:
        LibError: `WRONG_KERNEL` for another session's index or term, or a refusal of the session overload.
    """
    _same(session._state, index._state)
    return show(session, e, budget, max_nodes)
