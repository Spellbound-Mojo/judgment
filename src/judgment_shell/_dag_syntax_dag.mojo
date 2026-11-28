"""Bounded postorder inspection of selected, binder-free syntax over the bank session.

`SyntaxSelector`, `SyntaxNode`, `SyntaxDAG` and `syntax_dag` work over a `Session`. A node is an expression of the session, read through its views (`dag_view`); its
child slots are an application's: slot 0 the function, slot i its i-th argument. Constants, locals and literals have
none; a λ or a let is a binding edge, which a selection cannot cross. Nodes are shared by their bank node, which is
canonical, so each distinct term is visited once.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from termbank import Budget

from .errors import LibError, LibErrorKind
from .ws_session import Session
from ._ws_handles import Expr
from .ws_session import Session
from ._dag_views import TermView, dag_view


comptime _charge = _charge_work["syntax graph work: ", True]


trait SyntaxSelector(Movable):
    """Choose child slots using structural data only, as `SyntaxSelector`."""

    def select(mut self, d: Session, term: Expr, mut budget: Budget) raises LibError -> Optional[List[Int]]:
        """Select children in traversal order, or decline the whole graph.

        The selector may keep private metadata; callers discard it when traversal fails or declines.

        Args:
            d: The session.
            term: The node, an expression of the session.
            budget: Shared allowance, including the selector's work.

        Returns:
            Child slots (0 an application's function, i its i-th argument), an empty list for a leaf, or none to
            decline.

        Raises:
            LibError: Invalid input or exhaustion.
        """
        ...


struct SyntaxNode(Copyable):
    """One inspected node, its children preceding it in the graph."""

    var term: Expr
    """The node's expression."""
    var children: List[Int]
    """Child rows in the selector's order, repeated edges included."""

    def __init__(out self, term: Expr, var children: List[Int]):
        """A node.

        Args:
            term: Its expression.
            children: Its child rows.
        """
        self.term = term
        self.children = children^


struct SyntaxDAG(Copyable):
    """A per-invocation syntax graph with deterministic postorder rows, as `SyntaxDAG`."""

    var nodes: List[SyntaxNode]
    """Shared nodes, each visited once without crossing a binding edge."""
    var roots: List[Int]
    """Rows in input order, repeated roots included."""

    def __init__(out self, var nodes: List[SyntaxNode], var roots: List[Int]):
        """A graph.

        Args:
            nodes: Its nodes in postorder.
            roots: Its roots' rows.
        """
        self.nodes = nodes^
        self.roots = roots^


struct _Pending(Copyable):
    var term: Expr
    var children: Optional[List[Expr]]

    def __init__(out self, term: Expr, children: Optional[List[Expr]]):
        self.term = term
        self.children = children.copy()


def _room(size: Int, extra: Int, capacity: Int) raises LibError:
    if size > capacity or extra > capacity - size:
        raise LibError(LibErrorKind.LIMIT, "syntax graph capacity exceeded")


def _child(d: Session, term: Expr, slot: Int, mut budget: Budget) raises LibError -> Expr:
    # The slot's child: an application's function (0) or argument; a binding edge is refused.
    var inspected = dag_view(d, term, budget)
    var kind = inspected.kind()
    if kind == TermView.LAMBDA or kind == TermView.LET:
        raise LibError(LibErrorKind.UNSUPPORTED, "syntax graph cannot cross a binding edge")
    if kind != TermView.APPLY or slot < 0 or slot > len(inspected.apply()[1]):
        raise LibError(LibErrorKind.SHAPE, "no such child slot")
    if slot == 0:
        return inspected.apply()[0]
    return inspected.apply()[1][slot - 1]


def syntax_dag[S: SyntaxSelector](session: Session, terms: List[Expr], mut selector: S, mut budget: Budget,
                                  capacity: Int = Int.MAX,
                                  reverse_roots: Bool = False) raises LibError -> Optional[SyntaxDAG]:
    """Build a bounded postorder syntax DAG for `terms` guided by `selector`.

    Every root is validated before selection, unused and duplicate ones included. Binding edges are refused, so
    node identity suffices for the memo. No proof or declaration is made.

    Parameters:
        S: Selection policy implementing `SyntaxSelector`.

    Args:
        session: Owning session.
        terms: Root expressions.
        selector: Selection policy.
        budget: Work allowance.
        capacity: Maximum node capacity.
        reverse_roots: Whether to visit roots in reverse order.

    Returns:
        Built `SyntaxDAG` or None if declined.

    Raises:
        LibError: `KERNEL` for a stale root; `SHAPE` for a bad slot or capacity; `UNSUPPORTED` for a binding edge;
            `LIMIT` on exhaustion or capacity.
    """
    _charge(budget)
    if capacity < 0:
        raise LibError(LibErrorKind.SHAPE, "syntax graph capacity must be nonnegative")
    _room(0, len(terms), capacity)
    for term in terms:
        _charge(budget)
        _ = term.node()
    var pending = List[_Pending]()
    for i in range(len(terms)):
        _charge(budget)
        pending.append(_Pending(terms[i if reverse_roots else len(terms) - 1 - i], None))
    var nodes = List[SyntaxNode]()
    var positions = Dict[UInt32, Int]()
    while len(pending):
        _charge(budget)
        var item = pending.pop()
        var node = item.term.node()
        if node in positions:
            continue
        var children = List[Expr]()
        if item.children:
            children = item.children.take()
        else:
            var selected = selector.select(session, item.term, budget)
            if not selected:
                return None
            var slots = selected.take()
            _room(len(pending) + len(nodes), len(slots) + 1, capacity)
            for slot in slots:
                _charge(budget)
                children.append(_child(session, item.term, slot, budget))
            if len(children):
                _charge(budget, UInt64(len(children)))
                pending.append(_Pending(item.term, Optional(children.copy())))
                for i in range(len(children) - 1, -1, -1):
                    _charge(budget)
                    pending.append(_Pending(children[i], None))
                continue
        _room(len(pending) + len(nodes), 1, capacity)
        var indices = List[Int]()
        for child in children:
            _charge(budget)
            indices.append(positions.get(child.node()).value())
        positions[node] = len(nodes)
        nodes.append(SyntaxNode(item.term, indices^))
    var output = List[Int]()
    for term in terms:
        _charge(budget)
        output.append(positions.get(term.node()).value())
    return Optional(SyntaxDAG(nodes^, output^))
