"""Scoped placeholders with acyclic assignments and an exact undo trail over the bank session.

`MetaId`, `MetaStore` and `instantiate` work over a `Session`. A placeholder is a variable fixed under its frame; its value must lie under that
frame, before the variable. Substitution is the session's (`_instance`), so an expanded term is an expression of the
session; failures leave assignments and the trail unchanged.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from std.memory import ArcPointer
from fp.adt import GraphScratch, GraphVisitor, dag_visit_memoized
from termbank import Budget

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _DagState, _DagSyntax, _begin, _rollback, _mark
from ._ws_rows import TypeExpr, _SyntaxAllGraphView, _node_type, _same
from ._ws_handles import Expr, Frame
from .ws_session import Session
from ._dag_derived import fresh_name, _instance, _lies_under


comptime _charge = _charge_work["metavariable work: ", True]


struct MetaId(ImplicitlyCopyable):
    """A placeholder of its store, by index and variable, as `MetaId`."""

    var index: Int
    """The stable zero-based position in the store."""
    var _row: Int

    def __init__(out self, index: Int, row: Int):
        """Internal; identifiers come from `MetaStore.fresh`.

        Args:
            index: The position.
            row: The variable's authored row.
        """
        self.index = index
        self._row = row


struct _Meta(Copyable):
    var type: TypeExpr
    var frame: Frame
    var scope: Frame
    var variable: Expr
    var value: Optional[Expr]

    def __init__(out self, type: TypeExpr, frame: Frame, scope: Frame, variable: Expr):
        self.type = type
        self.frame = frame
        self.scope = scope
        self.variable = variable
        self.value = None


def _type_node(d: Session, t: Expr) raises LibError -> UInt32:
    # The type node of an expression, typed as an operation of its own and rolled back when typing added rows, as
    # `_is_prop` does: no authored type row per assignment.
    var node = t.node()
    ref st = d._state[]
    _begin(st)
    var top = st.ws[][].view().top()
    var marks = _mark(st)
    var ty: UInt32
    try:
        ty = _node_type(st, node)
    except e:
        _rollback(st, marks)
        raise _kernel_error("typing the assignment: ", e)
    if st.ws[][].view().top() != top:
        _rollback(st, marks)
    return ty


struct _MetaMentionsVisitor[so: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var budget: Pointer[Budget, Self.bo]
    var local: UInt32
    var found: Bool

    def __init__(out self, syntax: Pointer[List[_DagSyntax], Self.so], budget: Pointer[Budget, Self.bo], local: UInt32):
        self.syntax = syntax
        self.budget = budget
        self.local = local
        self.found = False

    @always_inline
    def visit(mut self, r: Int) raises LibError -> Bool:
        if self.found or r < 0:
            return False
        _charge(self.budget[])
        if self.syntax[][r].local == self.local:
            self.found = True
            return False
        return True


def _mentions(d: Session, term: Expr, variable: Expr, mut budget: Budget) raises LibError -> Bool:
    # Whether the authored term mentions the variable's local; each shared row once.
    _charge(budget)
    ref st = d._state[]
    var local = st.syntax[variable._row].local
    var graph = _SyntaxAllGraphView(Pointer(to=st.syntax))
    var visitor = _MetaMentionsVisitor(Pointer(to=st.syntax), Pointer(to=budget), local)
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, term._row, visitor, scratch)
    return visitor.found


struct MetaStore(Movable):
    """Search assignments of one session, as `MetaStore`.

    A fresh placeholder is a variable fixed under its frame; its value must lie under that frame, before the
    variable. Terms and later placeholders that mention it lie under its `scope`. Unresolved dependencies thus have a
    strict allocation order, and expansion in reverse order is finite and iterative. Undo removes assignments only.
    """

    var _state: ArcPointer[_DagState]
    var _entries: List[_Meta]
    var _trail: List[Int]

    def __init__(out self, d: Session):
        """An empty store of a session.

        Args:
            d: The session that allocates its placeholders.
        """
        self._state = d._state.copy()
        self._entries = List[_Meta]()
        self._trail = List[Int]()

    def _check(self, d: Session, m: MetaId) raises LibError -> Int:
        _same(self._state, d._state)
        if m.index < 0 or m.index >= len(self._entries):
            raise LibError(LibErrorKind.FORMAT, "invalid metavariable index")
        if self._entries[m.index].variable._row != m._row:
            raise LibError(LibErrorKind.FORMAT, "the metavariable belongs to another store")
        _ = self._entries[m.index].variable.node()
        _ = self._entries[m.index].scope.context()
        return m.index

    def fresh(mut self, d: Session, type: TypeExpr, frame: Frame,
              mut budget: Budget) raises LibError -> MetaId:
        """Allocate a typed placeholder whose value must lie under the frame.

        A later placeholder whose value may mention this one must be allocated under this one's `scope`: placeholders
        fixed side by side under one frame lie on two chains, and a value mentioning both is refused (`KERNEL`).

        Args:
            d: The session.
            type: The type of every assignment.
            frame: The frame available to the eventual value.
            budget: Charged before allocation.

        Returns:
            A stable identifier; `variable` and `scope` give its session form.

        Raises:
            LibError: `WRONG_KERNEL` for another session; `LIMIT`; what `fix` raises.
        """
        _same(self._state, d._state)
        _charge(budget)
        var fixed = d.fix(frame, fresh_name(d, "m"), type)
        var result = MetaId(len(self._entries), fixed[1]._row)
        self._entries.append(_Meta(type, frame, fixed[0], fixed[1]))
        return result

    def variable(self, d: Session, m: MetaId) raises LibError -> Expr:
        """The variable that mentions a placeholder in terms.

        Args:
            d: The session.
            m: An identifier of this store.

        Returns:
            The fixed variable, of the placeholder's type.

        Raises:
            LibError: `FORMAT`, `WRONG_KERNEL`, or `KERNEL` for a stale handle.
        """
        return self._entries[self._check(d, m)].variable

    def scope(self, d: Session, m: MetaId) raises LibError -> Frame:
        """The frame extended with the placeholder's variable.

        Args:
            d: The session.
            m: An identifier of this store.

        Returns:
            The frame for search terms and later dependent placeholders.

        Raises:
            LibError: `FORMAT`, `WRONG_KERNEL`, or `KERNEL` for a stale handle.
        """
        return self._entries[self._check(d, m)].scope

    def value(self, d: Session, m: MetaId) raises LibError -> Optional[Expr]:
        """The saved assignment, not expanded.

        Args:
            d: The session.
            m: An identifier of this store.

        Returns:
            The saved term, or none; `instantiate` expands.

        Raises:
            LibError: `FORMAT`, `WRONG_KERNEL`, or `KERNEL` for a stale handle.
        """
        var result = self._entries[self._check(d, m)].value
        if result:
            _ = result.value().node()
        return result

    def mark(self) -> Int:
        """The current undo position.

        Returns:
            The number of accepted assignments on the trail.
        """
        return len(self._trail)

    def undo_to(mut self, mark: Int, mut budget: Budget) raises LibError:
        """Restore an earlier assignment state, keeping the placeholders.

        Args:
            mark: An earlier trail length, from zero to the current mark.
            budget: Precharged before any change.

        Raises:
            LibError: `FORMAT` for an invalid mark; `LIMIT` with no change.
        """
        if mark < 0 or mark > len(self._trail):
            raise LibError(LibErrorKind.FORMAT, "invalid metavariable undo mark")
        _charge(budget, UInt64(len(self._trail) - mark) + 1)
        while len(self._trail) > mark:
            self._entries[self._trail.pop()].value = None

    def assign(mut self, d: Session, m: MetaId, t: Expr, mut budget: Budget) raises LibError:
        """Validate and trail one assignment, after expanding existing values.

        Args:
            d: The session.
            m: An unassigned placeholder of this store.
            t: The proposed value, possibly mentioning placeholders, under the scope of the last one it mentions.
            budget: Shared by expansion and the occurs check.

        Raises:
            LibError: `SHAPE` for a reassignment, another type, or a value that contains its placeholder; `KERNEL`
                for a value outside the placeholder's frame or a stale handle; `FORMAT`, `WRONG_KERNEL`, `LIMIT`.
                Failure leaves the assignments and the trail unchanged; spent work stays spent.
        """
        var i = self._check(d, m)
        _charge(budget)
        if self._entries[i].value:
            raise LibError(LibErrorKind.SHAPE, "undo an assignment before replacing it")
        if _type_node(d, t) != self._entries[i].type.node():
            raise LibError(LibErrorKind.SHAPE, "the metavariable assignment has the wrong type")
        var expanded = _expand(d, self, t, budget)
        if _mentions(d, expanded, self._entries[i].variable, budget):
            raise LibError(LibErrorKind.SHAPE, "the metavariable assignment contains itself")
        _charge(budget)
        # Under the placeholder's frame: its locals lie on that frame's chain, before the variable.
        _lies_under(d, self._entries[i].frame, expanded)
        self._entries[i].value = expanded
        self._trail.append(i)


struct _AssignedOccurrencesVisitor[so: ImmOrigin, ao: ImmOrigin, no: MutOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var assigned: Pointer[Dict[UInt32, Int], Self.ao]
    var needed: Pointer[Dict[Int, Bool], Self.no]
    var budget: Pointer[Budget, Self.bo]

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        assigned: Pointer[Dict[UInt32, Int], Self.ao],
        needed: Pointer[Dict[Int, Bool], Self.no],
        budget: Pointer[Budget, Self.bo],
    ):
        self.syntax = syntax
        self.assigned = assigned
        self.needed = needed
        self.budget = budget

    @always_inline
    def visit(mut self, r: Int) raises LibError -> Bool:
        if r < 0:
            return False
        _charge(self.budget[])
        ref row = self.syntax[][r]
        var entry = self.assigned[].get(row.local)
        if entry:
            self.needed[][entry.value()] = True
        _charge(self.budget[], UInt64(len(row.args)) + 2)
        return True


def _assigned_occurrences(d: Session, row: Int, assigned: Dict[UInt32, Int], mut needed: Dict[Int, Bool],
                          mut scratch: GraphScratch[UInt8], mut budget: Budget) raises LibError:
    # Authored rows preserve occurrences erased by canonicalization. Each shared
    # row/edge is charged once across the term and introduced replacement values.
    if row < 0:
        return
    ref st = d._state[]
    var graph = _SyntaxAllGraphView(Pointer(to=st.syntax))
    var visitor = _AssignedOccurrencesVisitor(
        Pointer(to=st.syntax), Pointer(to=assigned), Pointer(to=needed), Pointer(to=budget)
    )
    dag_visit_memoized(graph, row, visitor, scratch, keep_memo=True)


def _expand(d: Session, store: MetaStore, t: Expr, mut budget: Budget) raises LibError -> Expr:
    # Invocation-local indexes cannot survive assignment undo or session rollback.
    var assigned = Dict[UInt32, Int]()
    for i in range(len(store._entries)):
        _charge(budget)
        ref entry = store._entries[i]
        if entry.value:
            _ = entry.variable.node()
            _ = entry.value.value().node()
            assigned[d._state[].syntax[entry.variable._row].local] = i
    if len(assigned) == 0:
        return t
    var needed = Dict[Int, Bool]()
    var scratch = GraphScratch[UInt8]()
    _assigned_occurrences(d, t._row, assigned, needed, scratch, budget)
    var result = t
    for i in range(len(store._entries) - 1, -1, -1):
        _charge(budget)
        ref entry = store._entries[i]
        if i in needed and _mentions(d, result, entry.variable, budget):
            # Values can introduce earlier placeholders. Shadowing/rebinding may
            # erase a candidate, so retain the exact check on the current term.
            _assigned_occurrences(d, entry.value.value()._row, assigned, needed, scratch, budget)
            result = _instance(d, result, entry.variable, entry.value.value()._row)
    return result


def instantiate(session: Session, store: MetaStore, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Expr:
    """Instantiate metavariables in `t` from `store` at `frame`.

    Args:
        session: Owning session.
        store: Metavariable store.
        frame: Target frame.
        t: Template expression.
        budget: Work allowance.

    Returns:
        Instantiated expression.

    Raises:
        LibError: `WRONG_KERNEL` for another session's store; `KERNEL` for a term outside the frame or a stale
            handle; `LIMIT`.
    """
    _same(store._state, session._state)
    _charge(budget)
    _lies_under(session, frame, t)
    var result = _expand(session, store, t, budget)
    _lies_under(session, frame, result)
    return result
