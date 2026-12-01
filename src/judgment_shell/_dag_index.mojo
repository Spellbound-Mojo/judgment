"""A budgeted discrimination trie over the bank session.

`DiscriminationIndex` indexes a `Session`'s expressions.
Keys are read from the bank's canonical nodes: each rigid node records its head and arity, children in order (type
arguments included). In a pattern, a pattern variable, a type variable, or a node whose head is an ACU operator's
constant (`acu_constants`) consumes one arbitrary subtree. Literal payloads and binder indices are not keyed,
which admits false candidates; matching filters them. Heads are keyed by row: a pattern whose declaration a rollback
dropped may still yield candidates when a later declaration reuses its head, and matching rejects them.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from std.memory import ArcPointer
from fp.adt import GraphFoldHandler, dag_fold
from termbank import Budget
from termbank.dag import DagView, HeadId, NodeId
from termbank.dag import K_TVAR

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _DagState
from ._ws_rows import _DagNodeGraphView, _same
from ._ws_handles import Expr, acu_constants
from .ws_session import Session
from ._theorem_ids import TheoremId


comptime _charge = _charge_work["index work: ", True]


@fieldwise_init
struct _Key(ImplicitlyCopyable):
    var head: Optional[UInt32]
    var arity: Int
    var end: Int


struct _Trie(Copyable):
    var edges: Dict[Tuple[UInt32, Int], Int]
    var wildcard: Int
    var theorems: List[TheoremId]
    var theorem_ids: Dict[Int, Bool]

    def __init__(out self):
        self.edges = Dict[Tuple[UInt32, Int], Int]()
        self.wildcard = -1
        self.theorems = List[TheoremId]()
        self.theorem_ids = Dict[Int, Bool]()


def _acu_heads(d: Session, mut budget: Budget) raises LibError -> Dict[UInt32, Bool]:
    # The heads of the session's ACU operator constants, by declaration.
    return acu_constants(d, budget)


struct _KeysFold[vo: ImmOrigin, lo: ImmOrigin, ao: ImmOrigin, bo: MutOrigin, ro: MutOrigin](
    GraphFoldHandler, Movable
):
    comptime Node = UInt32
    comptime Result = UInt8
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var locals: Pointer[Dict[UInt32, Bool], Self.lo]
    var acu: Pointer[Dict[UInt32, Bool], Self.ao]
    var budget: Pointer[Budget, Self.bo]
    var result: Pointer[List[_Key], Self.ro]
    var pattern: Bool
    var starts: List[Int]

    def __init__(
        out self,
        view: Pointer[DagView, Self.vo],
        locals: Pointer[Dict[UInt32, Bool], Self.lo],
        acu: Pointer[Dict[UInt32, Bool], Self.ao],
        budget: Pointer[Budget, Self.bo],
        result: Pointer[List[_Key], Self.ro],
        pattern: Bool,
    ):
        self.view = view
        self.locals = locals
        self.acu = acu
        self.budget = budget
        self.result = result
        self.pattern = pattern
        self.starts = List[Int]()

    @always_inline
    def enter(mut self, node: UInt32, state: NoneType) raises LibError -> Optional[UInt8]:
        _charge(self.budget[])
        var head: UInt32
        var arity: Int
        var wild: Bool
        try:
            var row = self.view[].node(NodeId(node))
            head = row.head.index
            arity = Int(row.arity)
            var decl = self.view[].head(row.head).decl
            wild = self.pattern and (
                node in self.locals[]
                or self.view[].head_class(row.head) == K_TVAR
                or decl in self.acu[]
            )
        except e:
            raise _kernel_error("reading the bank: ", e)
        var at = len(self.result[])
        if wild:
            # ACU spines may collapse to any atom or their unit; requiring their original head would lose genuine
            # matches (T-4).
            self.result[].append(_Key(None, 0, at + 1))
            return UInt8(0)
        _charge(self.budget[], UInt64(arity))
        self.result[].append(_Key(head, arity, 0))
        self.starts.append(at)
        return None

    @always_inline
    def fold(mut self, node: UInt32, state: NoneType, children: Span[UInt8, _]) raises LibError -> UInt8:
        _charge(self.budget[])
        var at = self.starts.pop()
        self.result[][at].end = len(self.result[])
        return UInt8(0)


def _keys(d: Session, term: Expr, variables: List[Expr], pattern: Bool,
          mut budget: Budget) raises LibError -> List[_Key]:
    _same(d._state, term._state)
    var root = term.node()
    var locals = Dict[UInt32, Bool]()
    for x in variables:
        _charge(budget)
        _same(d._state, x._state)
        locals[x.node()] = True
    var acu = Dict[UInt32, Bool]()
    if pattern:
        acu = _acu_heads(d, budget)
    var result = List[_Key]()
    var view = d._state[].ws[][].view()
    var graph = _DagNodeGraphView(Pointer(to=view))
    var handler = _KeysFold(
        Pointer(to=view), Pointer(to=locals), Pointer(to=acu), Pointer(to=budget), Pointer(to=result), pattern
    )
    _ = dag_fold(graph, root, handler, None)
    return result^


struct _TargetForest(Movable):
    # Interned (node, continuation) cells share tails without flattening any target subtree.
    var cells: List[Tuple[UInt32, Int]]
    var indices: Dict[Tuple[UInt32, Int], Int]

    def __init__(out self):
        self.cells = List[Tuple[UInt32, Int]]()
        self.indices = Dict[Tuple[UInt32, Int], Int]()

    def prepend(mut self, node: UInt32, tail: Int, mut budget: Budget) raises LibError -> Int:
        _charge(budget)
        var key = (node, tail)
        var known = self.indices.get(key)
        if known:
            return known.value()
        if len(self.cells) == Int.MAX:
            raise LibError(LibErrorKind.LIMIT, "index query capacity exhausted")
        var id = len(self.cells)
        self.cells.append(key)
        self.indices[key] = id
        return id


struct DiscriminationIndex(Movable):
    """Term-indexing discrimination tree over a `Session`."""

    var _state: ArcPointer[_DagState]
    var _nodes: List[_Trie]
    var _rigid_heads: Dict[UInt32, Bool]

    def __init__(out self, session: Session):
        """Create an empty index for `session`.

        Args:
            session: Owning session.
        """
        self._state = session._state.copy()
        self._nodes = [_Trie()]
        self._rigid_heads = Dict[UInt32, Bool]()

    def add(mut self, session: Session, id: TheoremId, key_term: Expr, variables: List[Expr],
            mut budget: Budget) raises LibError:
        """Index `id` under pattern `key_term` with pattern `variables`.

        Args:
            session: Owning session.
            id: Theorem identifier.
            key_term: Pattern term.
            variables: Pattern variables.
            budget: Work allowance.

        Raises:
            LibError: `FORMAT` for a negative id; `WRONG_KERNEL`; `KERNEL` for a stale term; `LIMIT`. Failure leaves
                the trie unchanged; repeated additions are harmless.
        """
        _same(self._state, session._state)
        if id.index < 0:
            raise LibError(LibErrorKind.FORMAT, "a theorem index cannot be negative")
        var keys = _keys(session, key_term, variables, True, budget)
        var node = 0
        var at = 0
        while at < len(keys):
            _charge(budget)
            var next: Int
            if not keys[at].head:
                next = self._nodes[node].wildcard
            else:
                _charge(budget)
                next = self._nodes[node].edges.get((keys[at].head.value(), keys[at].arity), -1)
            if next < 0:
                break
            node = next
            at += 1
        if at == len(keys):
            _charge(budget)
            if id.index in self._nodes[node].theorem_ids:
                return
            _charge(budget)
        else:
            _charge(budget, UInt64(len(keys) - at) + 1)
        _charge(budget, UInt64(len(keys)))
        # All remaining input-sized work has been charged before mutation.
        for key in keys:
            if key.head:
                self._rigid_heads[key.head.value()] = True
        while at < len(keys):
            var next = len(self._nodes)
            self._nodes.append(_Trie())
            if keys[at].head:
                self._nodes[node].edges[(keys[at].head.value(), keys[at].arity)] = next
            else:
                self._nodes[node].wildcard = next
            node = next
            at += 1
        self._nodes[node].theorem_ids[id.index] = True
        self._nodes[node].theorems.append(id)

    def candidates(self, session: Session, target: Expr, mut budget: Budget) raises LibError -> List[TheoremId]:
        """Retrieve candidate theorem ids that may match `target`.

        Args:
            session: Owning session.
            target: Target expression.
            budget: Work allowance.

        Returns:
            Candidate theorem identifiers.

        Raises:
            LibError: `WRONG_KERNEL`; `KERNEL` for a stale term; `LIMIT`.
        """
        _same(self._state, session._state)
        _same(self._state, target._state)
        var root = target.node()
        var forest = _TargetForest()
        var work = List[Tuple[Int, Int]]()
        var changed = False
        var acu = _acu_heads(session, budget)
        if len(acu) > 0:
            _charge(budget, UInt64(len(self._rigid_heads)))
            try:
                var view = session._state[].ws[][].view()
                for h in self._rigid_heads:
                    changed = changed or view.head(HeadId(h)).decl in acu
            except e:
                raise _kernel_error("reading the bank: ", e)
        if changed:
            for i in range(len(self._nodes)):
                _charge(budget)
                work.append((i, -1))
        else:
            work.append((0, forest.prepend(root, -1, budget)))
        var visited = Dict[Tuple[Int, Int], Bool]()
        var seen = Dict[Int, Bool]()
        var ids = List[Int]()
        while len(work):
            _charge(budget)
            var task = work.pop()
            if task in visited:
                continue
            visited[task] = True
            ref node = self._nodes[task[0]]
            var at = task[1]
            if at < 0:
                for id in node.theorems:
                    _charge(budget)
                    if id.index in seen:
                        continue
                    seen[id.index] = True
                    ids.append(id.index)
                continue
            var current = forest.cells[at]
            if node.wildcard >= 0:
                work.append((node.wildcard, current[1]))
            _charge(budget)
            var head: UInt32
            var arity: Int
            try:
                var view = session._state[].ws[][].view()
                var row = view.node(NodeId(current[0]))
                head = row.head.index
                arity = Int(row.arity)
            except e:
                raise _kernel_error("reading the bank: ", e)
            var child = node.edges.get((head, arity), -1)
            if child >= 0:
                var tail = current[1]
                for slot in range(arity - 1, -1, -1):
                    _charge(budget)
                    var next: UInt32
                    try:
                        var view = session._state[].ws[][].view()
                        next = view.child(NodeId(current[0]), slot).index
                    except e:
                        raise _kernel_error("reading the bank: ", e)
                    tail = forest.prepend(next, tail, budget)
                work.append((child, tail))
        # The traversal is finite over trie/forest states; sort unique hits once.
        var width = len(ids)
        while width > 0:
            _charge(budget, UInt64(len(ids)))
            width >>= 1
        sort(ids)
        _charge(budget, UInt64(len(ids)))
        var result = List[TheoremId](capacity=len(ids))
        for id in ids:
            result.append(TheoremId(id))
        return result^
