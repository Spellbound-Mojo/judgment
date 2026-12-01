"""Deterministic, budgeted first-order matching with sort-aware ACU search over the bank session.

`Pattern`, `Match` (exported) and `match_terms` work over a `Session`'s expressions, with an explicit
depth-first stack, deterministic multiset partitions, ordered results, duplicate filtering and a `limit`.
Pattern variables are session variables (normally fixed with
`fix`), compared by their bank nodes; every other local is rigid.

The session supplies:

- term types: the engine's typing of a node; type variables of the pattern are matched first-order, and a binding of
  a sorted variable is admissible when the session's `of_class` (the kernel's membership side condition) accepts the
  value for each class of the sort;
- ACU operators: an instance `c[τ̄]` is one when the engine flattens `c[τ̄](u, c[τ̄](v, w))` over fresh variables of
  its carrier (fixed on one chain of fix frames, so the engine's top, which a fork's merge compares, stays, and no
  name enters the session's namespace), so the kernel's own signature decides it (admissibility included); its unit
  is the declared unit of one of `c`'s ACU declarations, instantiated at `τ̄`, that the engine drops from
  `c[τ̄](u, unit)`;
- verification: a candidate assignment is verified by rebuilding the authored pattern with the session's
  simultaneous type and term substitution and comparing the canonical bank node with the target's.

The type assignment is sorted by the structural order of its type variables' canonical nodes (T1.6, the order
`dag_compare` gives expressions); the term assignment is sorted by the variables' `LOCAL` rows, which follow the
order in which their binding sites were first fixed in the session's bank: a variable the session returns again
(`fix` of a name it holds) keeps its row, and two sessions over other snapshots can number them otherwise.

Binders are opened at internal fix frames (`open_binder`'s `internal`), and variables a type instantiation moves
are made again on one chain of fix frames: matching never moves the engine's top or adds a name to the session's
namespace. Refused (`SHAPE`): a designated variable that is not a session variable, and a pattern atom standing for
a composite node. The rebuilding, type-substitution and order comparisons are charged to the session's allowance,
the caller's budget one unit per rebuild and binding; both bound the work (G3).
"""
from .errors import _classified_error
from ._ws_state import _failed
from .errors import _is_limit
from .errors import _charge as _charge_work

from std.collections import Dict
from std.memory import ArcPointer
from std.sys import get_defined_string
from fp.adt import GraphScratch, GraphVisitor, dag_visit_memoized
from termbank import Budget
from termbank.dag import DagView, DECL_ACU_OPERATOR, DeclId, CtxId, DSetId, TheoryId, LocalId, NONE, NodeId, T_DECL
from judgment_core import Scratch, ScratchLimits, compare_refs

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _DagState, _DagSyntax, _begin, _failure, _rollback, _start, _undone
from ._ws_rows import (
    TypeExpr, _DagNodeGraphView, _SyntaxAllGraphView, _payload_local, _base_context, _local_type, _node_type, _pool,
    _same, _settle,
)
from ._ws_terms import (
    _TypeSubst, _deepest_free, _rebind, _rebase_type_context, _subst_row, _subst_type_node, _subst_type_row,
    _substitute_all,
)
from ._ws_handles import Class, Expr, Frame, _FRAME_BASE
from .ws_session import Session
from ._dag_theory import DagTheory
from ._dag_views import (
    TermView, K_APPLY, K_CONSTANT, K_LITERAL, K_TVAR, K_TYPE_CONSTRUCTOR, LOCAL_FLAG, _child_term, _child_type,
    _decl_name, let_value, open_binder, open_binder_at, dag_view, view_at,
)
from ._dag_equalities import _apply


comptime _charge = _charge_work["matching work: ", True]


struct Pattern(Copyable):
    """Designate variables as first-order pattern variables in a session's term, as `Pattern`.

    Ownership, liveness, duplicate variables, and first-order shape are validated by `match_terms`; unused
    designated variables need no assignment. The term must be authored syntax (as the session's operations build it):
    its rebuilding under an assignment follows the authored rows.
    """

    var _state: ArcPointer[_DagState]
    var term: Expr
    """The pattern's syntax."""
    var variables: List[Expr]
    """Variables to instantiate; all other locals remain rigid."""

    def __init__(out self, term: Expr, var variables: List[Expr]):
        """Describe a pattern without performing session operations.

        Args:
            term: The pattern term, of its owning session.
            variables: Designated variables, moved into the record.
        """
        self._state = term._state.copy()
        self.term = term
        self.variables = variables^


struct Match(Copyable):
    """A verified simultaneous term and type assignment in one session, as `Match`.

    Values are subterms of the target, free of the target's bound variables; handles are valid while their rows are
    (G6).
    """

    var _state: ArcPointer[_DagState]
    var assignment: List[Tuple[Expr, Expr]]
    """Used pattern variables and their values, sorted by the variables' local rows."""
    var type_assignment: List[Tuple[TypeExpr, TypeExpr]]
    """Inferred type variables and values, in the type variables' structural order (T1.6)."""

    def __init__(out self, state: ArcPointer[_DagState], var assignment: List[Tuple[Expr, Expr]],
                 var type_assignment: List[Tuple[TypeExpr, TypeExpr]]):
        """Internal; matches come from `match_terms`.

        Args:
            state: The session's state.
            assignment: The term assignment.
            type_assignment: The type assignment.
        """
        self._state = state.copy()
        self.assignment = assignment^
        self.type_assignment = type_assignment^


def _order(d: Session, a: UInt32, b: UInt32) raises LibError -> Int:
    # The type assignment's order: the structural order of canonical nodes (T1.6) that `dag_compare` gives
    # expressions, here of the type variables' nodes; it depends on the types only, never on interning history (G1).
    ref st = d._state[]
    var c: Int
    var charged: UInt64
    try:
        var view = st.engine.producing_view()
        var s = Scratch(ScratchLimits(1 << 12, 1 << 24))
        c = compare_refs(view, s, UInt64(a), UInt64(b))
        charged = s.charged
    except e:
        raise _kernel_error("comparing types: ", e)
    st.fmt_charge(charged)
    return c


# ------------------------------------------------------------------ raw rows


@fieldwise_init
struct _Row(Copyable):
    var cls: UInt8
    var head: UInt32
    var decl: UInt32
    var arity: Int
    var locals: Bool
    var children: List[UInt32]


def _row(d: Session, node: UInt32) raises LibError -> _Row:
    try:
        var view = d._state[].ws[][].view()
        var r = view.node(NodeId(node))
        var children = List[UInt32]()
        for i in range(Int(r.arity)):
            children.append(view.child(NodeId(node), i).index)
        return _Row(view.head_class(r.head), r.head.index, view.head(r.head).decl, Int(r.arity),
                    (r.flags & LOCAL_FLAG) != 0, children^)
    except e:
        raise _kernel_error("reading the bank: ", e)


struct _FirstOrderVisitor[vo: ImmOrigin, varo: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var variables: Pointer[Dict[UInt32, Int], Self.varo]
    var budget: Pointer[Budget, Self.bo]

    def __init__(
        out self,
        view: Pointer[DagView, Self.vo],
        variables: Pointer[Dict[UInt32, Int], Self.varo],
        budget: Pointer[Budget, Self.bo],
    ):
        self.view = view
        self.variables = variables
        self.budget = budget

    @always_inline
    def visit(mut self, node: UInt32) raises LibError -> Bool:
        _charge(self.budget[])
        var r = self.view[].node(NodeId(node))
        _charge(self.budget[], UInt64(r.arity))
        if self.view[].head_class(r.head) == K_APPLY and r.arity > 0:
            if self.view[].child(NodeId(node), 0).index in self.variables[]:
                raise LibError(LibErrorKind.UNSUPPORTED, "A pattern variable occurs in function position")
        return True


def _first_order(d: Session, term: UInt32, variables: Dict[UInt32, Int], mut budget: Budget) raises LibError:
    var view = d._state[].ws[][].view()
    var graph = _DagNodeGraphView(Pointer(to=view))
    var visitor = _FirstOrderVisitor(Pointer(to=view), Pointer(to=variables), Pointer(to=budget))
    var scratch = GraphScratch[UInt8]()
    try:
        dag_visit_memoized(graph, term, visitor, scratch)
    except e:
        if e.kind == LibErrorKind.UNSUPPORTED or e.kind == LibErrorKind.LIMIT:
            raise e^
        raise _kernel_error("reading the bank: ", e)


def _composite(mut st: _DagState, node: UInt32) raises LibError -> Bool:
    # Whether an atom's node is composite: neither a leaf, a literal, nor a constant's instance (type arguments only).
    var view = st.ws[][].view()
    var n = view.node(NodeId(node))
    var c = view.head_class(n.head)
    if n.arity == 0 or c == K_LITERAL:
        return False
    if c != K_CONSTANT:
        return True
    _begin(st)
    return Int(n.arity) != st.engine.instance_arity(UInt64(n.head.index), st.work)


struct _AuthoredPatternVisitor[so: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var state: ArcPointer[_DagState]
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var budget: Pointer[Budget, Self.bo]

    def __init__(
        out self,
        state: ArcPointer[_DagState],
        syntax: Pointer[List[_DagSyntax], Self.so],
        budget: Pointer[Budget, Self.bo],
    ):
        self.state = state.copy()
        self.syntax = syntax
        self.budget = budget

    def visit(mut self, r: Int) raises LibError -> Bool:
        if r < 0:
            return False
        _charge(self.budget[])
        ref row = self.syntax[][r]
        if row.form == 0:
            if row.local != NONE:
                return False
            var composite: Bool
            try:
                composite = _composite(self.state[], row.node)
            except e:
                raise _kernel_error("reading the pattern: ", e)
            if composite:
                raise LibError(LibErrorKind.SHAPE, "A pattern must be authored syntax: an atom stands for a composite term")
            return False
        return True


def _authored(d: Session, row: Int, mut budget: Budget) raises LibError:
    # The pattern's rebuilding follows its authored rows: an atom must be a leaf (a variable, a literal, a constant or
    # a constant's instance), never a composite node a view handed out.
    if row < 0:
        return
    ref st = d._state[]
    var graph = _SyntaxAllGraphView(Pointer(to=st.syntax))
    var visitor = _AuthoredPatternVisitor(d._state, Pointer(to=st.syntax), Pointer(to=budget))
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, row, visitor, scratch)


struct _FrameForVisitor[vo: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var budget: Pointer[Budget, Self.bo]
    var local_head: UInt32
    var deepest: UInt32
    var depth: Int

    def __init__(out self, view: Pointer[DagView, Self.vo], budget: Pointer[Budget, Self.bo], local_head: UInt32):
        self.view = view
        self.budget = budget
        self.local_head = local_head
        self.deepest = NONE
        self.depth = -1

    @always_inline
    def visit(mut self, n: UInt32) raises LibError -> Bool:
        _charge(self.budget[])
        var r = self.view[].node(NodeId(n))
        if (r.flags & LOCAL_FLAG) == 0:
            return False
        if r.head.index == self.local_head:
            var l = _payload_local(self.view[], r.payload)
            if l:
                var f = self.view[].local_frame(l.value())
                if f:
                    var k = Int(self.view[].context(f.value()).depth)
                    if k > self.depth:
                        self.depth = k
                        self.deepest = f.value().index
            return False
        return True


def _frame_for(d: Session, node: UInt32, mut budget: Budget, fallback: Optional[Frame] = None) raises LibError -> Frame:
    # The deepest frame of the term's locals (they lie on one chain), or the base frame for a term without locals: the
    # frame its binders are opened over.
    var view = d._state[].ws[][].view()
    var local_head = view.core().local
    var graph = _DagNodeGraphView(Pointer(to=view))
    var visitor = _FrameForVisitor(Pointer(to=view), Pointer(to=budget), local_head)
    var scratch = GraphScratch[UInt8]()
    try:
        dag_visit_memoized(graph, node, visitor, scratch)
    except e:
        if e.kind == LibErrorKind.LIMIT:
            raise e^
        raise _kernel_error("reading the bank: ", e)
    if visitor.deepest == NONE:
        return fallback.value() if fallback else d.base()
    return Frame(d._state, d._state[].epoch, visitor.deepest, _FRAME_BASE, -1, False, False)


def _captured_frame(d: Session, source: Frame, selected: Frame, mut budget: Budget) raises LibError -> Frame:
    # Rebase the pattern's distinct lexical chain into the selected theory without moving its locals.
    var capture = DagTheory(d, selected)
    var context = source.context()
    var required: UInt32
    try:
        required = d._state[].ws[][].verified_view().context(CtxId(context)).theory.index
    except error:
        raise _kernel_error("reading pattern context: ", error)
    if required == capture._theory:
        return source
    capture._includes(required, budget)
    ref st = d._state[]
    var marks = _start(st)
    var made: UInt32
    try:
        made = _rebase_type_context(st, context, selected._context)
    except error:
        raise _undone(st, marks, error, String("rebasing pattern context: ", error))
    try:
        _settle(st)
    except error:
        raise _undone(st, marks, error, String("settling pattern context: ", error))
    return Frame(d._state, st.epoch, made, _FRAME_BASE, -1, source._local, source._local)


struct _MentionsNodeVisitor[vo: ImmOrigin, lo: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var locals: Pointer[Dict[UInt32, Bool], Self.lo]
    var budget: Pointer[Budget, Self.bo]
    var found: Bool

    def __init__(
        out self,
        view: Pointer[DagView, Self.vo],
        locals: Pointer[Dict[UInt32, Bool], Self.lo],
        budget: Pointer[Budget, Self.bo],
    ):
        self.view = view
        self.locals = locals
        self.budget = budget
        self.found = False

    @always_inline
    def visit(mut self, n: UInt32) raises LibError -> Bool:
        if self.found:
            return False
        _charge(self.budget[])
        if n in self.locals[]:
            self.found = True
            return False
        var r = self.view[].node(NodeId(n))
        return (r.flags & LOCAL_FLAG) != 0


def _mentions(d: Session, node: UInt32, locals: Dict[UInt32, Bool], mut budget: Budget) raises LibError -> Bool:
    # Whether a term mentions one of the local nodes: the nodes holding a local are walked once each.
    if len(locals) == 0:
        return False
    var view = d._state[].ws[][].view()
    var graph = _DagNodeGraphView(Pointer(to=view))
    var visitor = _MentionsNodeVisitor(Pointer(to=view), Pointer(to=locals), Pointer(to=budget))
    var scratch = GraphScratch[UInt8]()
    try:
        dag_visit_memoized(graph, node, visitor, scratch)
    except e:
        if e.kind == LibErrorKind.LIMIT:
            raise e^
        raise _kernel_error("reading the bank: ", e)
    return visitor.found


def _type_handle(d: Session, node: UInt32) raises LibError -> TypeExpr:
    ref st = d._state[]
    var row: Int
    try:
        row = _child_type(st, st.ws[][].view(), node)
    except e:
        raise _kernel_error("reading the bank: ", e)
    return TypeExpr(d._state, st.epoch, row)


def _type_node(d: Session, e: Expr, mut memo: Dict[UInt32, UInt32], signature: UInt32 = NONE) raises LibError -> UInt32:
    # A term's type node, the engine's typing; an operation of its own (G9).
    var node = e.node()
    var known = memo.get(node)
    if known:
        return known.value()
    ref st = d._state[]
    var marks = _start(st)
    var ty: UInt32
    try:
        ty = _node_type(st, node, signature)
        _settle(st)
    except err:
        raise _undone(st, marks, err, String("typing a term: ", err))
    memo[node] = ty
    return ty


# ------------------------------------------------------------------ types


def _classes(st: _DagState, sort: List[UInt32], mut classes: List[Tuple[UInt32, String]]) raises LibError:
    # A sort's classes, by their atoms' declarations, with their names.
    var view = st.ws[][].view()
    for atom in sort:
        var c = view.head(view.node(NodeId(atom)).head).decl
        classes.append((c, _decl_name(view, c)))


def _admissible(d: Session, alpha: UInt32, tau: UInt32, sort: List[UInt32], mut members: Dict[Int, Bool],
                mut budget: Budget, capture: Optional[DagTheory] = None) raises LibError -> Bool:
    # A value of a sorted type variable has each class of its sort, as the kernel's `of_class` decides it.
    if len(sort) == 0:
        return True
    var key = (Int(alpha) << 32) | Int(tau)
    var known = members.get(key)
    if known:
        return known.value()
    _charge(budget, UInt64(len(sort)))
    if capture:
        var holds = capture.value()._member(tau, alpha, budget)
        members[key] = holds
        return holds
    var classes = List[Tuple[UInt32, String]]()
    var failed = False
    var cause = Optional[LibError]()
    try:
        _classes(d._state[], sort, classes)
    except e:
        failed = True
        cause = _kernel_error("", e)
    if failed:
        raise _kernel_error("reading a sort: ", cause.value())
    var kind = _type_handle(d, tau)
    var holds = True
    var limited = False
    for c in classes:
        try:
            _ = d.of_class(kind, Class(d._state, d._state[].epoch, c[0], c[1]))
        except e:
            if e.kind == LibErrorKind.LIMIT:
                limited = True
                cause = e.copy()
            holds = False
        if not holds:
            break
    if limited:
        raise cause.value()._with_message(String("deciding a sort: ", cause.value().message))
    members[key] = holds
    return holds


def _match_type(d: Session, pattern: UInt32, target: UInt32, mut values: List[Tuple[UInt32, UInt32]],
                mut bound_map: Dict[UInt32, UInt32],
                mut members: Dict[Int, Bool], mut budget: Budget, capture: Optional[DagTheory] = None) raises LibError -> Bool:
    # First-order matching of type nodes; every type variable of the pattern is a variable. The extension of the
    # simultaneous seed is published only on success. Memoize visited `(pattern, target)` pairs for DAG linearity (G2/G15).
    _charge(budget)
    var mark = len(values)
    var accepted = False
    try:
        var seen = Dict[UInt64, Bool]()
        var work: List[Tuple[UInt32, UInt32]] = [(pattern, target)]
        while len(work):
            _charge(budget, 2)
            var pair = work.pop()
            var key = (UInt64(pair[0]) << 32) | UInt64(pair[1])
            if key in seen:
                continue
            seen[key] = True
            var p = _row(d, pair[0])
            if p.cls == K_TVAR:
                var existing = bound_map.get(pair[0])
                if existing:
                    if existing.value() != pair[1]:
                        return False
                    continue
                if not _admissible(d, pair[0], pair[1], p.children, members, budget, capture):
                    return False
                bound_map[pair[0]] = pair[1]
                values.append(pair)
                continue
            var t = _row(d, pair[1])
            if t.cls != p.cls or t.head != p.head or t.arity != p.arity:
                return False
            _charge(budget, UInt64(p.arity))
            for i in range(p.arity - 1, -1, -1):
                work.append((p.children[i], t.children[i]))
        accepted = True
        return True
    finally:
        if not accepted:
            # Undo was prepaid by each visited pair; failure cannot exhaust it.
            while len(values) > mark:
                var pair = values.pop()
                _ = bound_map.pop(pair[0], UInt32(0))


def _subst_of(mut st: _DagState, types: List[Tuple[UInt32, UInt32]], signature: UInt32 = NONE, frame: UInt32 = NONE) raises LibError -> _TypeSubst:
    st.budget.charge(UInt64(len(types)))
    var sub = _TypeSubst(signature, frame)
    var view = st.ws[][].view()
    for pair in types:
        sub.replacements[pair[0]] = _child_type(st, view, pair[1])
    return sub^


def _instantiate(d: Session, f: Expr, types: List[Tuple[UInt32, UInt32]],
                 mut budget: Budget, signature: UInt32 = NONE) raises LibError -> Expr:
    # A constant's instance at the type assignment so far.
    var node = f.node()
    if len(types) == 0:
        return f
    _charge(budget)
    ref st = d._state[]
    var marks = _start(st)
    var row = f._row
    try:
        var sub = _subst_of(st, types, signature)
        var view = st.engine.w[].view()
        var r = view.node(NodeId(node))
        var args = List[UInt64]()
        var same = True
        for i in range(Int(r.arity)):
            var c = view.child(NodeId(node), i).index
            var c2 = _subst_type_node(st, c, sub)
            same = same and c2 == c
            args.append(UInt64(c2))
        if not same:
            var out = UInt32(st.engine.instance(UInt64(r.head.index), Span(args), st.work))
            _settle(st)
            row = _child_term(st, st.ws[][].view(), out, budget, signature)
        else:
            _settle(st)
    except e:
        raise _undone(st, marks, e, String("instantiating a function: ", e))
    if row == f._row:
        return f
    return Expr(d._state, st.epoch, row)


# ------------------------------------------------------------------ ACU operators


def _scan_acu(st: _DagState, mut budget: Budget, theory: UInt32) raises LibError -> Dict[UInt32, List[UInt32]]:
    var result = Dict[UInt32, List[UInt32]]()
    var view = st.ws[][].view()
    var count = view.counts_at(view.top())[T_DECL]
    budget.charge(UInt64(count) + 1)
    for i in range(Int(count)):
        var a = DeclId(UInt32(i))
        if view.decl_kind(a) != DECL_ACU_OPERATOR:
            continue
        if theory != NONE:
            # A visibility lookup binary-searches a version vector with UInt32 indices.
            budget.charge(32)
            if not view.visible(TheoryId(theory), a):
                continue
        var c = view.decl_operand(a, 0)
        if c not in result:
            result[c] = List[UInt32]()
        result[c].append(a.index)
    return result^


def _acu_declarations(d: Session, mut budget: Budget, theory: UInt32 = NONE) raises LibError -> Dict[UInt32, List[UInt32]]:
    # Each constant's visible ACU operator declarations, in declaration order.
    try:
        return _scan_acu(d._state[], budget, theory)
    except e:
        if _is_limit(e):
            raise _classified_error(e, LibErrorKind.LIMIT, String(e))
        raise _kernel_error("reading the declarations: ", e)


def _bind_types(mut st: _DagState, pattern: UInt32, target: UInt32, mut bindings: Dict[UInt32, UInt32],
                mut seen: Dict[UInt64, Bool]) raises LibError -> Bool:
    # Syntactic first-order matching of a declaration's type arguments against an instance's.
    # Each exact node pair is expanded once; the DAG bounds the worklist (G2).
    var view = st.engine.w[].view()
    var tvar = view.core().tvar
    var work: List[Tuple[UInt32, UInt32]] = [(pattern, target)]
    while len(work):
        st.fmt_charge(1)
        var pair = work.pop()
        var key = (UInt64(pair[0]) << 32) | UInt64(pair[1])
        if key in seen:
            continue
        seen[key] = True
        var p = view.node(NodeId(pair[0]))
        if p.head.index == tvar:
            var bound = bindings.get(pair[0])
            if bound:
                if bound.value() != pair[1]:
                    return False
            else:
                bindings[pair[0]] = pair[1]
            continue
        var t = view.node(NodeId(pair[1]))
        if p.head.index != t.head.index or p.arity != t.arity:
            return False
        st.fmt_charge(UInt64(p.arity))
        for i in range(Int(p.arity)):
            work.append((view.child(NodeId(pair[0]), i).index, view.child(NodeId(pair[1]), i).index))
    return True


def _retype(mut st: _DagState, node: UInt32, bindings: Dict[UInt32, UInt32],
            mut memo: Dict[UInt32, UInt32]) raises LibError -> UInt32:
    # One fixed substitution's type DAG: explicit postorder, each distinct node
    # rebuilt once (G2, G15). Charge every task/edge; children precede parents.
    var work: List[Tuple[UInt32, Bool]] = [(node, False)]
    while len(work):
        st.fmt_charge(1)
        var task = work.pop()
        var at = task[0]
        if at in memo:
            continue
        var bound = bindings.get(at)
        if bound:
            memo[at] = bound.value()
            continue
        var view = st.engine.w[].view()
        var r = view.node(NodeId(at))
        if view.head_class(r.head) != K_TYPE_CONSTRUCTOR or r.arity == 0:
            memo[at] = at
            continue
        if not task[1]:
            work.append((at, True))
            for i in range(Int(r.arity) - 1, -1, -1):
                st.fmt_charge(1)
                work.append((view.child(NodeId(at), i).index, False))
            continue
        var args = List[UInt64]()
        var same = True
        for i in range(Int(r.arity)):
            st.fmt_charge(1)
            var c = view.child(NodeId(at), i).index
            var c2 = memo.get(c).value()
            same = same and c2 == c
            args.append(UInt64(c2))
        var head = r.head.index
        memo[at] = at if same else UInt32(st.engine.type_application(UInt64(head), Span(args), st.work))
    return memo.get(node).value()


def _unit_at(mut st: _DagState, unit: UInt32, bindings: Dict[UInt32, UInt32]) raises LibError -> UInt32:
    # A declared unit (an atomic term) at an instance's type arguments; NONE when it is no atom this can instantiate.
    var view = st.engine.w[].view()
    var r = view.node(NodeId(unit))
    var c = view.head_class(r.head)
    if r.arity == 0 or c == K_LITERAL:
        return unit
    if c != K_CONSTANT or Int(r.arity) != st.engine.instance_arity(UInt64(r.head.index), st.work):
        return NONE
    var args = List[UInt64]()
    var memo = Dict[UInt32, UInt32]()
    for i in range(Int(r.arity)):
        args.append(UInt64(_retype(st, view.child(NodeId(unit), i).index, bindings, memo)))
        view = st.engine.w[].view()
    return UInt32(st.engine.instance(UInt64(r.head.index), Span(args), st.work))


def _acu_probe(mut st: _DagState, f: UInt32, candidates: List[UInt32], signature: UInt32 = NONE, frame: UInt32 = NONE) raises LibError -> Tuple[Bool, UInt32]:
    # Whether the engine treats the instance as an ACU operator, and its unit or NONE.
    var view = st.engine.w[].view()
    var arrow = view.core().arrow
    var r = view.node(NodeId(f))
    var ftype = _node_type(st, f, signature)
    view = st.engine.w[].view()
    var tr = view.node(NodeId(ftype))
    if tr.head.index != arrow:
        return (False, NONE)
    var carrier = view.child(NodeId(ftype), 0).index
    var rest = view.child(NodeId(ftype), 1).index
    var rr = view.node(NodeId(rest))
    if rr.head.index != arrow or view.child(NodeId(rest), 0).index != carrier:
        return (False, NONE)
    if view.child(NodeId(rest), 1).index != carrier or view.node(NodeId(carrier)).head.index == arrow:
        return (False, NONE)
    # Three variables of the carrier on one chain of fix frames over the base frame (nd_fix): the engine's top, which
    # a fork's merge compares, stays, and no name enters the session's namespace.
    # Reserved names (D10): distinct by parent, since each extends the last one's frame.
    var names: List[StaticString] = ["·match·acu·u", "·match·acu·v", "·match·acu·w"]
    var vars = List[UInt64]()
    var parent = _base_context(st) if frame == NONE else frame
    for name in names:
        var fx = st.engine.nd_fix(parent, _pool(st, String(name)), UInt64(carrier), st.work)
        vars.append(st.engine.variable_term(UInt64(fx[0]), st.work))
        parent = fx[1]
    var fu = st.engine.application(UInt64(f), vars[0], st.work, signature)
    var inner = st.engine.application(st.engine.application(UInt64(f), vars[1], st.work, signature), vars[2], st.work, signature)
    var outer = st.engine.application(fu, inner, st.work, signature)
    view = st.engine.w[].view()
    var o = view.node(NodeId(UInt32(outer)))
    if o.head.index != r.head.index or Int(o.arity) != Int(r.arity) + 3:
        return (False, NONE)
    for a in candidates:
        var decl = DeclId(a)
        view = st.engine.w[].view()
        if Int(view.decl_operand(decl, 1)) != Int(r.arity):
            continue
        var unit = view.acu_unit(decl)
        if unit == NONE:
            continue
        var bindings = Dict[UInt32, UInt32]()
        var seen = Dict[UInt64, Bool]()
        var matched = True
        for i in range(Int(r.arity)):
            view = st.engine.w[].view()
            var rho = view.decl_operand(decl, 2 + i)
            var tau = view.child(NodeId(f), i).index
            if not _bind_types(st, rho, tau, bindings, seen):
                matched = False
                break
        if not matched:
            continue
        var at = _unit_at(st, unit, bindings)
        if at == NONE:
            continue
        if st.engine.application(fu, UInt64(at), st.work, signature) == vars[0]:
            return (True, at)
    return (True, NONE)


def _acu(d: Session, f: Expr, acu: Dict[UInt32, List[UInt32]],
         mut memo: Dict[UInt32, Tuple[Bool, Optional[Expr]]],
         mut budget: Budget, signature: UInt32 = NONE, frame: UInt32 = NONE) raises LibError -> Tuple[Bool, Optional[Expr]]:
    # The session signature's classification of a constant's instance: an ACU operator, and its unit.
    _charge(budget)
    var node = f.node()
    var known = memo.get(node)
    if known:
        return known.value().copy()
    var r = _row(d, node)
    var none: Optional[Expr] = None
    var result = (False, none)
    var candidates = acu.get(r.decl)
    if r.cls == K_CONSTANT and candidates:
        _charge(budget, UInt64(len(candidates.value())))
        ref st = d._state[]
        var marks = _start(st)
        var probe: Tuple[Bool, UInt32]
        var unit_row = -1
        try:
            probe = _acu_probe(st, node, candidates.value(), signature, frame)
            _settle(st)
            if probe[1] != NONE:
                unit_row = _child_term(st, st.ws[][].view(), probe[1], budget, signature)
        except e:
            raise _undone(st, marks, e, String("classifying an ACU instance: ", e))
        if unit_row >= 0:
            result = (probe[0], Optional(Expr(d._state, st.epoch, unit_row)))
        else:
            result = (probe[0], none)
    memo[node] = result.copy()
    return result^


# ------------------------------------------------------------------ search


struct _Task(Copyable):
    var pattern: Expr
    var target: Expr
    var pframe: Frame
    var tframe: Frame
    var partition: Bool
    var children: List[Expr]
    var atoms: List[Expr]
    var owners: List[Int]
    var previous_equal: List[Int]
    var function: Optional[Expr]
    var unit: Optional[Expr]
    var started: Bool

    def __init__(out self, p: Expr, t: Expr, pf: Frame, tf: Frame):
        self.pattern = p
        self.target = t
        self.pframe = pf
        self.tframe = tf
        self.partition = False
        self.children = List[Expr]()
        self.atoms = List[Expr]()
        self.owners = List[Int]()
        self.previous_equal = List[Int]()
        self.function = None
        self.unit = None
        self.started = False


struct _State(Copyable):
    var tasks: List[_Task]
    var values: List[Tuple[Int, Expr]]
    var types: List[Tuple[UInt32, UInt32]]
    var binders: List[Tuple[UInt32, UInt32]]
    var value_index: Dict[Int, Expr]
    var type_index: Dict[UInt32, UInt32]
    var binder_index: Dict[UInt32, UInt32]
    var structural: Dict[Tuple[UInt32, UInt32, UInt32, UInt32], Bool]

    def __init__(out self):
        self.tasks = List[_Task]()
        self.values = List[Tuple[Int, Expr]]()
        self.types = List[Tuple[UInt32, UInt32]]()
        self.binders = List[Tuple[UInt32, UInt32]]()
        self.value_index = Dict[Int, Expr]()
        self.type_index = Dict[UInt32, UInt32]()
        self.binder_index = Dict[UInt32, UInt32]()
        self.structural = Dict[Tuple[UInt32, UInt32, UInt32, UInt32], Bool]()


def _clone(state: _State, mut budget: Budget) raises LibError -> _State:
    _charge(budget, UInt64(len(state.tasks) + len(state.structural) + 2 * (len(state.values) + len(state.types) + len(state.binders))) + 1)
    for task in state.tasks:
        _charge(budget, UInt64(len(task.children) + len(task.atoms) + len(task.owners) + len(task.previous_equal)) + 1)
    return state.copy()


def _next_partition(mut task: _Task, mut budget: Budget) raises LibError -> Bool:
    if not task.started:
        task.started = True
        return True
    var i = len(task.owners) - 1
    while i >= 0:
        _charge(budget)
        task.owners[i] += 1
        if task.owners[i] < len(task.children):
            # Lexicographically first representative of each equal-atom distribution. Reset the suffix to its
            # smallest legal owners, including equal atoms that are not adjacent (LG3; the limit keeps a prefix).
            for j in range(i + 1, len(task.owners)):
                _charge(budget)
                var previous = task.previous_equal[j]
                task.owners[j] = task.owners[previous] if previous >= 0 else 0
            return True
        task.owners[i] = 0
        i -= 1
    return False


def _partition(d: Session, task: _Task, mut state: _State, mut budget: Budget, captured: Bool = False) raises LibError -> Bool:
    for i in range(len(task.children) - 1, -1, -1):
        _charge(budget)
        var atoms = List[Expr]()
        for j in range(len(task.atoms)):
            _charge(budget)
            if task.owners[j] == i:
                atoms.append(task.atoms[j])
        var target: Expr
        if len(atoms) == 0:
            if not task.unit:
                return False
            target = task.unit.value()
        elif len(atoms) == 1:
            target = atoms[0]
        else:
            var f = task.function.value()
            target = d.apply_at(task.tframe, f, [atoms[0], atoms[1]]) if captured else _apply(f, [atoms[0], atoms[1]])
            for k in range(2, len(atoms)):
                _charge(budget)
                target = d.apply_at(task.tframe, f, [target, atoms[k]]) if captured else _apply(f, [target, atoms[k]])
        state.tasks.append(_Task(task.children[i], target, task.pframe, task.tframe))
    return True


def _rebuilds(d: Session, p: Pattern, locals: List[UInt32], state: _State, target: UInt32,
              mut budget: Budget, signature: UInt32 = NONE, frame: UInt32 = NONE) raises LibError -> Bool:
    # The authored pattern under the simultaneous type and term assignment, canonical, is the target. The types go
    # first: a variable whose type moves is made again at its new type (fixed in one chain below the pattern's
    # deepest frame, so the term keeps one chain), then the variables are replaced by their values. An instance the
    # session cannot build (`SHAPE`) is no match.
    _charge(budget, UInt64(len(state.values) + len(state.types)) + 1)
    ref st = d._state[]
    var marks = _start(st)
    var node = NONE
    var refused = False
    var failed = False
    var cause = Optional[LibError]()
    try:
        var row = p.term._row
        var olds = List[UInt32]()
        var bys = List[Int]()
        for v in state.values:
            olds.append(locals[v[0]])
            bys.append(v[1]._row)
        var moves = False
        for pair in state.types:
            moves = moves or pair[0] != pair[1]
        if moves:
            var sub = _subst_of(st, state.types, signature, frame)
            var deepest = _deepest_free(st, [row], List[UInt32]())
            if frame != NONE:
                deepest = frame if deepest == NONE else _rebase_type_context(st, deepest, frame)
            for i in range(len(state.values)):
                var x = p.variables[state.values[i][0]]._row
                var lt = _local_type(st, olds[i])
                var nt = _subst_type_node(st, lt, sub)
                if nt == lt:
                    continue
                var label = st.syntax[x].label.copy()
                var trow = _subst_type_row(st, st.syntax[x].type_id, sub)
                # Each variable made again extends the last one's frame (the base frame's first): the new variables
                # lie on one chain of fix frames, and the engine's top stays (a fork's merge compares it).
                if deepest == NONE:
                    deepest = _base_context(st) if frame == NONE else frame
                var fresh = _rebind(st, label, nt, trow, deepest, signature, internal=True)
                var frame = st.engine.w[].view().local_frame(LocalId(st.syntax[fresh].local))
                if frame:
                    deepest = frame.value().index
                sub.locals[Int(olds[i])] = fresh
                olds[i] = st.syntax[fresh].local
            row = _subst_row(st, row, sub)
        var memo = Dict[Int, Int]()
        row = _substitute_all(st, row, olds, bys, memo, signature)
        _settle(st)
        node = st.syntax[row].node
    except e:
        _rollback(st, marks)
        if e.kind == LibErrorKind.SHAPE:
            refused = True
        else:
            failed = True
            cause = _failed(st, e, String("rebuilding the pattern: ", e))
    if failed:
        raise cause.value().copy()
    if refused:
        return False
    return node == target


@fieldwise_init
struct _Found(Copyable):
    var values: List[Tuple[Int, UInt32]]
    var types: List[Tuple[UInt32, UInt32]]


def _assignment_order[type_assignments: Bool](
        d: Session, state: _State, locals: List[UInt32], mut budget: Budget) raises LibError -> List[Int]:
    # Stable bottom-up merges retain each binding's payload. Width doubles to the finite input size (G2).
    var n = len(state.types) if type_assignments else len(state.values)
    _charge(budget, UInt64(n))
    var items = List[Int](capacity=n)
    for i in range(n):
        items.append(i)
    var buffer = List[Int]()
    var width = 1
    while width < n:
        _charge(budget, UInt64(n) * 3)
        buffer.clear()
        var lo = 0
        while lo < n:
            var mid = min(lo + width, n)
            var hi = min(mid + width, n)
            var i = lo
            var j = mid
            for _ in range(lo, hi):
                var left = j == hi
                if not left and i < mid:
                    comptime if type_assignments:
                        left = _order(d, state.types[items[i]][0], state.types[items[j]][0]) <= 0
                    else:
                        left = locals[state.values[items[i]][0]] <= locals[state.values[items[j]][0]]
                if left:
                    buffer.append(items[i])
                    i += 1
                else:
                    buffer.append(items[j])
                    j += 1
            lo = hi
        swap(items, buffer)
        width *= 2
    return items^


def _ordered(d: Session, mut state: _State, locals: List[UInt32], mut budget: Budget) raises LibError -> _Found:
    var order = _assignment_order[False](d, state, locals, budget)
    _charge(budget, UInt64(len(order)))
    var term_values = List[Tuple[Int, Expr]](capacity=len(order))
    for i in order:
        term_values.append(state.values[i])
    state.values = term_values^
    order = _assignment_order[True](d, state, locals, budget)
    _charge(budget, UInt64(len(order)))
    var type_values = List[Tuple[UInt32, UInt32]](capacity=len(order))
    for i in order:
        type_values.append(state.types[i])
    state.types = type_values^
    _charge(budget, UInt64(len(state.values) + len(state.types)))
    var values = List[Tuple[Int, UInt32]]()
    for v in state.values:
        values.append((v[0], v[1].node()))
    return _Found(values^, state.types.copy())


def _found_hash(result: _Found, mut budget: Budget) raises LibError -> UInt64:
    # Length-delimited ordered groups. Hashes only select buckets; equality
    # below always checks every binding (G15), including under weak_hash.
    _charge(budget, UInt64(1 + len(result.values) + len(result.types)))
    var h = UInt64(0xCBF2_9CE4_8422_2325)
    h = (h ^ UInt64(len(result.values))) * 0x100_0000_01B3
    for pair in result.values:
        h = (h ^ UInt64(pair[0])) * 0x100_0000_01B3
        h = (h ^ UInt64(pair[1])) * 0x100_0000_01B3
    h = (h ^ UInt64(len(result.types))) * 0x100_0000_01B3
    for pair in result.types:
        h = (h ^ UInt64(pair[0])) * 0x100_0000_01B3
        h = (h ^ UInt64(pair[1])) * 0x100_0000_01B3
    comptime if get_defined_string["TEST_VARIANT", ""]() == "weak_hash":
        return 0
    return h


def _duplicate(result: _Found, found: List[_Found], heads: Dict[UInt64, Int], next: List[Int], key: UInt64,
               mut budget: Budget) raises LibError -> Bool:
    # Each link leads to an earlier retained match, so the collision walk is
    # finite; charge exact comparisons as well as fingerprint construction.
    var at = heads.get(key, -1)
    while at >= 0:
        _charge(budget)
        ref earlier = found[at]
        at = next[at]
        if len(earlier.values) != len(result.values) or len(earlier.types) != len(result.types):
            continue
        var same = True
        for i in range(len(result.values)):
            _charge(budget)
            if earlier.values[i][0] != result.values[i][0] or earlier.values[i][1] != result.values[i][1]:
                same = False
        for i in range(len(result.types)):
            _charge(budget)
            if earlier.types[i][0] != result.types[i][0] or earlier.types[i][1] != result.types[i][1]:
                same = False
        if same:
            return True
    return False


def match_terms(session: Session, p: Pattern, target: Expr, mut budget: Budget, limit: Int = 1,
                frame: Optional[Frame] = None) raises LibError -> List[Match]:
    """Match pattern `p` against `target`.

    Search uses an explicit depth-first stack and deterministic multiset partitions. Literals are never
    arithmetically split. Each candidate is rebuilt with the session's substitution and compared with the target's
    canonical node. Inputs are the session's terms, canonical as the session builds them; they are not re-certified.

    Args:
        session: Owning session.
        p: Pattern to match.
        target: Target expression.
        budget: Work allowance.
        limit: Maximum matches to return.
        frame: Optional scope frame.

    Returns:
        List of `Match` bindings.

    Raises:
        LibError: `UNSUPPORTED` for a variable in function position, `FORMAT` for a negative limit or duplicate
            variables, `SHAPE` for a variable that is not a session variable or a pattern atom standing for a
            composite term, `WRONG_KERNEL` for another session's handle, `LIMIT` on exhaustion, or `KERNEL` for a
            stale handle or a refused row. Exhaustion never returns a partial result list.
    """
    _same(session._state, p._state)
    _same(session._state, p.term._state)
    _same(session._state, target._state)
    for x in p.variables:
        _same(session._state, x._state)
    if limit < 0:
        raise LibError(LibErrorKind.FORMAT, "A match limit cannot be negative")
    _charge(budget)
    var capture: Optional[DagTheory] = None
    var signature = NONE
    var context = NONE
    var theory = NONE
    if frame:
        session.require_expression_signature(frame.value(), p.term)
        _ = view_at(session, frame.value(), target, budget)
        capture = DagTheory(session, frame.value())
        capture.value()._expr(session, p.term, budget)
        capture.value()._expr(session, target, budget)
        for variable in p.variables:
            session.require_expression_signature(frame.value(), variable)
        signature = capture.value()._signature
        theory = capture.value()._theory
        context = frame.value().context()
    var pnode = p.term.node()
    var tnode = target.node()
    var variables = Dict[UInt32, Int]()
    var locals = List[UInt32]()
    for i in range(len(p.variables)):
        _charge(budget)
        var node = p.variables[i].node()
        var local = session._state[].syntax[p.variables[i]._row].local
        if local == NONE:
            raise LibError(LibErrorKind.SHAPE, "A pattern variable must be a variable of the session")
        if node in variables:
            raise LibError(LibErrorKind.FORMAT, "Duplicate pattern variable")
        variables[node] = i
        locals.append(local)
    _first_order(session, pnode, variables, budget)
    _authored(session, p.term._row, budget)
    var results = List[Match]()
    if limit == 0:
        return results^
    var acu = _acu_declarations(session, budget, theory)
    var acu_memo = Dict[UInt32, Tuple[Bool, Optional[Expr]]]()
    var type_memo = Dict[UInt32, UInt32]()
    var members = Dict[Int, Bool]()
    var opened = Dict[UInt32, Bool]()
    var found = List[_Found]()
    var found_heads = Dict[UInt64, Int]()
    var found_next = List[Int]()
    var states = List[_State]()
    var initial = _State()
    var pframe = _frame_for(session, pnode, budget, frame)
    var tframe = frame.value() if frame else _frame_for(session, tnode, budget)
    if frame:
        pframe = _captured_frame(session, pframe, frame.value(), budget)
    initial.tasks.append(_Task(p.term, target, pframe, tframe))
    states.append(initial^)
    while len(states):
        _charge(budget)
        var state = states.pop()
        var failed = False
        var branched = False
        while len(state.tasks):
            _charge(budget)
            var task = state.tasks.pop()
            if task.partition:
                var ready = False
                while _next_partition(task, budget):
                    _charge(budget)
                    var candidate = _clone(state, budget)
                    if _partition(session, task, candidate, budget, Bool(frame)):
                        _charge(budget, UInt64(len(task.children) + len(task.atoms) + len(task.owners) + len(task.previous_equal)) + 1)
                        state.tasks.append(task.copy())
                        var continuation = _State()
                        swap(state, continuation)
                        states.append(continuation^)
                        states.append(candidate^)
                        ready = True
                        break
                branched = ready
                failed = not ready
                break
            var structural_key = (task.pattern.node(), task.target.node(), task.pframe.context(), task.tframe.context())
            if structural_key in state.structural:
                continue
            var ptype = _type_node(session, task.pattern, type_memo, signature)
            var ttype = _type_node(session, task.target, type_memo, signature)
            if not _match_type(session, ptype, ttype, state.types, state.type_index, members, budget, capture):
                failed = True
                break
            var pn = task.pattern.node()
            var tn = task.target.node()
            var variable = variables.get(pn)
            if variable:
                _charge(budget)
                var existing = state.value_index.get(variable.value())
                if existing:
                    if existing.value().node() != tn:
                        failed = True
                        break
                else:
                    # The value must not mention a variable of a binder the search opened in the target.
                    if _mentions(session, tn, opened, budget):
                        failed = True
                        break
                    state.values.append((variable.value(), task.target))
                    state.value_index[variable.value()] = task.target
                continue
            var left = view_at(session, task.pframe, task.pattern, budget) if frame else dag_view(session, task.pattern, budget)
            var right = view_at(session, task.tframe, task.target, budget) if frame else dag_view(session, task.target, budget)
            if left.kind() == TermView.APPLY:
                ref application = left.apply()
                var function = application[0]
                if dag_view(session, function, budget).kind() == TermView.CONSTANT:
                    function = _instantiate(session, function, state.types, budget, signature)
                    var laws = _acu(session, function, acu, acu_memo, budget, signature, context)
                    if laws[0]:
                        task.partition = True
                        task.function = function
                        task.unit = laws[1]
                        _charge(budget, UInt64(len(application[1])))
                        task.children = application[1].copy()
                        if task.unit and task.unit.value().node() == tn:
                            pass
                        elif right.kind() == TermView.APPLY and right.apply()[0].node() == function.node():
                            _charge(budget, UInt64(len(right.apply()[1])))
                            task.atoms = right.apply()[1].copy()
                        else:
                            task.atoms.append(task.target)
                        _charge(budget, UInt64(len(task.atoms)))
                        task.owners = List[Int](length=len(task.atoms), fill=0)
                        var last = Dict[UInt32, Int]()
                        for i in range(len(task.atoms)):
                            _charge(budget)
                            var node = task.atoms[i].node()
                            task.previous_equal.append(last.get(node, -1))
                            last[node] = i
                        state.tasks.append(task^)
                        continue
            if left.kind() != right.kind():
                failed = True
                break
            # Bindings only extend within a branch. Its pending obligations and this table are cloned together:
            # a repeated structural constraint is already checked or has its descendants queued. ACU partition
            # continuations above are deliberately not entered here. Fresh binder locals cannot occur in old tasks.
            state.structural[structural_key] = True
            if left.kind() == TermView.LOCAL:
                _charge(budget)
                var expected = state.binder_index.get(pn, pn)
                if expected != tn:
                    failed = True
                    break
            elif left.kind() == TermView.LITERAL:
                if pn != tn:
                    failed = True
                    break
            elif left.kind() == TermView.CONSTANT:
                ref a = left.constant()
                ref b = right.constant()
                if not a[0].same_as(b[0]) or len(a[1]) != len(b[1]):
                    failed = True
                    break
                for i in range(len(a[1])):
                    _charge(budget)
                    if not _match_type(session, a[1][i].node(), b[1][i].node(), state.types, state.type_index, members, budget, capture):
                        failed = True
                        break
                if failed:
                    break
            elif left.kind() == TermView.APPLY:
                ref a = left.apply()
                ref b = right.apply()
                if len(a[1]) != len(b[1]):
                    failed = True
                    break
                for i in range(len(a[1]) - 1, -1, -1):
                    _charge(budget)
                    state.tasks.append(_Task(a[1][i], b[1][i], task.pframe, task.tframe))
                state.tasks.append(_Task(a[0], b[0], task.pframe, task.tframe))
            else:
                var a = open_binder_at(session, task.pframe, task.pattern, "_match·p", budget, internal=True) if frame else open_binder(session, task.pframe, task.pattern, "_match·p", budget, internal=True)
                var b = open_binder_at(session, task.tframe, task.target, "_match·t", budget, internal=True) if frame else open_binder(session, task.tframe, task.target, "_match·t", budget, internal=True)
                state.binders.append((a[1].node(), b[1].node()))
                if a[1].node() not in state.binder_index:
                    state.binder_index[a[1].node()] = b[1].node()
                opened[b[1].node()] = True
                state.tasks.append(_Task(a[2], b[2], a[0], b[0]))
                if left.kind() == TermView.LET:
                    var pv = let_value(session, task.pattern, budget)
                    var tv = let_value(session, task.target, budget)
                    state.tasks.append(_Task(pv, tv, task.pframe, task.tframe))
        if failed or branched:
            continue
        if not _rebuilds(session, p, locals, state, tnode, budget, signature, context):
            continue
        var result = _ordered(session, state, locals, budget)
        var key = _found_hash(result, budget)
        if not _duplicate(result, found, found_heads, found_next, key, budget):
            var assignment = List[Tuple[Expr, Expr]]()
            for v in state.values:
                assignment.append((p.variables[v[0]], v[1]))
            var types = List[Tuple[TypeExpr, TypeExpr]]()
            for pair in result.types:
                types.append((_type_handle(session, pair[0]), _type_handle(session, pair[1])))
            found_next.append(found_heads.get(key, -1))
            found_heads[key] = len(found)
            found.append(result^)
            results.append(Match(session._state, assignment^, types^))
            if len(results) == limit:
                return results^
    return results^
