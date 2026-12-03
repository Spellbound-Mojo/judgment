"""Checked session queries needed by cross-session syntax transport.

Storage identity is authenticated here, inside judgment_shell. Store receives only
the extent of an authenticated common prefix and checked session handles.
"""
from std.memory import ArcPointer, Pointer
from termbank import Budget
from termbank.dag import T_DECL, DECL_LITERAL_KIND, CtxId, DeclId, HeadId, NodeId
from judgment_core import LiteralValue
from ._dag_theory import DagTheory
from .errors import LibError, LibErrorKind, _charge, _kernel_error
from ._ws_snapshots import Snapshot, _SnapshotStore
from ._ws_state import _alive, _begin, _rollback, _mark, _start, _undone, _failed
from ._ws_rows import TypeExpr, _payload_local, _atom_row, _pool, _same, _settle
from ._ws_transactions import Transaction
from ._ws_handles import Declaration, Expr, Frame, TypeConstructor, _FRAME_FIX, dag_lambda, _own
from .ws_session import Session
from ._dag_equalities import expr_type_unchecked
from ._dag_views import TermView, K_LOCAL, K_TYPE_CONSTRUCTOR, LOCAL_FLAG, _child_term, _child_type, _discard_view_children, dag_view


def shared_base(source: Session, target: Session, base: Snapshot, mut budget: Budget) raises LibError -> UInt32:
    """Verify `source` and `target` both descend from `base` and return `base`'s declaration count.

    Both retained snapshots must belong to the same storage as `base` and
    include its immutable prefix. Coincident positions in unrelated banks do
    not identify declarations. A stale or foreign handle is refused; this query publishes no rows.

    Args:
        source: Source session.
        target: Target session.
        base: Common immutable snapshot.
        budget: Work allowance.

    Returns:
        Declaration count of `base`.

    Raises:
        LibError: On unrelated snapshots or exhaustion.
    """
    _charge(budget, 1)
    _alive(source._state[])
    _alive(target._state[])
    if not source._state[].source or not target._state[].source:
        raise LibError(LibErrorKind.SHAPE, "interpretation sessions must open over snapshots")
    ref left = source._state[].source.value()
    ref right = target._state[].source.value()
    if Pointer(to=left._store[]) != Pointer(to=base._store[]) or Pointer(to=right._store[]) != Pointer(to=base._store[]):
        raise LibError(LibErrorKind.WRONG_KERNEL, "interpretation base belongs to unrelated storage")
    if base._view.view.top() > source._state[].snapshot_seq or base._view.view.top() > target._state[].snapshot_seq:
        raise LibError(LibErrorKind.SHAPE, "interpretation base is not included by both session snapshots")
    try:
        return base._view.view.counts_at(base._view.view.top())[T_DECL]
    except error:
        raise _kernel_error("reading interpretation base: ", error)


def expr_type(session: Session, expression: Expr, mut budget: Budget) raises LibError -> TypeExpr:
    """Read the checked type of `expression` in `session`.

    The typing operation uses the session's work allowance, in addition to this
    caller's query charge. Foreign or stale handles are refused before typing.

    Args:
        session: Owning session.
        expression: Checked expression.
        budget: Work allowance.

    Returns:
        Checked type expression.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    _same(session._state, expression._state)
    _ = expression.node()
    _charge(budget, 1)
    return expr_type_unchecked(session, expression)


def require_closed(session: Session, expression: Expr, mut budget: Budget) raises LibError:
    """Refuse `expression` if it contains any free local variable.

    Verified node flags propagate free-local occurrence through the DAG; bound
    de Bruijn variables are distinct. Reflexivity is not a closure check because
    canonical equality can erase its operands to True.

    Args:
        session: Owning session.
        expression: Expression to check.
        budget: Work allowance.

    Raises:
        LibError: `SHAPE` if open, or exhaustion.
    """
    _charge(budget, 1)
    _same(session._state, expression._state)
    var node = expression.node()
    var open_: Bool
    try:
        open_ = session._state[].ws[][].view().node(NodeId(node)).flags & LOCAL_FLAG != 0
    except error:
        raise _kernel_error("checking interpretation closure: ", error)
    if open_:
        raise LibError(LibErrorKind.SHAPE, "interpretation requires a closed term: image contains a free local")


def require_scope(session: Session, frame: Frame, expression: Expr, mut budget: Budget) raises LibError:
    """Verify every free local of `expression` lies on `frame`'s ancestor chain.

    Both allowances pay for every admitted node/edge before allocation or reads,
    including closed siblings and duplicates. Names never establish local identity.

    Args:
        session: Owning session.
        frame: Scope frame.
        expression: Expression to check.
        budget: Work allowance.

    Raises:
        LibError: `SHAPE` if out of scope, or exhaustion.
    """
    _charge(budget, 1)
    session.require_expression_signature(frame, expression)
    _same(session._state, expression._state)
    var node = expression.node()
    var held: Bool
    try:
        held = _scope_holds(session, node, frame._context, budget)
    except error:
        raise _failed(session._state[], error, String("checking interpretation frame: ", error))
    if not held:
        raise LibError(LibErrorKind.SHAPE, "interpretation term has a local outside its supplied frame")


def _declaration_count(session: Session) raises LibError -> UInt32:
    try:
        var view = session._state[].ws[][].verified_view()
        return view.counts_at(view.top())[T_DECL]
    except error:
        raise _kernel_error("reading prepared interpretation signature: ", error)


struct InterpretationScope(ImplicitlyCopyable):
    """Checked lease on two innermost transactions and fixed signatures for interpretations."""
    var _source: Transaction
    var _target: Transaction
    var _store: ArcPointer[_SnapshotStore]
    var _base_top: UInt64
    var _source_decls: UInt32
    var _target_decls: UInt32
    var _source_truncations: Int
    var _target_truncations: Int

    def __init__(out self, source: Session, target: Session, base: Snapshot,
                 mut budget: Budget) raises LibError:
        """Capture the live owning scopes of `source` and `target` over `base`.

        Args:
            source: Source session.
            target: Target session.
            base: Common immutable snapshot.
            budget: Work allowance.

        Raises:
            LibError: On missing transactions, unrelated bases, or exhaustion.
        """
        _ = shared_base(source, target, base, budget)
        if not len(source._state[].scopes) or not len(target._state[].scopes):
            raise LibError(LibErrorKind.SHAPE, "prepared interpretation requires active transactions at both endpoints")
        self._source = Transaction(source._state, source._state[].scopes[len(source._state[].scopes) - 1].open_epoch)
        self._target = Transaction(target._state, target._state[].scopes[len(target._state[].scopes) - 1].open_epoch)
        self._store = base._store.copy()
        self._base_top = base._view.view.top()
        self._source_decls = _declaration_count(source)
        self._target_decls = _declaration_count(target)
        self._source_truncations = len(source._state[].truncations)
        self._target_truncations = len(target._state[].truncations)

    def check(self, source: Session, target: Session, base: Snapshot, mut budget: Budget) raises LibError:
        """Verify that both endpoints, base, and transactions remain unchanged.

        Args:
            source: Source session.
            target: Target session.
            base: Common immutable snapshot.
            budget: Work allowance.

        Raises:
            LibError: On stale/rolled-back scopes, changed signatures, or exhaustion.
        """
        _charge(budget, 1)
        _same(self._source._state, source._state)
        _same(self._target._state, target._state)
        _alive(source._state[])
        _alive(target._state[])
        self._source._innermost()
        self._target._innermost()
        if Pointer(to=self._store[]) != Pointer(to=base._store[]) or self._base_top != base._view.view.top():
            raise LibError(LibErrorKind.WRONG_KERNEL, "prepared interpretation belongs to another common base")
        if self._source_decls != _declaration_count(source) or self._target_decls != _declaration_count(target):
            raise LibError(LibErrorKind.SHAPE, "prepared interpretation signature has changed")
        if self._source_truncations != len(source._state[].truncations) or self._target_truncations != len(target._state[].truncations):
            raise LibError(LibErrorKind.SHAPE, "prepared interpretation rows were rolled back")


def scoped_expression(session: Session, expression: Expr, mut budget: Budget) raises LibError -> Expr:
    """Re-issue `expression` in the current transaction of `session`.

    Args:
        session: Owning session.
        expression: Live expression.
        budget: Work allowance.

    Returns:
        Expression handle valid in the current transaction.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    _charge(budget, 1)
    _same(session._state, expression._state)
    _ = expression.node()
    if not len(session._state[].scopes):
        raise LibError(LibErrorKind.SHAPE, "a prepared result needs its owning transaction")
    return Expr(session._state, session._state[].epoch, expression._row)


def scoped_type(session: Session, kind: TypeExpr, mut budget: Budget) raises LibError -> TypeExpr:
    """Re-issue `kind` in the current transaction of `session`.

    Args:
        session: Owning session.
        kind: Live type expression.
        budget: Work allowance.

    Returns:
        Type handle valid in the current transaction.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    _charge(budget, 1)
    _same(session._state, kind._state)
    _ = kind.node()
    if not len(session._state[].scopes):
        raise LibError(LibErrorKind.SHAPE, "a prepared result needs its owning transaction")
    return TypeExpr(session._state, session._state[].epoch, kind._row)


def _scope_holds(session: Session, node: UInt32, frame: UInt32, mut budget: Budget) raises LibError -> Bool:
    ref st = session._state[]
    budget.charge(1)
    st.budget.charge(1)
    var view = st.ws[][].verified_view()
    var depth = view.context(CtxId(frame)).depth
    var seen = Dict[UInt32, Bool]()
    var pending: List[UInt32] = [node]
    while len(pending):
        var current = pending.pop()
        if current in seen:
            continue
        seen[current] = True
        var row = view.node(NodeId(current))
        if row.flags & LOCAL_FLAG == 0:
            continue
        if view.head_class(row.head) == K_LOCAL:
            var local = _payload_local(view, row.payload)
            if not local:
                return False
            var fixed = view.local_frame(local.value())
            if not fixed:
                return False
            var local_depth = view.context(fixed.value()).depth
            if local_depth > depth or view.ancestor_at(CtxId(frame), local_depth).index != fixed.value().index:
                return False
            continue
        budget.charge(UInt64(row.arity))
        st.budget.charge(UInt64(row.arity))
        for i in range(Int(row.arity)):
            pending.append(view.child(NodeId(current), i).index)
    return True


def type_constructor_identity(session: Session, constructor: TypeConstructor,
                              mut budget: Budget) raises LibError -> UInt32:
    """Read the declaration index of `constructor` in `session`.

    Args:
        session: Owning session.
        constructor: Checked type constructor.
        budget: Work allowance.

    Returns:
        Declaration index.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    _charge(budget, 1)
    _alive(session._state[])
    _own(session._state, constructor)
    return constructor._decl


def rebuild_type(session: Session, template: TypeExpr, arguments: List[TypeExpr],
                 mut budget: Budget) raises LibError -> TypeExpr:
    """Instantiate a type `template`'s type variables in order with `arguments`.

    Names play no part, so a shadowing declaration cannot change its identity.
    The engine checks arity, constructs the type, and settles before publication.

    Args:
        session: Owning session.
        template: Type template.
        arguments: Replacement type arguments.
        budget: Work allowance.

    Returns:
        Instantiated type expression.

    Raises:
        LibError: On arity mismatch or exhaustion.
    """
    _charge(budget, UInt64(len(arguments)) + 1)
    _same(session._state, template._state)
    var node = template.node()
    var args = List[UInt64](capacity=len(arguments))
    for argument in arguments:
        _same(session._state, argument._state)
        args.append(UInt64(argument.node()))
    ref st = session._state[]
    var marks = _start(st)
    try:
        return _rebuild_type(session, node, args)
    except error:
        raise _undone(st, marks, error, String("rebuilding interpretation type: ", error))


def _rebuild_type(session: Session, node: UInt32, args: List[UInt64]) raises LibError -> TypeExpr:
    ref st = session._state[]
    var view = st.ws[][].view()
    var head = view.node(NodeId(node)).head
    if view.head_class(head) != K_TYPE_CONSTRUCTOR:
        raise LibError(LibErrorKind.KERNEL, "a type constructor template is required")
    var made = UInt32(st.engine.type_application(UInt64(head.index), Span(args), st.work))
    _settle(st)
    return TypeExpr(session._state, st.epoch, _child_type(st, st.ws[][].view(), made))


def same_session(source: Session, target: Session) raises LibError -> Bool:
    """Report whether `source` and `target` refer to the same underlying live session.

    Args:
        source: First session.
        target: Second session.

    Returns:
        True if both wrap the same session state.

    Raises:
        LibError: On closed session.
    """
    _alive(source._state[])
    _alive(target._state[])
    return Pointer(to=source._state[]) == Pointer(to=target._state[])


def constant_key(session: Session, constant: Expr, mut budget: Budget) raises LibError -> UInt64:
    """Compute a unique key for a constant expression's declaration and head.

    Args:
        session: Owning session.
        constant: Constant expression.
        budget: Work allowance.

    Returns:
        Canonical constant key.

    Raises:
        LibError: On non-constant or exhaustion.
    """
    var inspected = dag_view(session, constant, budget)
    if inspected.kind() != TermView.CONSTANT:
        raise LibError(LibErrorKind.SHAPE, "an interpretation image must name a constant instance")
    var node = constant.node()
    try:
        var view = session._state[].ws[][].view()
        var head = view.head(view.node(NodeId(node)).head)
        return (UInt64(head.decl) << 16) | UInt64(head.part)
    except error:
        raise _kernel_error("reading interpretation constant: ", error)


def rebuild_constant(source: Session, target: Session, base: Snapshot, constant: Expr,
                     arguments: List[TypeExpr], mut budget: Budget,
                     frame: Optional[Frame] = None) raises LibError -> Expr:
    """Rebuild a shared-base constant from `source` in `target` at translated `arguments`.

    A shared head includes its declaration part. Names and coincident foreign
    positions never choose the target constant.

    Args:
        source: Source session.
        target: Target session.
        base: Common immutable snapshot.
        constant: Base constant in `source`.
        arguments: Translated type arguments in `target`.
        budget: Work allowance.
        frame: Optional target frame.

    Returns:
        Rebuilt constant expression in `target`.

    Raises:
        LibError: On non-base constant or exhaustion.
    """
    if frame:
        # Structural constant instantiation does not normalize at the ambient signature.
        var capture = DagTheory(target, frame.value())
        if same_session(source, target):
            target.require_expression_signature(frame.value(), constant)
        ref st = target._state[]
        var marks = _mark(st)
        var types = len(st.types)
        var terms = len(st.syntax)
        try:
            var made = rebuild_constant(source, target, base, constant, arguments, budget)
            return _constructed_at(target, capture, made, budget)
        except error:
            _rollback(st, marks)
            _discard_view_children(st, types, terms)
            raise error^
    var key = constant_key(source, constant, budget)
    if not same_session(source, target):
        var limit = shared_base(source, target, base, budget)
        if UInt32(key >> 16) >= limit:
            raise LibError(LibErrorKind.NO_MATCH, "constant is outside the authenticated common base")
    _charge(budget, UInt64(len(arguments)))
    var args = List[UInt64](capacity=len(arguments))
    for argument in arguments:
        _same(target._state, argument._state)
        args.append(UInt64(argument.node()))
    ref st = target._state[]
    var marks = _start(st)
    try:
        return _rebuild_constant(source, target, constant, args)
    except error:
        raise _undone(st, marks, error, String("rebuilding interpretation constant: ", error))


def _rebuild_constant(source: Session, target: Session, constant: Expr,
                      args: List[UInt64]) raises LibError -> Expr:
    var source_view = source._state[].ws[][].view()
    var head = source_view.node(NodeId(constant.node())).head.index
    ref st = target._state[]
    var made = UInt32(st.engine.instance(UInt64(head), Span(args), st.work))
    _settle(st)
    return Expr(target._state, st.epoch, _child_term(st, st.ws[][].view(), made))


def _constructed_at(session: Session, capture: DagTheory, made: Expr, mut budget: Budget) raises LibError -> Expr:
    # Only for a newly built structural node: certify it in the capture before issuing its receipt.
    capture._check(session)
    var node = made.node()
    capture._node(node, budget)
    ref st = session._state[]
    var row: Int
    try:
        row = _child_term(st, st.ws[][].verified_view(), node, budget, capture._signature)
    except error:
        raise _failed(st, error, String("reading captured construction: ", error))
    return Expr(session._state, st.epoch, row)


def literal_at(session: Session, frame: Frame, kind: Declaration, value: LiteralValue,
               mut budget: Budget) raises LibError -> Expr:
    """Construct a literal of `kind` with `value` at `frame`'s signature.

    Args:
        session: Owning session.
        frame: Target frame.
        kind: Registered literal kind declaration.
        value: Literal value.
        budget: Work allowance.

    Returns:
        Checked literal expression.

    Raises:
        LibError: Invalid kind, owner, lifetime, visibility, encoding or budget; failure is atomic.
    """
    _own(session._state, kind)
    var capture = DagTheory(session, frame)
    capture._declaration(kind._decl, budget)
    ref st = session._state[]
    var marks = _mark(st)
    var types = len(st.types)
    var terms = len(st.syntax)
    try:
        # literal() writes the canonical encoding or its fixed 0/1 binding, without normalizing a spine.
        var made = session.literal(kind, value)
        return _constructed_at(session, capture, made, budget)
    except error:
        _rollback(st, marks)
        _discard_view_children(st, types, terms)
        raise error^


def transport_fix(session: Session, frame: Frame, kind: TypeExpr,
                  mut budget: Budget) raises LibError -> Tuple[Frame, Expr]:
    """Open a new transport fix frame of type `kind` under `frame`: each call fixes a new local (reserved name `·port·k`).

    Args:
        session: Owning session.
        frame: Parent frame.
        kind: Variable type.
        budget: Work allowance.

    Returns:
        `(child_frame, local_expr)`.

    Raises:
        LibError: On invalid handles or exhaustion.
    """
    _charge(budget, 1)
    var signature = session._site_signature(frame)
    _same(session._state, kind._state)
    _ = kind.node()
    ref st = session._state[]
    var marks = _start(st)
    try:
        # The local's name is reserved and counted (D10): a transport binder never meets a session variable's binding
        # site, and each call fixes a new one.
        st.ports += 1
        var fx = st.engine.nd_fix(frame._context, _pool(st, String("·port·", st.ports)), UInt64(kind.node()), st.work)
        var node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
        _settle(st)
        var row = _atom_row(st, node, String("x"), kind._row, fx[0], signature=signature)
        return (Frame(session._state, st.epoch, fx[1], _FRAME_FIX, row, True, frame._local),
                Expr(session._state, st.epoch, row))
    except error:
        raise _undone(st, marks, error, String("fixing interpretation binder: ", error))


def let_(session: Session, variable: Expr, value: Expr, body: Expr, mut budget: Budget,
         frame: Optional[Frame] = None) raises LibError -> Expr:
    """Build a let-expression `let variable = value in body`.

    The abstraction supplies the capture-free de Bruijn body; the let row is
    settled by the checker before the enclosing transaction retains it.

    Args:
        session: Owning session.
        variable: Bound variable.
        value: Bound value.
        body: Let body.
        budget: Work allowance.
        frame: Optional frame.

    Returns:
        Checked let expression.

    Raises:
        LibError: On type mismatch or exhaustion.
    """
    _charge(budget, 1)
    _same(session._state, variable._state)
    _same(session._state, value._state)
    _same(session._state, body._state)
    _ = variable.node()
    _ = value.node()
    _ = body.node()
    if frame:
        session.require_expression_signature(frame.value(), variable)
        session.require_expression_signature(frame.value(), value)
        session.require_expression_signature(frame.value(), body)
    var scope = session.transaction()
    try:
        if expr_type(session, variable, budget).node() != expr_type(session, value, budget).node():
            raise LibError(LibErrorKind.SHAPE, "let value has the wrong binder type")
        var lambda_ = session.lambda_at(frame.value(), variable, body) if frame else dag_lambda(variable, body)
        var result = _make_let_checked(session, lambda_, value)
        if frame:
            result = _constructed_at(session, DagTheory(session, frame.value()), result, budget)
        var retained = scope.commit(exprs=[result])
        return retained._exprs[0]
    except error:
        try:
            scope.discard()
        except:
            pass
        raise error^


def _make_let_checked(session: Session, lambda_: Expr, value: Expr) raises LibError -> Expr:
    try:
        return _make_let(session, lambda_, value)
    except error:
        raise _failed(session._state[], error, String("building interpretation let: ", error))


def _make_let(session: Session, lambda_: Expr, value: Expr) raises LibError -> Expr:
    ref st = session._state[]
    _begin(st)
    var view = st.ws[][].view()
    var node = NodeId(lambda_.node())
    var children: List[NodeId] = [view.child(node, 0), NodeId(value.node()), view.child(node, 1)]
    var made = st.engine.w[].intern_node(HeadId(view.core().let_), 0, Span(children), st.work)
    _settle(st)
    return Expr(session._state, st.epoch, _child_term(st, st.ws[][].view(), made.index))


def literal_identity(session: Session, kind: Declaration, mut budget: Budget) raises LibError -> UInt32:
    """Read the declaration index of a literal kind handle in `session`.

    Args:
        session: Owning session.
        kind: Literal kind declaration handle.
        budget: Work allowance.

    Returns:
        Declaration index.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    _charge(budget, 1)
    _own(session._state, kind)
    var literal: Bool
    try:
        literal = session._state[].ws[][].view().decl_kind(DeclId(kind._decl)) == DECL_LITERAL_KIND
    except error:
        raise _kernel_error("reading literal correspondence: ", error)
    if not literal:
        raise LibError(LibErrorKind.SHAPE, "literal correspondence must name a literal kind")
    return kind._decl


def base_literal_kind(source: Session, target: Session, base: Snapshot, literal: Expr,
                      mut budget: Budget) raises LibError -> Declaration:
    """Resolve the shared-base literal kind declaration in `target` for a literal from `source`.

    Args:
        source: Source session.
        target: Target session.
        base: Common immutable snapshot.
        literal: Literal expression in `source`.
        budget: Work allowance.

    Returns:
        Target literal kind declaration handle.

    Raises:
        LibError: On non-base literal or exhaustion.
    """
    var limit = shared_base(source, target, base, budget)
    var inspected = dag_view(source, literal, budget)
    if inspected.kind() != TermView.LITERAL:
        raise LibError(LibErrorKind.SHAPE, "an interpretation literal is required")
    var declaration = inspected._literal_id()
    if declaration >= limit:
        raise LibError(LibErrorKind.UNSUPPORTED, String("literal kind ", declaration,
            " needs an established target binding correspondence"))
    var result = Declaration(target._state, 0, declaration)
    _ = literal_identity(target, result, budget)
    return result
