"""Read conversion registrations through their checked session for Store interpretation."""
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_CLASS_RELATION, LITERAL_OPS, NONE, DagView, DeclId, T_DECL, TheoryId
from ._dag_views import DeclInfo, _child_term, _child_type, _listing
from .errors import LibError, LibErrorKind, _charge
from ._ws_state import _begin, _failed
from ._ws_rows import TypeExpr, _settle
from ._ws_handles import Declaration, Expr
from .ws_session import Session


@fieldwise_init
struct AcuBinding(ImplicitlyCopyable):
    """The exact constant instance and optional unit of a checked ACU registration."""
    var operator: Expr
    """The constant at the registered type arguments."""
    var unit: Optional[Expr]
    """The unit when the registration includes a unit law."""


@fieldwise_init
struct LiteralBinding(Movable):
    """The carrier, optional domain/base and operation slots of a checked literal kind."""
    var kind: Declaration
    """The verified registration in its owner."""
    var implementation: UInt8
    """The evaluator selected by this registration."""
    var carrier: TypeExpr
    """The type of the literal values."""
    var base: UInt32
    """Underlying literal-kind declaration, or NONE for a primitive kind."""
    var domain: Optional[Expr]
    """The optional domain predicate."""
    var operations: List[Tuple[Int, Expr]]
    """Each operation code and its declared term in increasing code order."""


def interpretation_members(session: Session, first: UInt32, correspondences_only: Bool,
                           mut work: Budget) raises LibError -> List[DeclInfo]:
    """List declarations from `first` onward in `session` for interpretation validation.

    Args:
        session: Owning session.
        first: Starting declaration index.
        correspondences_only: If True, return only conversion/class-relation declarations.
        work: Work allowance.

    Returns:
        Declaration metadata entries.

    Raises:
        LibError: On exhaustion.
    """
    ref st = session._state[]
    var count: UInt32
    try:
        var view = st.ws[][].verified_view()
        count = view.counts_at(view.top())[T_DECL]
    except e:
        raise LibError(LibErrorKind.KERNEL, String("reading the interpretation endpoint: ", e))
    if first > count:
        raise LibError(LibErrorKind.SHAPE, "the interpretation prefix lies beyond its endpoint")
    _charge(work, UInt64(count - first) + 1)
    try:
        return _listing(st, Int(first), Int(count), work, TheoryId(st.engine.theory), correspondences_only)
    except e:
        raise _failed(st, e, String("listing the interpretation endpoint: ", e))


def relation_endpoints(session: Session, declaration: UInt32, mut work: Budget) raises LibError -> Tuple[UInt32, UInt32]:
    """Read the `(sub, super)` class declaration indices of a class relation.

    Args:
        session: Owning session.
        declaration: Class-relation declaration index.
        work: Work allowance.

    Returns:
        Pair of class declaration indices.

    Raises:
        LibError: On invalid declaration or exhaustion.
    """
    _charge(work, 3)
    ref st = session._state[]
    try:
        var view = st.ws[][].verified_view()
        var id = DeclId(declaration)
        if view.decl_kind(id) == DECL_CLASS_RELATION and view.visible(TheoryId(st.engine.theory), id):
            return (view.decl_operand(id, 0), view.decl_operand(id, 1))
    except e:
        raise _failed(st, e, String("reading the checked class relation: ", e))
    raise LibError(LibErrorKind.SHAPE, "expected a visible class relation")


def _term(d: Session, view: DagView, n: UInt32) raises LibError -> Expr:
    ref st = d._state[]
    return Expr(d._state, st.epoch, _child_term(st, view, n))


def _acu(d: Session, id: DeclId, mut work: Budget) raises LibError -> AcuBinding:
    ref st = d._state[]
    var view = st.ws[][].verified_view()
    var row = view.decl(id)
    if row.kind != DECL_ACU_OPERATOR:
        raise LibError(LibErrorKind.KERNEL, "expected an ACU registration")
    var head = view.head_of(DeclId(view.decl_operand(id, 0)))
    if not head:
        raise LibError(LibErrorKind.KERNEL, "ACU registration has no declared operator head")
    work.charge(UInt64(row.ntargs))
    var types = List[UInt64](capacity=Int(row.ntargs))
    for i in range(Int(row.ntargs)):
        types.append(UInt64(view.instance_type_arg(id, i).index))
    var raw_unit = view.acu_unit(id)
    var unit: Optional[Expr] = None
    if raw_unit != NONE:
        unit = _term(d, view, raw_unit)
    _begin(st)
    var op = UInt32(st.engine.instance(UInt64(head.value().index), Span(types), st.work))
    _settle(st)
    return AcuBinding(_term(d, st.ws[][].verified_view(), op), unit)


def acu_binding(session: Session, id: UInt32, mut work: Budget) raises LibError -> AcuBinding:
    """Read the operator and optional unit of a registered ACU declaration.

    Args:
        session: Owning session.
        id: ACU declaration index.
        work: Work allowance.

    Returns:
        Checked `AcuBinding`.

    Raises:
        LibError: On invalid declaration or exhaustion.
    """
    _charge(work)
    try:
        return _acu(session, DeclId(id), work)
    except e:
        raise _failed(session._state[], e, String("reading the checked ACU binding: ", e))


def _literal(d: Session, id: DeclId) raises LibError -> LiteralBinding:
    ref st = d._state[]
    var view = st.ws[][].verified_view()
    var row = view.literal(id)
    var carrier = TypeExpr(d._state, st.epoch, _child_type(st, view, row.carrier.index))
    var domain: Optional[Expr] = None
    if row.domain != NONE:
        domain = _term(d, view, row.domain)
    var ops = List[Tuple[Int, Expr]]()
    for code in range(LITERAL_OPS):
        var node = view.literal_binding(id, code)
        if node != NONE:
            ops.append((code, _term(d, view, node)))
    return LiteralBinding(Declaration(d._state, st.epoch, id.index), row.implementation,
                             carrier, row.base, domain, ops^)


def literal_binding(session: Session, id: UInt32, mut work: Budget) raises LibError -> LiteralBinding:
    """Read the carrier, domain, and operations of a registered literal kind declaration.

    Args:
        session: Owning session.
        id: Literal-kind declaration index.
        work: Work allowance.

    Returns:
        Checked `LiteralBinding`.

    Raises:
        LibError: On invalid declaration or exhaustion.
    """
    _charge(work, LITERAL_OPS + 1)
    try:
        return _literal(session, DeclId(id))
    except e:
        raise _failed(session._state[], e, String("reading the checked literal binding: ", e))
