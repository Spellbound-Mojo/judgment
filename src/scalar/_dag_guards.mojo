"""Guard atom propositions over a proof-DAG session (Definition F-5).

The atom is given by its parts (`ScalarAtom`'s tag, operands, relation code and, for an off-cut atom, the function's
cut name, since a session resolves roles by name), and the result is the guard's proposition; `to_guard` is the
public entry. A coordinate bound must be rational or a rational multiple of π, read with `dag_syntax_dag`
(`_coordinate_bound`).
"""
from std.collections import Dict
from std.memory import Pointer
from fp.adt import Cases, Choice, Data, Value
from fp.matching import `match` as _match
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Session as _DagSession
from judgment_shell import expr_type_unchecked as _expr_type
from judgment_shell import SyntaxSelector as DagSyntaxSelector, syntax_dag as dag_syntax_dag
from termbank import Budget
from ._dag_classical import _charge
from ._primitive_tags import _ZERO, _NEG, _FINITE, _REAL, _LT, _LE
from ._dag_catalog import _dag_recognize
from ._dag_literal_terms import _rational_literal
from ._dag_proofs import _DagProofs
from ._dag_transfer_parse import _profile_heads
from ._handles import _cut_names
from ._op_codes import _OpCode, _Operation
from apn_mojo import Rational

comptime _FINITE_ATOM = UInt8(0)
comptime _NONZERO_ATOM = UInt8(1)
comptime _REAL_ATOM = UInt8(2)
comptime _INTEGER_ATOM = UInt8(3)
comptime _LT_ATOM = UInt8(4)
comptime _LE_ATOM = UInt8(5)
comptime _RE_ATOM = UInt8(6)
comptime _IM_ATOM = UInt8(7)
comptime _OFFCUT_ATOM = UInt8(8)
comptime _UNWOUND_ATOM = UInt8(9)
comptime _REL_LT = UInt8(0)
comptime _REL_EQ = UInt8(2)


@fieldwise_init
struct _FiniteAtom(Copyable):
    var x: DagExpr


@fieldwise_init
struct _NonzeroAtom(Copyable):
    var x: DagExpr


@fieldwise_init
struct _RealAtom(Copyable):
    var x: DagExpr


@fieldwise_init
struct _IntegerAtom(Copyable):
    var x: DagExpr


@fieldwise_init
struct _LtAtom(Copyable):
    var lhs: DagExpr
    var rhs: DagExpr


@fieldwise_init
struct _LeAtom(Copyable):
    var lhs: DagExpr
    var rhs: DagExpr


@fieldwise_init
struct _ReAtom(Copyable):
    var x: DagExpr
    var bound: DagExpr
    var relation: UInt8


@fieldwise_init
struct _ImAtom(Copyable):
    var x: DagExpr
    var bound: DagExpr
    var relation: UInt8


@fieldwise_init
struct _OffcutAtom(Copyable):
    var x: DagExpr
    var cut: String


@fieldwise_init
struct _UnwoundAtom(Copyable):
    var x: DagExpr


struct _GuardAtomForm(Data):
    comptime Layer[R: Value] = Cases[
        _FiniteAtom,
        _NonzeroAtom,
        _RealAtom,
        _IntegerAtom,
        _LtAtom,
        _LeAtom,
        _ReAtom,
        _ImAtom,
        _OffcutAtom,
        _UnwoundAtom,
    ]


comptime _GuardAtom = Choice[_GuardAtomForm]


def _decode_guard_atom(
    d: _DagSession,
    mut p: _DagProofs,
    kind: UInt8,
    operands: List[DagExpr],
    relation: UInt8,
    function: Optional[String],
    mut budget: Budget,
) raises LibError -> _GuardAtom:
    # Validate and decode an F-5 atom once into a closed Choice (overview.md).
    var arity = 2 if kind >= _LT_ATOM and kind <= _IM_ATOM else 1
    if kind > _UNWOUND_ATOM or len(operands) != arity:
        raise LibError(LibErrorKind.SHAPE, "invalid scalar atom tag or arity")
    if kind == _OFFCUT_ATOM and not function:
        raise LibError(LibErrorKind.SHAPE, "OFFCUT requires a function declaration")
    if kind != _OFFCUT_ATOM and function:
        raise LibError(LibErrorKind.SHAPE, "only OFFCUT accepts a function declaration")
    if (kind == _RE_ATOM or kind == _IM_ATOM) and relation > 2:
        raise LibError(LibErrorKind.SHAPE, "coordinate relation must be LT, LE, or EQ")
    var scalar = p.s.scalar.node()
    for operand in operands:
        _charge(budget)
        if _expr_type(d, operand).node() != scalar:
            raise LibError(LibErrorKind.SHAPE, "guard operands must have type Scalar")
    var x = operands[0]
    if kind == _FINITE_ATOM:
        return _GuardAtom(_FiniteAtom(x))
    if kind == _NONZERO_ATOM:
        return _GuardAtom(_NonzeroAtom(x))
    if kind == _REAL_ATOM:
        return _GuardAtom(_RealAtom(x))
    if kind == _INTEGER_ATOM:
        return _GuardAtom(_IntegerAtom(x))
    if kind == _LT_ATOM:
        return _GuardAtom(_LtAtom(x, operands[1]))
    if kind == _LE_ATOM:
        return _GuardAtom(_LeAtom(x, operands[1]))
    if kind == _RE_ATOM or kind == _IM_ATOM:
        var bound = operands[1]
        if not _coordinate_bound(d, p, bound, budget):
            raise LibError(LibErrorKind.SHAPE, "coordinate bound must be rational or a rational multiple of pi")
        if kind == _RE_ATOM:
            return _GuardAtom(_ReAtom(x, bound, relation))
        return _GuardAtom(_ImAtom(x, bound, relation))
    if kind == _OFFCUT_ATOM:
        var name = function.value()
        if name not in _cut_names() or String("offcut_", name) not in p.profile.roles:
            raise LibError(LibErrorKind.UNSUPPORTED, "function has no F-1 branch-cut predicate")
        return _GuardAtom(_OffcutAtom(x, name^))
    return _GuardAtom(_UnwoundAtom(x))


struct _CoordinateSelector(DagSyntaxSelector):
    var heads: Dict[UInt32, _Operation]
    var literal_kind: UInt32
    var names: Dict[UInt32, _OpCode]

    def __init__(out self, var heads: Dict[UInt32, _Operation], literal_kind: UInt32):
        self.heads = heads^
        self.literal_kind = literal_kind
        self.names = Dict[UInt32, _OpCode]()

    def select(mut self, d: _DagSession, term: DagExpr, mut budget: Budget) raises LibError -> Optional[List[Int]]:
        var operation = _dag_recognize(d, term, self.heads, Optional(self.literal_kind), budget)
        var code = operation.code
        var allowed: List[_OpCode] = [_OpCode.LITERAL, _OpCode.ZERO, _OpCode.ONE, _OpCode.PI, _OpCode.TIMES,
                                       _OpCode.NEG]
        if code not in allowed:
            return None
        self.names[term.node()] = code
        var slots = List[Int]()
        for i in range(len(operation.arguments)):
            _charge(budget)
            slots.append(i + 1)
        return Optional(slots^)


def _coordinate_bound(d: _DagSession, mut p: _DagProofs, bound: DagExpr, mut budget: Budget) raises LibError -> Bool:
    # A literal, zero, one, π, a product or a negation of them, with π at most once along any path.
    _ = _rational_literal(d, p, Rational(0))
    var tables = _profile_heads(d, p, budget)
    var selector = _CoordinateSelector(tables[0].copy(), p.rationals.value().declaration())
    var selected = dag_syntax_dag(d, [bound], selector, budget)
    if not selected:
        return False
    var graph = selected.take()
    var counts = List[Int]()
    for node in graph.nodes:
        _charge(budget)
        var op = selector.names.get(node.term.node())
        var count = 1 if op and op.value() == _OpCode.PI else 0
        for child in node.children:
            _charge(budget)
            count = min(2, count + counts[child])
        counts.append(count)
    return counts[graph.roots[0]] <= 1


@fieldwise_init
struct _GuardEmitCtx[do: ImmOrigin, po: ImmOrigin](ImplicitlyCopyable):
    var d: Pointer[_DagSession, Self.do]
    var p: Pointer[_DagProofs, Self.po]


def _emit_coord[do: ImmOrigin, po: ImmOrigin](
    ctx: _GuardEmitCtx[do, po], x: DagExpr, bound: DagExpr, relation: UInt8, imag: Bool
) raises LibError -> DagExpr:
    var s = ctx.p[].s.copy()
    var coordinate = ctx.d[].import_symbol(ctx.p[].profile.name("im" if imag else "re"))(x)
    if relation != _REL_EQ:
        return s.op(_LT if relation == _REL_LT else _LE, [coordinate, bound])
    return s.eq(coordinate, bound)


def _emit_guard_atom[do: ImmOrigin, po: ImmOrigin](
    atom: _GuardAtom, ctx: _GuardEmitCtx[do, po]
) raises LibError -> DagExpr:
    return _match(
        atom,
        lambda (a: _FiniteAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: c.p[].s.copy().op(_FINITE, [a.x]),
        lambda (a: _NonzeroAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: c.p[].s.copy().not_(c.p[].s.copy().eq(a.x, c.p[].s.copy().op(_ZERO, []))),
        lambda (a: _RealAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: c.p[].s.copy().op(_REAL, [a.x]),
        lambda (a: _IntegerAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: c.d[].import_symbol(c.p[].profile.name("integer"))(a.x),
        lambda (a: _LtAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: c.p[].s.copy().op(_LT, [a.lhs, a.rhs]),
        lambda (a: _LeAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: c.p[].s.copy().op(_LE, [a.lhs, a.rhs]),
        lambda (a: _ReAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: _emit_coord(c, a.x, a.bound, a.relation, False),
        lambda (a: _ImAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: _emit_coord(c, a.x, a.bound, a.relation, True),
        lambda (a: _OffcutAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: c.d[].import_symbol(c.p[].profile.name(String("offcut_", a.cut)))(a.x),
        lambda (a: _UnwoundAtom, c: _GuardEmitCtx[do, po]) raises LibError -> DagExpr: (
            c.p[].s.copy().op(_LT, [c.p[].s.copy().op(_NEG, [c.d[].import_symbol(c.p[].profile.name("pi"))]), c.d[].import_symbol(c.p[].profile.name("im"))(a.x)])
            & c.p[].s.copy().op(_LE, [c.d[].import_symbol(c.p[].profile.name("im"))(a.x), c.d[].import_symbol(c.p[].profile.name("pi"))])
        ),
        context=ctx,
    )


def _dag_to_guard(d: _DagSession, mut p: _DagProofs, kind: UInt8, operands: List[DagExpr], relation: UInt8,
                  function: Optional[String], mut budget: Budget) raises LibError -> DagExpr:
    """`to_guard`: the F-5 atom's proposition over Scalar operands of the session."""
    _charge(budget)
    var atom = _decode_guard_atom(d, p, kind, operands, relation, function, budget)
    var ctx = _GuardEmitCtx(Pointer(to=d), Pointer(to=p))
    return _emit_guard_atom(atom, ctx)
