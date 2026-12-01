"""Numeric evaluation and atom decisions over a proof-DAG session's terms.

Only the compilation reads terms; the run is `_numeric_run`'s, over the assigned values. A point is its constants
(session constants of type Scalar, not the profile's) paired with exact values; `_dag_numeric_api` adapts the public
`ExactPoint` to them.
"""
from apn_mojo import Rational
from std.collections import Dict
from std.memory import Pointer
from fp.matching import `match` as _match
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Session as _DagSession
from judgment_shell import expr_type_unchecked as _expr_type
from judgment_shell import SyntaxSelector as DagSyntaxSelector, syntax_dag as dag_syntax_dag
from judgment_shell import TermView as DagTermView, view as dag_view
from termbank import Budget, TermId
from ._dag_classical import _charge
from ._dag_catalog import _dag_recognize
from ._dag_guards import (
    _FiniteAtom,
    _GuardAtom,
    _ImAtom,
    _IntegerAtom,
    _LeAtom,
    _LtAtom,
    _NonzeroAtom,
    _OffcutAtom,
    _ReAtom,
    _RealAtom,
    _UnwoundAtom,
    _decode_guard_atom,
)
from ._dag_literal_terms import _rational_literal
from ._dag_proofs import _DagProofs
from ._dag_transfer_parse import _profile_heads, _rational_of
from ._numeric_functions import _pi
from ._numeric_predicates import _and, _compare, _coordinate, _equal, _integral, _not, _offcut, _real
from ._numeric_run import _run
from ._numeric_program import _Op, _Program
from ._numeric_types import ExactValue, GuardDecision, NumericValue
from ._numeric_values import _Number, _integer, _public
from ._op_codes import _OpCode, _Operation, _operation
from ._numeric_precision import _next_precision


struct _DagNumericSelector(DagSyntaxSelector):
    var heads: Dict[UInt32, _Operation]
    var literal_kind: Optional[UInt32]
    var assignments: Dict[UInt32, Int]
    var operations: Dict[UInt32, _Op]

    def __init__(out self, var heads: Dict[UInt32, _Operation], literal_kind: Optional[UInt32],
                 var assignments: Dict[UInt32, Int]):
        self.heads = heads^
        self.literal_kind = literal_kind
        self.assignments = assignments^
        self.operations = Dict[UInt32, _Op]()

    def select(mut self, d: _DagSession, term: DagExpr, mut budget: Budget) raises LibError -> Optional[List[Int]]:
        _charge(budget)
        var operation = _dag_recognize(d, term, self.heads, self.literal_kind, budget)
        var assignment = -1
        if operation.declaration:
            assignment = self.assignments.get(operation.declaration.value(), -1)
        var literal: Optional[Rational] = None
        if operation.code == _OpCode.LITERAL:
            literal = _rational_of(d, term, self.literal_kind.value(), budget)
        var slots = List[Int]()
        for i in range(len(operation.arguments)):
            _charge(budget)
            slots.append(i + 1)
        # The op's node is never read by the run; the session's node fills its `TermId` field.
        self.operations[term.node()] = _Op(operation.code, [], literal, assignment, TermId(term.node(), UInt32(0)))
        return Optional(slots^)


def _constant_declaration(d: _DagSession, constant: DagExpr, mut budget: Budget) raises LibError -> UInt32:
    var v = dag_view(d, constant, budget)
    if v.kind() != DagTermView.CONSTANT or len(v.constant()[1]):
        raise LibError(LibErrorKind.SHAPE, "numeric assignments require monomorphic session constants")
    return v._constant_id()


def _dag_compile(d: _DagSession, mut p: _DagProofs, terms: List[DagExpr],
                 constants: List[DagExpr]) raises LibError -> _Program:
    """The terms' numeric program, the constants their assignment indices."""
    var budget = Budget(UInt64.MAX)
    var tables = _profile_heads(d, p, budget)
    var scalar = p.s.scalar.node()
    var assignments = Dict[UInt32, Int]()
    for i in range(len(constants)):
        var declaration = _constant_declaration(d, constants[i], budget)
        if declaration in tables[1]:
            raise LibError(LibErrorKind.SHAPE, "numeric assignments cannot override profile declarations")
        if declaration in assignments:
            raise LibError(LibErrorKind.SHAPE, "duplicate numeric assignment")
        if _expr_type(d, constants[i]).node() != scalar:
            raise LibError(LibErrorKind.SHAPE, "numeric assignment must have type Scalar")
        assignments[declaration] = i
    # X1 has numeric primitives and exact assignments but no rational literal kind. Only a missing name is
    # optional; a refused lookup, stale cached handle or refused literal still propagates.
    if not p.rationals:
        try:
            p.rationals = d.literal_kind_named("scalar.rationals")
        except e:
            if e.kind != LibErrorKind.NO_MATCH:
                raise e^
    var literal_kind: Optional[UInt32] = None
    if p.rationals:
        _ = _rational_literal(d, p, Rational(0))
        literal_kind = p.rationals.value().declaration()
    var selector = _DagNumericSelector(tables[0].copy(), literal_kind, assignments^)
    # Numeric APIs have no work-budget argument; retain their existing contract.
    var selected = dag_syntax_dag(d, terms, selector, budget, reverse_roots=True)
    if not selected:
        raise LibError(LibErrorKind.SHAPE, "numeric syntax selection unexpectedly declined")
    var graph = selected.take()
    var ops = List[_Op]()
    for row in graph.nodes:
        var found = selector.operations.get(row.term.node())
        if not found:
            raise LibError(LibErrorKind.SHAPE, "numeric graph is missing its selected payload")
        var op = found.value().copy()
        op.args = row.children.copy()
        ops.append(op^)
    return _Program(ops^, graph.roots.copy())


def _precision(precision: Int, maximum: Int) raises LibError:
    if precision < 2 or maximum < precision or maximum > Int.MAX - 64:
        raise LibError(LibErrorKind.SHAPE, "precision must be at least 2 and max_precision at least precision, with "
                       + "room for ball guard bits")



def _scalar_terms(d: _DagSession, p: _DagProofs, terms: List[DagExpr]) raises LibError:
    for term in terms:
        if _expr_type(d, term).node() != p.s.scalar.node():
            raise LibError(LibErrorKind.SHAPE, "numeric operands must have type Scalar")


def _dag_evaluate(d: _DagSession, mut p: _DagProofs, t: DagExpr, constants: List[DagExpr], values: List[ExactValue],
                  precision: Int, max_precision: Int) raises LibError -> NumericValue:
    """`evaluate`: an enclosure of `t` with each constant at its value."""
    _precision(precision, max_precision)
    _scalar_terms(d, p, [t])
    if len(constants) != len(values):
        raise LibError(LibErrorKind.SHAPE, "one value per assigned constant")
    var program = _dag_compile(d, p, [t], constants)
    var bits = precision
    while True:
        var value: NumericValue
        try:
            var result = _run(program, values, bits)
            value = _public(result[0][program.roots[0]], bits)
        except e:
            raise LibError(LibErrorKind.LIMIT, String(e))
        if value.kind != NumericValue.INCONCLUSIVE or bits == max_precision:
            return value^
        bits = _next_precision(bits, max_precision)


@fieldwise_init
struct _TruthCtx[vo: ImmOrigin, ro: ImmOrigin](ImplicitlyCopyable):
    var values: Pointer[List[_Number], Self.vo]
    var roots: Pointer[List[Int], Self.ro]
    var bits: Int


def _truth_coord[vo: ImmOrigin, ro: ImmOrigin](
    ctx: _TruthCtx[vo, ro], relation: UInt8, imag: Bool
) raises -> Int:
    var coordinate = _coordinate(ctx.values[][ctx.roots[][0]], imag, ctx.bits)
    var bound = ctx.values[][ctx.roots[][1]]
    if relation == 2:
        return _equal(coordinate, bound, ctx.bits)
    return _compare(coordinate, bound, relation == 1, ctx.bits)


def _truth_eval[vo: ImmOrigin, ro: ImmOrigin](atom: _GuardAtom, ctx: _TruthCtx[vo, ro]) raises -> Int:
    return _match(
        atom,
        lambda (a: _FiniteAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            -1 if c.values[][c.roots[][0]].kind == 4 else 1 if c.values[][c.roots[][0]].kind == 0 else 0
        ),
        lambda (a: _NonzeroAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            _not(_equal(c.values[][c.roots[][0]], _integer(0, c.bits), c.bits))
        ),
        lambda (a: _RealAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            _real(c.values[][c.roots[][0]])
        ),
        lambda (a: _IntegerAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            _integral(c.values[][c.roots[][0]])
        ),
        lambda (a: _LtAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            _compare(c.values[][c.roots[][0]], c.values[][c.roots[][1]], False, c.bits)
        ),
        lambda (a: _LeAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            _compare(c.values[][c.roots[][0]], c.values[][c.roots[][1]], True, c.bits)
        ),
        lambda (a: _ReAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            _truth_coord(c, a.relation, False)
        ),
        lambda (a: _ImAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            _truth_coord(c, a.relation, True)
        ),
        lambda (a: _OffcutAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            _offcut(_operation(a.cut).code, c.values[][c.roots[][0]], c.bits)
        ),
        lambda (a: _UnwoundAtom, c: _TruthCtx[vo, ro]) raises -> Int: (
            _and(
                _compare(_pi(c.bits, False, Rational(-1)), _coordinate(c.values[][c.roots[][0]], True, c.bits), False, c.bits),
                _compare(_coordinate(c.values[][c.roots[][0]], True, c.bits), _pi(c.bits), True, c.bits),
            )
        ),
        context=ctx,
    )


def _truth(atom: _GuardAtom, values: List[_Number], roots: List[Int], bits: Int) raises -> Int:
    # Exhaustive dispatch over the decoded F-5 guard atom (overview.md).
    var ctx = _TruthCtx(Pointer(to=values), Pointer(to=roots), bits)
    return _truth_eval(atom, ctx)


def _dag_decide(d: _DagSession, mut p: _DagProofs, kind: UInt8, operands: List[DagExpr], relation: UInt8,
                function: Optional[String], constants: List[DagExpr], values: List[ExactValue], precision: Int,
                max_precision: Int) raises LibError -> GuardDecision:
    """`decide`: an F-5 atom (by `ScalarAtom`'s parts, the off-cut function by its cut name) at the point."""
    _precision(precision, max_precision)
    if len(constants) != len(values):
        raise LibError(LibErrorKind.SHAPE, "one value per assigned constant")
    var budget = Budget(UInt64.MAX)
    var atom = _decode_guard_atom(d, p, kind, operands, relation, function, budget)
    var program = _dag_compile(d, p, operands, constants)
    var bits = precision
    while True:
        var truth: Int
        try:
            var result = _run(program, values, bits)
            truth = _truth(atom, result[0], program.roots, bits)
        except e:
            raise LibError(LibErrorKind.LIMIT, String(e))
        if truth >= 0:
            return GuardDecision.HOLDS if truth == 1 else GuardDecision.FAILS
        if bits == max_precision:
            return GuardDecision.UNDECIDED
        bits = _next_precision(bits, max_precision)
