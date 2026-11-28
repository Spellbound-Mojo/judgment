"""Numeric evaluation and atom decisions over a proof-DAG session's terms.

Only the compilation reads terms; the run is `_numeric_run`'s, over the assigned values. A point is its constants
(session constants of type Scalar, not the profile's) paired with exact values; `_dag_numeric_api` adapts the public
`ExactPoint` to them.
"""
from apn_mojo import Rational
from std.collections import Dict
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Session as _DagSession
from judgment_shell import expr_type_unchecked as _expr_type
from judgment_shell import SyntaxSelector as DagSyntaxSelector, syntax_dag as dag_syntax_dag
from judgment_shell import TermView as DagTermView, view as dag_view
from termbank import Budget, TermId
from ._dag_classical import _charge
from ._dag_catalog import _dag_recognize
from ._dag_guards import _coordinate_bound
from ._dag_literal_terms import _rational_literal
from ._dag_proofs import _DagProofs
from ._dag_transfer_parse import _profile_heads, _rational_of
from ._handles import _cut_names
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


def _truth(kind: UInt8, relation: UInt8, cut: String, values: List[_Number], roots: List[Int],
           bits: Int) raises -> Int:
    # `_atom`'s cases, by `ScalarAtom`'s tag.
    var first = values[roots[0]]
    if kind == 0:
        return -1 if first.kind == 4 else 1 if first.kind == 0 else 0
    if kind == 1:
        return _not(_equal(first, _integer(0, bits), bits))
    if kind == 2:
        return _real(first)
    if kind == 3:
        return _integral(first)
    if kind == 4 or kind == 5:
        return _compare(first, values[roots[1]], kind == 5, bits)
    if kind == 6 or kind == 7:
        var coordinate = _coordinate(first, kind == 7, bits)
        var bound = values[roots[1]]
        if relation == 2:
            return _equal(coordinate, bound, bits)
        return _compare(coordinate, bound, relation == 1, bits)
    if kind == 8:
        return _offcut(_operation(cut).code, first, bits)
    var im = _coordinate(first, True, bits)
    return _and(_compare(_pi(bits, False, Rational(-1)), im, False, bits), _compare(im, _pi(bits), True, bits))


def _dag_decide(d: _DagSession, mut p: _DagProofs, kind: UInt8, operands: List[DagExpr], relation: UInt8,
                function: Optional[String], constants: List[DagExpr], values: List[ExactValue], precision: Int,
                max_precision: Int) raises LibError -> GuardDecision:
    """`decide`: an F-5 atom (by `ScalarAtom`'s parts, the off-cut function by its cut name) at the point."""
    _precision(precision, max_precision)
    var arity = 2 if kind >= 4 and kind <= 7 else 1
    if kind > 9 or len(operands) != arity:
        raise LibError(LibErrorKind.SHAPE, "invalid scalar atom tag or arity")
    if (kind == 8) != Bool(function):
        raise LibError(LibErrorKind.SHAPE, "only OFFCUT requires a function declaration")
    if (kind == 6 or kind == 7) and relation > 2:
        raise LibError(LibErrorKind.SHAPE, "invalid coordinate relation")
    _scalar_terms(d, p, operands)
    if len(constants) != len(values):
        raise LibError(LibErrorKind.SHAPE, "one value per assigned constant")
    var program = _dag_compile(d, p, operands, constants)
    var cut = String()
    if kind == 8:
        cut = function.value()
        if cut not in _cut_names() or String("offcut_", cut) not in p.profile.roles:
            raise LibError(LibErrorKind.UNSUPPORTED, "function has no F-1 branch-cut predicate")
    if kind == 6 or kind == 7:
        var budget = Budget(UInt64.MAX)
        if not _coordinate_bound(d, p, operands[1], budget):
            raise LibError(LibErrorKind.SHAPE, "coordinate bound must be rational or a rational multiple of pi")
    var bits = precision
    while True:
        var truth: Int
        try:
            var result = _run(program, values, bits)
            truth = _truth(kind, relation, cut, result[0], program.roots, bits)
        except e:
            raise LibError(LibErrorKind.LIMIT, String(e))
        if truth >= 0:
            return GuardDecision.HOLDS if truth == 1 else GuardDecision.FAILS
        if bits == max_precision:
            return GuardDecision.UNDECIDED
        bits = _next_precision(bits, max_precision)
