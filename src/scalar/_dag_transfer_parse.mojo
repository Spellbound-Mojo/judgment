"""Shared structural recognition with rational and polynomial policies (Definition X-5), over a proof-DAG session,
read with `dag_syntax_dag` and `_dag_recognize`.

The operation table and the profile's own constants come from the profile's roles (its Scalar constants; the
polynomial theory's are not the profile's). A selected node's children are its application's argument slots (slot
i + 1 for argument i). An authored term is canonical for the signature it was authored in, so it needs no separate
certification; nodes are keyed by their workspace node.
"""
from apn_mojo import Rational
from std.collections import Dict
from fp.adt import Cases, Choice, Data, Value
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Session as _DagSession
from judgment_shell import expr_type_unchecked as _expr_type
from judgment_shell import SyntaxSelector as DagSyntaxSelector, syntax_dag as dag_syntax_dag
from judgment_shell import TermView as DagTermView, view as dag_view
from termbank import Budget
from ._primitive_tags import _PLUS, _TIMES, _NEG, _INV, _POW
from ._dag_catalog import _dag_operation_heads, _dag_recognize
from ._dag_classical import _charge, _import_constant
from ._dag_literal_terms import _rational_literal
from ._dag_proofs import _DagProofs
from ._dag_transfer_poly import _capacity
from ._op_codes import _OpCode, _Operation


@fieldwise_init
struct _ExprLiteral(Copyable):
    var value: Rational


@fieldwise_init
struct _ExprOpaque(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _ExprNeg(ImplicitlyCopyable):
    var child: Int


@fieldwise_init
struct _ExprInv(ImplicitlyCopyable):
    var child: Int


@fieldwise_init
struct _ExprPow(ImplicitlyCopyable):
    var base: Int
    var exponent: Int


@fieldwise_init
struct _ExprNary(Copyable):
    var is_times: Bool
    var children: List[Int]


struct _ExprFormData(Data):
    comptime Layer[R: Value] = Cases[_ExprLiteral, _ExprOpaque, _ExprNeg, _ExprInv, _ExprPow, _ExprNary]


comptime _ExprForm = Choice[_ExprFormData]


@fieldwise_init
struct _Expression(Copyable):
    var term: DagExpr
    var form: _ExprForm


@fieldwise_init
struct _SelectedExpr(Copyable):
    var term: DagExpr
    var op: Int
    var literal: Optional[Rational]
    var exponent: Int


def _charge_rational(value: Rational, mut budget: Budget) raises LibError:
    _charge(budget, value.numerator().magnitude_bit_length() + value.denominator().magnitude_bit_length() + 1)


def _rational_of(d: _DagSession, term: DagExpr, kind: UInt32, mut budget: Budget) raises LibError -> Optional[Rational]:
    # `k.literal_of(theory, term)` of the rational kind: the value, or none for another form or kind.
    var v = dag_view(d, term, budget)
    if v.kind() != DagTermView.LITERAL:
        return None
    ref literal = v.literal()
    if v._literal_id() != kind or not literal[1]:
        return None
    try:
        return literal[1].value().rational()
    except error:
        raise LibError(LibErrorKind.FORMAT, String("reading a rational literal: ", error))


struct _ExpressionSelector(DagSyntaxSelector):
    var heads: Dict[UInt32, _Operation]
    var literal_kind: UInt32
    var zero: UInt32
    """The node of the instance the rational kind binds to `ZERO`: the literal 0, as `literal_of` reads it."""
    var one: UInt32
    """The node of the instance it binds to `ONE`: the literal 1."""
    var own: Dict[UInt32, Bool]
    var opaque: Bool
    var expressions: Dict[UInt32, _SelectedExpr]

    def __init__(out self, var heads: Dict[UInt32, _Operation], literal_kind: UInt32, zero: UInt32, one: UInt32,
                 var own: Dict[UInt32, Bool], opaque: Bool):
        self.heads = heads^
        self.literal_kind = literal_kind
        self.zero = zero
        self.one = one
        self.own = own^
        self.opaque = opaque
        self.expressions = Dict[UInt32, _SelectedExpr]()

    def _value(self, d: _DagSession, term: DagExpr, mut budget: Budget) raises LibError -> Optional[Rational]:
        # `k.literal_of(theory, term)` of the rational kind: an atom's value, or 0 or 1 for a bound instance.
        if term.node() == self.zero:
            return Rational(0)
        if term.node() == self.one:
            return Rational(1)
        return _rational_of(d, term, self.literal_kind, budget)

    def select(mut self, d: _DagSession, term: DagExpr, mut budget: Budget) raises LibError -> Optional[List[Int]]:
        _charge(budget)
        var op = -1
        var count = 0
        var literal: Optional[Rational] = None
        var exponent = 0
        # The kernel also recognizes bound zero/one and distinguishes other kinds.
        var value = self._value(d, term, budget)
        var operation = _dag_recognize(d, term, self.heads, Optional(self.literal_kind), budget)
        if value:
            _charge_rational(value.value(), budget)
            literal = value
            op = 0
        elif operation.code != _OpCode.LITERAL:
            count = len(operation.arguments)
            if operation.code == _OpCode.PLUS:
                op = _PLUS
            elif operation.code == _OpCode.TIMES:
                op = _TIMES
            elif operation.code == _OpCode.NEG:
                op = _NEG
            elif operation.code == _OpCode.INV:
                op = _INV
            elif operation.code == _OpCode.POW:
                _charge(budget)
                var read = self._value(d, operation.arguments[1], budget)
                if read:
                    var rational = read.value()
                    _charge_rational(rational, budget)
                    if self.opaque and rational.numerator() <= 0:
                        op = 1
                    elif rational.denominator() == 1:
                        var integer = rational.numerator()
                        if integer < -65_536 or integer > 65_536:
                            raise LibError(LibErrorKind.LIMIT, "scalar transfer exponent capacity exceeded")
                        try:
                            exponent = Int(integer)
                        except error:
                            raise LibError(LibErrorKind.LIMIT, String(error))
                        op = _POW
                        count = 1
            else:
                var v = dag_view(d, term, budget)
                if v.kind() == DagTermView.LOCAL:
                    op = 1
                elif v.kind() == DagTermView.CONSTANT:
                    if v._constant_id() not in self.own:
                        op = 1
        if self.opaque and (op < 0 or op == _INV or (op == _POW and exponent <= 0)):
            op = 1
        if op < 0:
            return None
        if op <= 1:
            count = 0
        _capacity(count, budget)
        var slots = List[Int](capacity=count)
        for i in range(count):
            _charge(budget)
            slots.append(i + 1)
        self.expressions[term.node()] = _SelectedExpr(term, op, literal, exponent)
        return Optional(slots^)


@fieldwise_init
struct _ParsedExpressions(Movable):
    var nodes: List[_Expression]
    var roots: List[Int]


def _operation_names() -> List[String]:
    # The operation table's catalog names, the primitives first.
    from ._handles import _cut_names, _elementary_names, _primitive_names
    var names = _primitive_names()
    names.extend(["pi", "re", "im", "conj", "abs2", "abs", "integer", "nat0", "natural", "sqrt", "surd", "E", "ite",
                  "ext", "positive", "nonnegative", "negative", "nonpositive", "rational"])
    names.extend(_elementary_names())
    for cut in _cut_names():
        names.append(String("offcut_", cut))
    return names^


def _profile_heads(d: _DagSession, p: _DagProofs,
                   mut budget: Budget) raises LibError -> Tuple[Dict[UInt32, _Operation], Dict[UInt32, Bool]]:
    # The operation table and the profile's own declarations: the catalog's operations among the
    # profile's roles, and every Scalar constant role (the polynomial theory's are not the profile's).
    var operations = Dict[UInt32, String]()
    for name in _operation_names():
        _charge(budget)
        if name in p.profile.roles:
            var constant = _import_constant(d, p.profile.name(name))
            var r = _dag_recognize(d, constant, Dict[UInt32, _Operation](), None, budget)
            if r.declaration:
                operations[r.declaration.value()] = name
    var own = Dict[UInt32, Bool]()
    for item in p.profile.roles.items():
        _charge(budget)
        ref entry = p.profile.entries[item.value]
        if not entry.expr or item.key.startswith("poly."):
            continue
        var r = _dag_recognize(d, _import_constant(d, entry.name), Dict[UInt32, _Operation](), None, budget)
        if r.declaration:
            own[r.declaration.value()] = True
    return (_dag_operation_heads(d, operations, budget), own^)


def _expression_dag(d: _DagSession, mut p: _DagProofs, inputs: List[DagExpr], mut budget: Budget,
                    opaque: Bool = False) raises LibError -> Optional[_ParsedExpressions]:
    """`_expression_dag`: the inputs' selected syntax, each node's operation, literal and exponent, in postorder."""
    # The rational kind, by name, once per construction (`_rational_literal` resolves and keeps it).
    var zero = _rational_literal(d, p, Rational(0)).node()
    var one = _rational_literal(d, p, Rational(1)).node()
    var literal_kind = p.rationals.value().declaration()
    var scalar = p.s.scalar.node()
    for term in inputs:
        _charge(budget)
        if _expr_type(d, term).node() != scalar:
            raise LibError(LibErrorKind.SHAPE, "expression parsing expects Scalar terms")
    var tables = _profile_heads(d, p, budget)
    var selector = _ExpressionSelector(tables[0].copy(), literal_kind, zero, one, tables[1].copy(), opaque)
    var selected = dag_syntax_dag(d, inputs, selector, budget, 65_536)
    if not selected:
        return None
    var graph = selected.take()
    var nodes = List[_Expression]()
    for row in graph.nodes:
        _charge(budget, len(row.children) + 1)
        var payload = selector.expressions.pop(row.term.node(), _SelectedExpr(row.term, -1, None, 0))
        if payload.op < 0:
            raise LibError(LibErrorKind.SHAPE, "expression graph is missing its selected payload")
        var form: _ExprForm
        if payload.op == 0:
            form = _ExprForm(_ExprLiteral(payload.literal.value()))
        elif payload.op == 1:
            form = _ExprForm(_ExprOpaque())
        elif payload.op == _NEG:
            form = _ExprForm(_ExprNeg(row.children[0]))
        elif payload.op == _INV:
            form = _ExprForm(_ExprInv(row.children[0]))
        elif payload.op == _POW:
            form = _ExprForm(_ExprPow(row.children[0], payload.exponent))
        else:
            form = _ExprForm(_ExprNary(payload.op == _TIMES, row.children.copy()))
        nodes.append(_Expression(payload.term, form^))
    return Optional(_ParsedExpressions(nodes^, graph.roots.copy()))
