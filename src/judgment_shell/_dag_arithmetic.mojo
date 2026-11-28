"""Arithmetic notation and exact literal-kind profiles over `Session`.

`Arithmetic` and `ArithmeticLaws`: initial notation binding assumes no laws and changes no theory; `integers`,
`rationals`, and `polynomials` check supplied law facts and register ACU operators and a checked literal kind
atomically through the session.
"""
from std.collections import Dict
from std.memory import ArcPointer

from apn_mojo import Integer, Rational
from termbank.dag import NONE
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp, LiteralValue, PolyTerm, PolyValue

from .errors import LibError, LibErrorKind
from ._ws_state import _DagArithmeticData, _DagState, _begin, _rollback, _failed
from ._ws_rows import TypeExpr, _atom_row, _node_type, _same, _settle
from ._ws_handles import Declaration, Expr, Fact, _dag_arith_number, dag_arrow, dag_lambda, _own
from .ws_session import Session


struct _DagArithmeticLawData(Movable):
    var entries: List[Tuple[String, Fact]]

    def __init__(out self, var entries: List[Tuple[String, Fact]]):
        self.entries = entries^


struct ArithmeticLaws(ImplicitlyCopyable):
    """Named law evidence for exact integer, rational, or polynomial registration, as `ArithmeticLaws`."""

    var _data: ArcPointer[_DagArithmeticLawData]

    def __init__(out self, var entries: List[Tuple[String, Fact]]) raises LibError:
        """Retain named law evidence without assuming or registering anything.

        Args:
            entries: Law-slot names and closed, monomorphic facts from one session.
                Integers need fifteen slots, rationals sixteen, polynomials twelve.

        Raises:
            LibError: `FORMAT` for empty or duplicate slots; `WRONG_KERNEL` for mixed owners; `KERNEL` for stale
                facts; `LIMIT` on exhaustion.
        """
        if len(entries) == 0:
            raise LibError(LibErrorKind.FORMAT, "an arithmetic law bundle cannot be empty")
        var state = entries[0][1]._state.copy()
        var seen = Dict[String, Bool]()
        for entry in entries:
            _own(state, entry[1])
            state[].fmt_charge(UInt64(entry[0].byte_length()) + 1)
            if entry[0].byte_length() == 0 or entry[0] in seen:
                raise LibError(LibErrorKind.FORMAT, "arithmetic law slots must be nonempty and unique")
            seen[entry[0]] = True
        self._data = ArcPointer(_DagArithmeticLawData(entries^))


def _numeric_work(state: ArcPointer[_DagState], bits: Int) raises LibError:
    var units = UInt64(bits // 8 + 1) if bits > 0 else UInt64(1)
    state[].fmt_charge(units)


def _match_law_slots(state: ArcPointer[_DagState], laws: ArithmeticLaws,
                     names: List[String]) raises LibError -> List[Fact]:
    if len(laws._data[].entries) != len(names):
        raise LibError(LibErrorKind.FORMAT, "exact arithmetic has missing or unexpected law slots")
    var ordered = List[Fact](capacity=len(names))
    for slot in names:
        var found = False
        for entry in laws._data[].entries:
            state[].fmt_charge(UInt64(entry[0].byte_length()) + 1)
            if entry[0] == slot:
                _own(state, entry[1])
                if len(entry[1].type_params()) > 0:
                    raise LibError(LibErrorKind.SHAPE, "specialize generic arithmetic laws before registration")
                ordered.append(entry[1])
                found = True
                break
        if not found:
            raise LibError(LibErrorKind.FORMAT, String("missing arithmetic law slot: ", slot))
    return ordered^


def _register_numbers(state: ArcPointer[_DagState], profile: _DagArithmeticData, name: String, lt: Expr,
                      le: Expr, laws: ArithmeticLaws,
                      inverse: Optional[Expr]) raises LibError -> _DagArithmeticData:
    ref st = state[]
    st.fmt_charge(UInt64(name.byte_length()) + 2)
    if name.byte_length() == 0 or name in st.tables.names or profile.literal != NONE:
        raise LibError(LibErrorKind.SHAPE, "exact profiles need a fresh name and can be registered only once")
    if profile.neg < 0:
        raise LibError(LibErrorKind.SHAPE, "exact arithmetic requires a bound negation operation")
    _same(state, lt._state)
    _same(state, le._state)
    lt._check()
    le._check()
    if inverse:
        _same(state, inverse.value()._state)
        inverse.value()._check()
    var names: List[String] = [
        "add_assoc", "add_comm", "add_zero", "mul_assoc", "mul_comm", "mul_one",
        "add_inverse", "left_distrib", "lt_irrefl", "lt_trans", "lt_total",
        "lt_add", "lt_mul", "zero_lt_one", "le_iff",
    ]
    if inverse:
        names.append("mul_inverse")
    var ordered = _match_law_slots(state, laws, names)
    var bindings: List[Tuple[LiteralOp, Expr]] = [(LiteralOp.LT, lt), (LiteralOp.LE, le)]
    if inverse:
        bindings.append((LiteralOp.INV, inverse.value()))
    var cited: List[Tuple[LiteralLaw, Fact]] = [
        (LiteralLaw(0, 6), ordered[6]),
        (LiteralLaw(0, 7), ordered[7]),
    ]
    for i in range(7):
        cited.append((LiteralLaw(1, UInt8(i + 1)), ordered[i + 8]))
    if inverse:
        cited.append((LiteralLaw(2, 2), ordered[15]))
    var impl = LiteralImpl.EXACT_RATIONAL if inverse else LiteralImpl.EXACT_INTEGER
    return _register_literal_kind(state, profile, name, ordered, bindings, cited, impl, None,
                                  inverse.value()._row if inverse else -1, Bool(inverse), False)


def _register_polynomials(state: ArcPointer[_DagState], profile: _DagArithmeticData, name: String,
                          base: _DagArithmeticData, coeff: Expr, indet: Expr,
                          laws: ArithmeticLaws) raises LibError -> _DagArithmeticData:
    ref st = state[]
    st.fmt_charge(UInt64(name.byte_length()) + 2)
    if name.byte_length() == 0 or name in st.tables.names or profile.literal != NONE:
        raise LibError(LibErrorKind.SHAPE, "polynomial profiles need a fresh name and an unregistered carrier")
    if base.literal == NONE or not base.rational or profile.neg < 0:
        raise LibError(LibErrorKind.SHAPE, "polynomials need an exact rational base and bound negation")
    _same(state, coeff._state)
    _same(state, indet._state)
    coeff._check()
    indet._check()
    var names: List[String] = [
        "add_assoc", "add_comm", "add_zero", "mul_assoc", "mul_comm", "mul_one",
        "add_inverse", "left_distrib", "coeff_zero", "coeff_one", "coeff_add", "coeff_mul",
    ]
    var ordered = _match_law_slots(state, laws, names)
    var bindings: List[Tuple[LiteralOp, Expr]] = [(LiteralOp.COEFF, coeff), (LiteralOp.INDET, indet)]
    var cited = List[Tuple[LiteralLaw, Fact]]()
    for i in range(6):
        cited.append((LiteralLaw(5, UInt8(i + 1)), ordered[i + 6]))
    return _register_literal_kind(state, profile, name, ordered, bindings, cited, LiteralImpl.FORMAL_POLYNOMIAL,
                                  Optional(Declaration(state, st.epoch, base.literal)), -1, False, True)


def _register_literal_kind(state: ArcPointer[_DagState], profile: _DagArithmeticData, name: String,
                           ordered: List[Fact], operations: List[Tuple[LiteralOp, Expr]],
                           cited: List[Tuple[LiteralLaw, Fact]], impl: LiteralImpl, base: Optional[Declaration],
                           inverse: Int, rational: Bool, polynomial: Bool) raises LibError -> _DagArithmeticData:
    # In one transaction: addition and multiplication declared ACU from the first six laws, the literal kind declared
    # over the profile's operations then `operations`, and the carrier's subtraction built; a failure discards it all.
    ref st = state[]
    var d = Session(_state=state.copy())
    var tx = d.transaction()
    try:
        var carrier = TypeExpr(state, st.epoch, profile.kind)
        var zero = Expr(state, st.epoch, profile.zero)
        var one = Expr(state, st.epoch, profile.one)
        var add = Expr(state, st.epoch, profile.add)
        var mul = Expr(state, st.epoch, profile.mul)
        var neg = Expr(state, st.epoch, profile.neg)
        _ = d.acu_operator(add, Optional(zero), ordered[0], ordered[1], ordered[2])
        _ = d.acu_operator(mul, Optional(one), ordered[3], ordered[4], ordered[5])
        var bindings: List[Tuple[LiteralOp, Expr]] = [
            (LiteralOp.ZERO, zero),
            (LiteralOp.ONE, one),
            (LiteralOp.ADD, add),
            (LiteralOp.MUL, mul),
            (LiteralOp.NEG, neg),
        ]
        bindings += operations.copy()
        var kind_decl = d.literal_kind(name, impl, carrier, None, bindings, cited, base=base)
        var held = Dict[Int, Int]()
        var sub_x = d._fix_internal(d.root(), String("_arith_sub_x_", len(st.syntax)), "·arith·sub·x", carrier, held)
        var sub_y = d._fix_internal(sub_x[0], String("_arith_sub_y_", len(st.syntax)), "·arith·sub·y", carrier, held)
        var sub_fn = dag_lambda(sub_x[1], dag_lambda(sub_y[1], add(sub_x[1], neg(sub_y[1]))))
        var carrier_node = st.types[profile.kind].node
        var updated = _DagArithmeticData(
            profile.kind, profile.zero, profile.one, profile.add, profile.mul, profile.neg,
            sub_fn._row, kind_decl._decl, inverse, rational, polynomial,
        )
        st.tables.arithmetic[carrier_node] = updated.copy()
        var kept = tx.commit(declarations=[kind_decl])
        _ = kept
        return st.tables.arithmetic.get(st.types[profile.kind].node).value().copy()
    except e:
        try:
            tx.discard()
        except:
            pass
        raise e^


struct Arithmetic(ImplicitlyCopyable):
    """Bind arithmetic notation to explicit operations on one concrete type, as `Arithmetic`.

    Initial notation binding assumes no laws and changes no theory. Explicit `integers`, `rationals`, and
    `polynomials` registration checks supplied laws and enables canonical literal arithmetic.
    """

    var _state: ArcPointer[_DagState]
    var _carrier: TypeExpr

    def __init__(out self, state: ArcPointer[_DagState], carrier: TypeExpr):
        """Internal constructor; use `dag_arithmetic` or `Session.arithmetic`.

        Args:
            state: Owning session state.
            carrier: Carrier type handle.
        """
        self._state = state.copy()
        self._carrier = carrier

    def _current(self) raises LibError -> _DagArithmeticData:
        self._state[].fmt_charge(1)
        self._carrier._check()
        var node = self._state[].types[self._carrier._row].node
        var found = self._state[].tables.arithmetic.get(node)
        if not found:
            raise LibError(LibErrorKind.SHAPE, "arithmetic profile is absent from the selected theory branch")
        return found.value().copy()

    def integers(self, name: String, lt: Expr, le: Expr, laws: ArithmeticLaws) raises LibError -> Self:
        """Explicitly enable compact integer literals and canonical arithmetic.

        Args:
            name: Fresh literal-kind name.
            lt: Strict order on this carrier.
            le: Nonstrict order on this carrier.
            laws: The fifteen named, closed law facts required by the kernel.

        Returns:
            This carrier's reusable exact integer profile.

        Raises:
            LibError: For missing/misstated laws, invalid operations, duplicate names, or limits.
        """
        _ = _register_numbers(self._state, self._current(), name, lt, le, laws, None)
        return self

    def rationals(self, name: String, lt: Expr, le: Expr, inv: Expr,
                  laws: ArithmeticLaws) raises LibError -> Self:
        """Explicitly enable compact rational literals and canonical arithmetic.

        Args:
            name: Fresh literal-kind name.
            lt: Strict order on this carrier.
            le: Nonstrict order on this carrier.
            inv: Unary inverse operation.
            laws: The sixteen named, closed law facts required by the kernel.

        Returns:
            This carrier's reusable exact rational profile.

        Raises:
            LibError: For missing/misstated laws, invalid operations, duplicate names, or limits.
        """
        _ = _register_numbers(self._state, self._current(), name, lt, le, laws, Optional(inv))
        return self

    def polynomials(self, name: String, base: Self, coeff: Expr, indet: Expr,
                    laws: ArithmeticLaws) raises LibError -> Self:
        """Enable formal polynomial literals over an explicit rational base.

        Args:
            name: Fresh literal-kind name.
            base: An exact rational profile in this session.
            coeff: Coefficient embedding from the base to this carrier.
            indet: Indeterminate operation.
            laws: The twelve named ring and coefficient laws.

        Returns:
            This carrier's exact polynomial profile.

        Raises:
            LibError: For invalid owners, operations, laws, names, or limits.
        """
        _same(self._state, base._state)
        _ = _register_polynomials(self._state, self._current(), name, base._current(), coeff, indet, laws)
        return self

    def _polynomial(self, var value: PolyValue) raises LibError -> Expr:
        var profile = self._current()
        if profile.literal == NONE or not profile.polynomial:
            raise LibError(LibErrorKind.UNSUPPORTED, "polynomial literals require a polynomial profile")
        self._state[].fmt_charge(UInt64(len(value.terms)) + 1)
        for term in value.terms:
            _numeric_work(self._state,
                          term.coefficient.numerator().magnitude_bit_length()
                          + term.coefficient.denominator().magnitude_bit_length())
            self._state[].fmt_charge(UInt64(len(term.monomial)) * 64)
        var d = Session(_state=self._state.copy())
        var text = String(value)
        var out = d.literal(Declaration(self._state, self._state[].epoch, profile.literal), LiteralValue(value^))
        self._state[].syntax[out._row].label = text^
        self._state[].syntax[out._row].numeric = True
        return out

    def indeterminate(self, index: Int = 0) raises LibError -> Expr:
        """Construct a polynomial indeterminate as literal data.

        Args:
            index: Signed identifier of the indeterminate.

        Returns:
            A polynomial literal.

        Raises:
            LibError: For a non-polynomial profile or exhausted resources.
        """
        return self._polynomial(PolyValue.indeterminate(Int64(index)))

    def polynomial(self, coefficients: List[Rational], variable: Int = 0) raises LibError -> Expr:
        """Construct a univariate polynomial from coefficients in ascending degree order.

        Args:
            coefficients: Coefficients in ascending degree order, including zeros.
            variable: Indeterminate identifier, defaulting to zero.

        Returns:
            A canonical polynomial literal.

        Raises:
            LibError: For a non-polynomial profile, excessive degree, or limits.
        """
        if UInt64(len(coefficients)) > UInt64(UInt32.MAX):
            raise LibError(LibErrorKind.LIMIT, "polynomial degree exceeds the literal capacity")
        var terms = List[PolyTerm]()
        for i in range(len(coefficients)):
            _numeric_work(self._state,
                          coefficients[i].numerator().magnitude_bit_length()
                          + coefficients[i].denominator().magnitude_bit_length())
            if coefficients[i]:
                var monomial = List[Tuple[Int64, UInt32]]()
                if i:
                    monomial.append((Int64(variable), UInt32(i)))
                terms.append(PolyTerm(monomial^, coefficients[i].copy()))
        return self._polynomial(PolyValue(terms^))

    def number(self, value: Integer) raises LibError -> Expr:
        """Construct a compact arbitrary-precision integer in an exact profile.

        Args:
            value: The exact integer.

        Returns:
            A kernel literal displayed in decimal.

        Raises:
            LibError: For a symbolic-only profile, exhausted work, or kernel refusal.
        """
        var profile = self._current()
        if profile.literal == NONE:
            raise LibError(LibErrorKind.UNSUPPORTED, "arbitrary-precision numerals require an exact profile")
        _numeric_work(self._state, value.magnitude_bit_length())
        var d = Session(_state=self._state.copy())
        var text = String(value)
        var lit_val = LiteralValue(Rational(value)) if profile.rational else (
            LiteralValue(PolyValue.constant(Rational(value))) if profile.polynomial else LiteralValue(value.copy())
        )
        var out = d.literal(Declaration(self._state, self._state[].epoch, profile.literal), lit_val)
        self._state[].syntax[out._row].label = text^
        self._state[].syntax[out._row].numeric = True
        return out

    def number(self, text: String) raises LibError -> Expr:
        """Parse a decimal integer into a compact exact literal.

        Args:
            text: Decimal digits with an optional sign, without whitespace.

        Returns:
            The normalized integer literal.

        Raises:
            LibError: For malformed input, a symbolic-only profile, or limits.
        """
        _numeric_work(self._state, text.byte_length() * 4)
        var value: Integer
        try:
            value = Integer(text)
        except error:
            raise LibError(LibErrorKind.FORMAT, String(error))
        return self.number(value)

    def number(self, value: Int) raises LibError -> Expr:
        """Construct an integer numeral in this profile without adding laws.

        Args:
            value: A signed integer; negative values require bound negation.

        Returns:
            A compact kernel literal after exact registration, else symbolic repeated-one addition.

        Raises:
            LibError: For missing negation, exhausted work, or kernel refusal.
        """
        return _dag_arith_number(self._state, self._current(), value)

    def rational(self, numerator: Integer, denominator: Integer) raises LibError -> Expr:
        """Construct a reduced exact fraction without floating-point conversion.

        Args:
            numerator: Signed numerator.
            denominator: Nonzero signed denominator.

        Returns:
            A normalized literal with positive denominator.

        Raises:
            LibError: For zero denominator, missing rational profile, or limits.
        """
        var profile = self._current()
        if not profile.rational or profile.literal == NONE:
            raise LibError(LibErrorKind.UNSUPPORTED, "fractions require an exact rational profile")
        if denominator == 0:
            raise LibError(LibErrorKind.SHAPE, "a rational literal requires a nonzero denominator")
        _numeric_work(self._state, numerator.magnitude_bit_length() + denominator.magnitude_bit_length())
        var value: Rational
        try:
            value = Rational(numerator, denominator)
        except error:
            raise LibError(LibErrorKind.SHAPE, String(error))
        var text = String(value)
        var d = Session(_state=self._state.copy())
        var out = d.literal(Declaration(self._state, self._state[].epoch, profile.literal), LiteralValue(value))
        self._state[].syntax[out._row].label = text^
        self._state[].syntax[out._row].numeric = True
        return out

    def rational(self, numerator: Int, denominator: Int) raises LibError -> Expr:
        """Construct an exact fraction from machine integers.

        Args:
            numerator: Signed numerator.
            denominator: Nonzero signed denominator.

        Returns:
            A reduced rational literal in this profile.

        Raises:
            LibError: For zero denominator, missing rational profile, or limits.
        """
        return self.rational(Integer(numerator), Integer(denominator))

    def inverse(self, value: Expr) raises LibError -> Expr:
        """Apply the exact rational profile's bound inverse operation.

        Args:
            value: An expression of this carrier from the same session.

        Returns:
            The inverse expression.

        Raises:
            LibError: For missing inverse, invalid owner/type, or exhausted work.
        """
        _own(self._state, value)
        var profile = self._current()
        if profile.inverse < 0:
            raise LibError(LibErrorKind.UNSUPPORTED, "this profile has no registered inverse")
        var inv_expr = Expr(self._state, self._state[].epoch, profile.inverse)
        return inv_expr(value)


def dag_arithmetic(d: Session, kind: TypeExpr) raises LibError -> Arithmetic:
    """Look up the bound arithmetic profile for a concrete type, as `Session.arithmetic(kind)`.

    Args:
        d: The owning session.
        kind: Carrier type with a registered arithmetic profile.

    Returns:
        A live view of that carrier's arithmetic profile.

    Raises:
        LibError: `WRONG_KERNEL` for foreign type; `KERNEL` for stale type; `SHAPE` if unbound; `LIMIT`.
    """
    _own(d._state, kind)
    var result = Arithmetic(d._state, kind)
    _ = result._current()
    return result


def _check_arith_types(mut st: _DagState, carrier_node: UInt32, zero_row: Int, one_row: Int, add_row: Int,
                       mul_row: Int, neg_row: Int, binary_node: UInt32, unary_node: UInt32) raises LibError:
    _begin(st)
    var zt = _node_type(st, st.syntax[zero_row].node)
    var ot = _node_type(st, st.syntax[one_row].node)
    var at = _node_type(st, st.syntax[add_row].node)
    var mt = _node_type(st, st.syntax[mul_row].node)
    if zt != carrier_node or ot != carrier_node or at != binary_node or mt != binary_node:
        raise LibError(LibErrorKind.SHAPE, "SHAPE: arithmetic operations do not match the carrier type")
    if neg_row >= 0:
        var nt = _node_type(st, st.syntax[neg_row].node)
        if nt != unary_node:
            raise LibError(LibErrorKind.SHAPE, "SHAPE: negation operation does not match the carrier type")
    _settle(st)


def dag_arithmetic(d: Session, kind: TypeExpr, zero: Expr, one: Expr, add: Expr, mul: Expr,
                   neg: Optional[Expr] = None) raises LibError -> Arithmetic:
    """Bind arithmetic notation on a concrete carrier type without assuming any laws, as `Session.arithmetic`.

    Args:
        d: The owning session.
        kind: Concrete carrier type.
        zero: Additive identity of type `kind`.
        one: Multiplicative identity of type `kind`.
        add: Binary addition `kind -> kind -> kind`.
        mul: Binary multiplication `kind -> kind -> kind`.
        neg: Optional unary negation `kind -> kind` (enables subtraction and negative numerals).

    Returns:
        The carrier's reusable arithmetic profile.

    Raises:
        LibError: `WRONG_KERNEL` for foreign handles; `KERNEL` for stale handles or ill-typed operations;
            `SHAPE` if a profile is already bound on `kind`; `LIMIT`.
    """
    _same(d._state, kind._state)
    _same(d._state, zero._state)
    _same(d._state, one._state)
    _same(d._state, add._state)
    _same(d._state, mul._state)
    kind._check()
    zero._check()
    one._check()
    add._check()
    mul._check()
    if neg:
        _same(d._state, neg.value()._state)
        neg.value()._check()
    ref st = d._state[]
    st.fmt_charge(8)
    var carrier_node = st.types[kind._row].node
    if carrier_node in st.tables.arithmetic:
        raise LibError(LibErrorKind.SHAPE, "an arithmetic profile is already bound for this type")
    var marks = d._marks()
    try:
        var binary = dag_arrow(kind, dag_arrow(kind, kind))
        var unary = dag_arrow(kind, kind)
        var neg_row = neg.value()._row if neg else -1
        var sub_row = -1
        try:
            _check_arith_types(st, carrier_node, zero._row, one._row, add._row, mul._row, neg_row,
                               st.types[binary._row].node, st.types[unary._row].node)
        except err:
            if err.kind == LibErrorKind.SHAPE:
                raise err^
            raise _failed(st, err, String("binding arithmetic profile: ", err))
        if neg:
            var held = Dict[Int, Int]()
            var sx = d._fix_internal(d.root(), String("_arith_sub_x_", len(st.syntax)), "·arith·sub·x", kind, held)
            var sy = d._fix_internal(sx[0], String("_arith_sub_y_", len(st.syntax)), "·arith·sub·y", kind, held)
            var sub_fn = dag_lambda(sx[1], dag_lambda(sy[1], add(sx[1], neg.value()(sy[1]))))
            sub_row = sub_fn._row
        st.tables.arithmetic[carrier_node] = _DagArithmeticData(
            kind._row, zero._row, one._row, add._row, mul._row, neg_row, sub_row, NONE, -1, False, False
        )
        return Arithmetic(d._state, kind)
    except e:
        _rollback(st, marks)
        raise e^
