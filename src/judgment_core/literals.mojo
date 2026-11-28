"""Literal kinds: the operations, declining, and the size ceiling.

The kernel has a closed set of literal implementations:
`EXACT_INTEGER` and `EXACT_RATIONAL`, over apn_mojo's `Integer` and
`Rational`, and `FORMAL_POLYNOMIAL`, over `PolyValue`. An
operation evaluates exactly where the literal laws determine its value and
declines (returns None) everywhere else (L5); addition and multiplication
never decline, and raise `CAPACITY` when their actual result's encoding
exceeds `MAX_LITERAL_BYTES` (L4). Whether an operation declines depends
only on its input values (L3).

The byte codecs are in codec.mojo (integers and rationals) and poly.mojo
(polynomials), as is the polynomial arithmetic. apn_mojo raises plain
`Error`; every call is wrapped: decoding errors become `ENCODING`, and an
arithmetic error after the size checks, which make them impossible, becomes
`INTERNAL` (K1.1).
"""
from apn_mojo import Integer, Rational

from .codec import (
    MAX_LITERAL_BYTES, POWER_LIMIT, apn_error, encoding_error, integer_from_bytes, integer_into, integer_length,
    rational_from_bytes, rational_into, rational_length,
)
from .errors import ErrorKind, KernelError
from .limits import Call
from .literal_numeric import bounded_int, literal_words
from fp.matching import `match` as _match

from .literal_values import (
    IntegerForm, LiteralImpl, LiteralValue, PolyForm, PolyValue, RationalForm, check_poly, poly_is_zero, poly_is_one,
    _owned_integer, _owned_rational, _read_integer, _read_integer_checked, _read_poly, _read_rational,
)
from .poly import (
    _poly_add_into, poly_add, poly_coeff, poly_from_bytes, poly_indet, poly_into, poly_length, poly_mul, poly_neg, poly_pow,
)

# ------------------------------------------------------------------- codec


def encode(impl: LiteralImpl, value: LiteralValue) raises KernelError -> List[UInt8]:
    """Encode a value of an implementation.

    Args:
        impl: The implementation.
        value: The value, of the implementation's form (`check_kind`).

    Returns:
        The canonical encoding.

    Raises:
        KernelError: `ENCODING` for a value of another form; `INTERNAL` when apn_mojo fails.
    """
    var out = List[UInt8]()
    encode_into(impl, value, out)
    return out^


def encode_into(impl: LiteralImpl, value: LiteralValue, mut out: List[UInt8]) raises KernelError:
    """Append a value's canonical encoding (`encode`) to a list, such as a reused buffer.

    Args:
        impl: The implementation.
        value: The value, of the implementation's form (`check_kind`).
        out: The list to append to.

    Raises:
        KernelError: `ENCODING` for a value of another form; `INTERNAL` when apn_mojo fails.
    """
    if impl == LiteralImpl.EXACT_INTEGER:
        integer_into(_read_integer(value).value, out)
    elif impl == LiteralImpl.EXACT_RATIONAL:
        var promoted = RationalForm(Rational(0))
        rational_into(_read_rational(value, promoted).value, out)
    else:
        _polynomials(value, value)
        poly_into(_read_poly(value).value, out)


def decode(impl: LiteralImpl, data: Span[UInt8, _]) raises KernelError -> LiteralValue:
    """Decode and validate an encoding.

    Args:
        impl: The implementation.
        data: The encoding.

    Returns:
        The value: an `Integer` for `EXACT_INTEGER`, a `Rational` for `EXACT_RATIONAL`, a `PolyValue` for `FORMAL_POLYNOMIAL`.

    Raises:
        KernelError: `CAPACITY` past the ceiling; `ENCODING` for an encoding that is not canonical, and for a polynomial encoding of 0 or 1.
    """
    if len(data) > MAX_LITERAL_BYTES:
        raise KernelError(ErrorKind.CAPACITY, String("a literal of ", len(data), " bytes exceeds the ceiling"))
    if impl == LiteralImpl.EXACT_INTEGER:
        return _owned_integer(integer_from_bytes(data))
    if impl == LiteralImpl.EXACT_RATIONAL:
        return _owned_rational(rational_from_bytes(data))
    return LiteralValue(poly_from_bytes(data))


def encoded_length(impl: LiteralImpl, value: LiteralValue) raises KernelError -> Int:
    """Measure a value's encoding; the values 0 and 1, which have no pool entry, count 1.

    Args:
        impl: The implementation.
        value: The value.

    Returns:
        The length in bytes.

    Raises:
        KernelError: As `encode`.
    """
    if is_zero(value) or is_one(value):
        return 1
    if impl == LiteralImpl.EXACT_INTEGER:
        return integer_length(_read_integer(value).value)
    if impl == LiteralImpl.EXACT_RATIONAL:
        var promoted = RationalForm(Rational(0))
        return rational_length(_read_rational(value, promoted).value)
    _polynomials(value, value)
    return poly_length(_read_poly(value).value)


def is_zero(value: LiteralValue) -> Bool:
    """Tell whether a value is 0.

    Args:
        value: The value.

    Returns:
        True for 0.
    """
    return _match(value._value,
        lambda (f: IntegerForm) -> Bool: not f.value,
        lambda (f: RationalForm) -> Bool: not f.value,
        lambda (f: PolyForm) -> Bool: poly_is_zero(f.value))


def is_one(value: LiteralValue) -> Bool:
    """Tell whether a value is 1.

    Args:
        value: The value.

    Returns:
        True for 1.
    """
    return _match(value._value,
        lambda (f: IntegerForm) -> Bool: f.value == 1,
        lambda (f: RationalForm) -> Bool: f.value.denominator() == 1 and f.value.numerator() == 1,
        lambda (f: PolyForm) -> Bool: poly_is_one(f.value))


def check_kind(impl: LiteralImpl, value: LiteralValue) raises KernelError:
    """Check that a value belongs to an implementation.

    Args:
        impl: The implementation.
        value: The value.

    Raises:
        KernelError: `ENCODING` for a `Rational` or `PolyValue` given to `EXACT_INTEGER`, a `PolyValue` given to `EXACT_RATIONAL`, and a number or a polynomial not in canonical form given to `FORMAL_POLYNOMIAL`.
    """
    if impl == LiteralImpl.EXACT_INTEGER:
        if not value._value.isa[IntegerForm]():
            raise encoding_error("a rational or polynomial value for the integer kind")
    elif impl == LiteralImpl.EXACT_RATIONAL:
        if value._value.isa[PolyForm]():
            raise encoding_error("a polynomial value for the rational kind")
    else:
        if not value._value.isa[PolyForm]():
            raise encoding_error("an integer or rational value for the polynomial kind")
        check_poly(_read_poly(value).value)


# -------------------------------------------------------------- operations


def _ceiling(impl: LiteralImpl, var value: LiteralValue) raises KernelError -> LiteralValue:
    """Check an actual result against the ceiling.

    Args:
        impl: The implementation.
        value: The result.

    Returns:
        The result.

    Raises:
        KernelError: `CAPACITY` when its encoding exceeds `MAX_LITERAL_BYTES`.
    """
    _check_ceiling(encoded_length(impl, value))
    return value^


def _check_ceiling(length: Int) raises KernelError:
    if length > MAX_LITERAL_BYTES:
        raise KernelError(ErrorKind.CAPACITY, String("a literal result of ", length, " bytes exceeds the ceiling"))


def _integers(a: LiteralValue, b: LiteralValue) raises KernelError:
    """Check that the operands of an `EXACT_INTEGER` operation are integers: anything else is a kernel bug.

    Args:
        a: An operand.
        b: Another operand.

    Raises:
        KernelError: `INTERNAL` for an operand of another form.
    """
    if not a._value.isa[IntegerForm]() or not b._value.isa[IntegerForm]():
        raise KernelError(ErrorKind.INTERNAL, "a rational or polynomial value in an integer operation")


def _polynomials(a: LiteralValue, b: LiteralValue) raises KernelError:
    """Check that the operands of a `FORMAL_POLYNOMIAL` operation are polynomials: anything else is a kernel bug.

    Args:
        a: An operand.
        b: Another operand.

    Raises:
        KernelError: `INTERNAL` for an operand of another form.
    """
    if not a._value.isa[PolyForm]() or not b._value.isa[PolyForm]():
        raise KernelError(ErrorKind.INTERNAL, "an integer or rational value in a polynomial operation")


def unit_value(impl: LiteralImpl, multiply: Bool) -> LiteralValue:
    """Make the unit of addition or multiplication in an implementation's form.

    Args:
        impl: The implementation.
        multiply: True for 1, False for 0.

    Returns:
        The value, an `Integer`, a `Rational`, or a `PolyValue`.
    """
    if impl == LiteralImpl.EXACT_INTEGER:
        return _owned_integer(Integer(1 if multiply else 0))
    if impl == LiteralImpl.EXACT_RATIONAL:
        return _owned_rational(Rational(1 if multiply else 0))
    return LiteralValue(PolyValue.constant(Rational(1 if multiply else 0)))


def _arith(impl: LiteralImpl, multiply: Bool, a: LiteralValue, b: LiteralValue, a_len: Int, b_len: Int, mut result_len: Int, mut call: Call) raises KernelError -> LiteralValue:
    """Add or multiply; never declines (L4).

    Args:
        impl: The implementation.
        multiply: True to multiply, False to add.
        a: An operand.
        b: An operand.
        a_len: `a`'s encoded length.
        b_len: `b`'s encoded length.
        result_len: Receives the checked result length, including one for units.
        call: Charged linearly for an integer sum, and quadratically for a product or a rational sum, which normalizes; polynomials as `poly_add` and `poly_mul` say.

    Returns:
        `a · b` or `a + b`.

    Raises:
        KernelError: `CAPACITY` when the result exceeds the ceiling, and for a polynomial product too large to form (`poly_mul`); `LIMIT`.
    """
    var result: LiteralValue
    if impl == LiteralImpl.FORMAL_POLYNOMIAL:
        _polynomials(a, b)
        result = LiteralValue(poly_mul(_read_poly(a).value, _read_poly(b).value, a_len, b_len, call)) if multiply else LiteralValue(poly_add(_read_poly(a).value, _read_poly(b).value, a_len, b_len, call))
        result_len = encoded_length(impl, result)
        _check_ceiling(result_len)
        return result^
    var w = literal_words(a_len) + literal_words(b_len)
    call.charge(w if impl == LiteralImpl.EXACT_INTEGER and not multiply else w * w)
    if impl == LiteralImpl.EXACT_INTEGER:
        _integers(a, b)
    try:
        if impl == LiteralImpl.EXACT_INTEGER:
            ref x = _read_integer_checked(a).value
            ref y = _read_integer_checked(b).value
            result = _owned_integer(x * y if multiply else x + y)
        else:
            var promoted_a = RationalForm(Rational(0))
            var promoted_b = RationalForm(Rational(0))
            ref x = _read_rational(a, promoted_a).value
            ref y = _read_rational(b, promoted_b).value
            result = _owned_rational(x * y if multiply else x + y)
    except e:
        raise apn_error(e)
    result_len = encoded_length(impl, result)
    _check_ceiling(result_len)
    return result^


def add(impl: LiteralImpl, a: LiteralValue, b: LiteralValue, a_len: Int, b_len: Int, mut call: Call) raises KernelError -> LiteralValue:
    """Add; never declines (L4).

    Args:
        impl: The implementation.
        a: An operand.
        b: An operand.
        a_len: `a`'s encoded length.
        b_len: `b`'s encoded length.
        call: Charged linearly, and quadratically for rational normalization.

    Returns:
        `a + b`.

    Raises:
        KernelError: `CAPACITY` when the result exceeds the ceiling; `LIMIT`.
    """
    var length = 0
    return _arith(impl, False, a, b, a_len, b_len, length, call)


def mul(impl: LiteralImpl, a: LiteralValue, b: LiteralValue, a_len: Int, b_len: Int, mut call: Call) raises KernelError -> LiteralValue:
    """Multiply; never declines (L4).

    Args:
        impl: The implementation.
        a: An operand.
        b: An operand.
        a_len: `a`'s encoded length.
        b_len: `b`'s encoded length.
        call: Charged quadratically.

    Returns:
        `a · b`.

    Raises:
        KernelError: `CAPACITY` when the result exceeds the ceiling, and for a polynomial product too large to form; `LIMIT`.
    """
    var length = 0
    return _arith(impl, True, a, b, a_len, b_len, length, call)


def neg(impl: LiteralImpl, a: LiteralValue, a_len: Int, mut call: Call) raises KernelError -> LiteralValue:
    """Negate; the result is no longer than the operand.

    Args:
        impl: The implementation.
        a: The operand.
        a_len: Its encoded length.
        call: Charged linearly.

    Returns:
        `-a`.

    Raises:
        KernelError: `LIMIT`.
    """
    if impl == LiteralImpl.FORMAL_POLYNOMIAL:
        _polynomials(a, a)
        return LiteralValue(poly_neg(_read_poly(a).value, a_len, call))
    call.charge(literal_words(a_len))
    if impl == LiteralImpl.EXACT_INTEGER:
        _integers(a, a)
        return _owned_integer(-_read_integer_checked(a).value)
    var promoted = RationalForm(Rational(0))
    return _owned_rational(-_read_rational(a, promoted).value)


def inv(impl: LiteralImpl, a: LiteralValue, a_len: Int, mut call: Call) raises KernelError -> Optional[LiteralValue]:
    """Invert a rational; declines on 0, where the field laws are silent (L5).

    Args:
        impl: The implementation, `EXACT_RATIONAL`.
        a: The operand.
        a_len: Its encoded length.
        call: Charged linearly.

    Returns:
        `1/a`, or None for 0.

    Raises:
        KernelError: `INTERNAL` for the other kinds, which bind no `INV`; `LIMIT`.
    """
    if impl != LiteralImpl.EXACT_RATIONAL:
        raise KernelError(ErrorKind.INTERNAL, "INV is bound only by the rational kind")
    call.charge(literal_words(a_len))
    if is_zero(a):
        return None
    var promoted = RationalForm(Rational(0))
    ref q = _read_rational(a, promoted).value
    var result: Rational
    try:
        result = Rational(q.denominator(), q.numerator())
    except e:
        raise apn_error(e)
    return _owned_rational(result^)


def power(impl: LiteralImpl, a: LiteralValue, n: LiteralValue, a_len: Int, mut call: Call) raises KernelError -> Optional[LiteralValue]:
    """Raise to an integer power exactly where the power laws determine the value (L5).

    For the number kinds it evaluates for an integer `n` with
    `|n| ≤ POWER_LIMIT` when `a ≠ 0`, or `a = 0` and `n > 0`, and for
    `EXACT_INTEGER` only `n ≥ 0`. It declines before computing when `|n|`
    times the base's length exceeds the ceiling, a bound never below the
    result's length. For `FORMAL_POLYNOMIAL` the exponent is a value
    of the base kind, a rational, and it evaluates for every natural
    `n ≤ POWER_LIMIT`, `0⁰ = 1` among them (law Q7), declining as
    `poly_pow` says.

    Args:
        impl: The implementation.
        a: The base.
        n: The exponent: a value of the same kind, or of the base kind for a polynomial.
        a_len: The base's encoded length.
        call: Charged quadratically in the bound on the result; for a polynomial, by the products.

    Returns:
        `a^n`, or None where the operation declines.

    Raises:
        KernelError: `LIMIT`; `INTERNAL` when apn_mojo fails after the checks.
    """
    var exponent: Integer
    if impl == LiteralImpl.EXACT_INTEGER:
        _integers(a, n)
        exponent = _read_integer_checked(n).value.copy()
    else:
        var promoted = RationalForm(Rational(0))
        ref q = _read_rational(n, promoted).value
        if q.denominator() != 1:
            return None
        exponent = q.numerator()
    var converted = bounded_int(exponent, POWER_LIMIT)
    if not converted:
        return None
    var e = converted.value()
    if impl == LiteralImpl.FORMAL_POLYNOMIAL:
        _polynomials(a, a)
        if e < 0:
            return None
        var r = poly_pow(_read_poly(a).value, e, a_len, MAX_LITERAL_BYTES, call)
        if not r:
            return None
        return Optional(LiteralValue(r.take()))
    if is_zero(a) and e <= 0:
        return None
    if impl == LiteralImpl.EXACT_INTEGER and e < 0:
        return None
    var magnitude = e if e >= 0 else -e
    if magnitude != 0 and magnitude * a_len > MAX_LITERAL_BYTES:
        return None
    var bound = literal_words(magnitude * a_len)
    call.charge(bound * bound)
    var result: LiteralValue
    try:
        if impl == LiteralImpl.EXACT_INTEGER:
            result = _owned_integer(_read_integer_checked(a).value ** e)
        else:
            var promoted = RationalForm(Rational(0))
            result = _owned_rational(_read_rational(a, promoted).value ** Integer(e))
    except err:
        raise apn_error(err)
    return Optional(_ceiling(impl, result^))


def indet(i: LiteralValue, i_len: Int, mut call: Call) raises KernelError -> Optional[LiteralValue]:
    """Make the indeterminate `X_i` from a value of a polynomial kind's base: `INDET`.

    Args:
        i: A value of the base kind.
        i_len: Its encoded length.
        call: Charged linearly.

    Returns:
        `X_i` for an integer `i` with `|i| < 2⁶³`, and None, declining, otherwise.

    Raises:
        KernelError: `LIMIT`; `INTERNAL` for a polynomial operand, and when apn_mojo fails.
    """
    if i._value.isa[PolyForm]():
        raise KernelError(ErrorKind.INTERNAL, "a polynomial value as the argument of INDET")
    call.charge(literal_words(i_len))
    var promoted = RationalForm(Rational(0))
    var r = poly_indet(_read_rational(i, promoted).value)
    if not r:
        return None
    return Optional(LiteralValue(r.take()))


def coeff(c: LiteralValue, c_len: Int, mut call: Call) raises KernelError -> LiteralValue:
    """Make the constant polynomial `c` from a value of a polynomial kind's base: `COEFF` (K2.1); never declines.

    Args:
        c: A value of the base kind.
        c_len: Its encoded length.
        call: Charged linearly.

    Returns:
        The constant polynomial `c`.

    Raises:
        KernelError: `CAPACITY` when its encoding, a few bytes longer than `c`'s, exceeds the ceiling; `LIMIT`; `INTERNAL` for a polynomial operand.
    """
    if c._value.isa[PolyForm]():
        raise KernelError(ErrorKind.INTERNAL, "a polynomial value as the argument of COEFF")
    call.charge(literal_words(c_len))
    var promoted = RationalForm(Rational(0))
    return _ceiling(LiteralImpl.FORMAL_POLYNOMIAL, LiteralValue(poly_coeff(_read_rational(c, promoted).value)))


def _compare(impl: LiteralImpl, a: LiteralValue, b: LiteralValue, a_len: Int, b_len: Int, mut call: Call) raises KernelError -> Int:
    """Compare two numbers, equality first.

    Args:
        impl: The implementation, a number kind.
        a: An operand.
        b: An operand.
        a_len: `a`'s encoded length.
        b_len: `b`'s encoded length.
        call: Charged linearly.

    Returns:
        -1, 0, or 1 as `a < b`, `a = b`, or `a > b`.

    Raises:
        KernelError: `LIMIT`; `INTERNAL` for the polynomial kind, which has no order, and when apn_mojo fails.
    """
    if impl == LiteralImpl.FORMAL_POLYNOMIAL:
        raise KernelError(ErrorKind.INTERNAL, "the polynomial kind has no order")
    call.charge(literal_words(a_len) + literal_words(b_len))
    if impl == LiteralImpl.EXACT_INTEGER:
        _integers(a, b)
        ref x = _read_integer_checked(a).value
        ref y = _read_integer_checked(b).value
        if x == y:
            return 0
        return -1 if x < y else 1
    var promoted_a = RationalForm(Rational(0))
    var promoted_b = RationalForm(Rational(0))
    ref x = _read_rational(a, promoted_a).value
    ref y = _read_rational(b, promoted_b).value
    if x == y:
        return 0
    try:
        return -1 if x < y else 1
    except e:
        raise apn_error(e)


def less(impl: LiteralImpl, a: LiteralValue, b: LiteralValue, a_len: Int, b_len: Int, mut call: Call) raises KernelError -> Bool:
    """Decide `a < b`.

    Args:
        impl: The implementation, a number kind.
        a: An operand.
        b: An operand.
        a_len: `a`'s encoded length.
        b_len: `b`'s encoded length.
        call: Charged linearly.

    Returns:
        Whether `a < b`.

    Raises:
        KernelError: `LIMIT`; `INTERNAL` for the polynomial kind, and when apn_mojo fails.
    """
    return _compare(impl, a, b, a_len, b_len, call) < 0


def less_equal(impl: LiteralImpl, a: LiteralValue, b: LiteralValue, a_len: Int, b_len: Int, mut call: Call) raises KernelError -> Bool:
    """Decide `a ≤ b`.

    Args:
        impl: The implementation, a number kind.
        a: An operand.
        b: An operand.
        a_len: `a`'s encoded length.
        b_len: `b`'s encoded length.
        call: Charged linearly.

    Returns:
        Whether `a ≤ b`.

    Raises:
        KernelError: `LIMIT`; `INTERNAL` for the polynomial kind, and when apn_mojo fails.
    """
    return _compare(impl, a, b, a_len, b_len, call) <= 0


def equal(impl: LiteralImpl, a: LiteralValue, b: LiteralValue, a_len: Int, b_len: Int, mut call: Call) raises KernelError -> Bool:
    """Decide `a = b`; for polynomials, whether they are the same value, the caller declining when not.

    Args:
        impl: The implementation.
        a: An operand.
        b: An operand.
        a_len: `a`'s encoded length.
        b_len: `b`'s encoded length.
        call: Charged linearly.

    Returns:
        Whether `a = b`.

    Raises:
        KernelError: `LIMIT`; `INTERNAL` when apn_mojo fails.
    """
    if impl == LiteralImpl.FORMAL_POLYNOMIAL:
        _polynomials(a, b)
        call.charge(literal_words(a_len) + literal_words(b_len))
        return _read_poly(a).value == _read_poly(b).value
    return _compare(impl, a, b, a_len, b_len, call) == 0


def _fold_step(impl: LiteralImpl, multiply: Bool, mut acc: LiteralValue, b: LiteralValue,
               a_len: Int, b_len: Int, mut spare: PolyValue, mut call: Call) raises KernelError -> Int:
    var length = 0
    if impl == LiteralImpl.FORMAL_POLYNOMIAL and not multiply:
        _polynomials(acc, b)
        var unused = PolyValue()
        length = _poly_add_into[True, True](unused, _read_poly(acc).value, _read_poly(b).value, a_len, b_len, spare, call)
        swap(_read_poly(acc).value, spare)
        spare.terms.clear()
        if is_zero(acc) or is_one(acc):
            length = 1
        _check_ceiling(length)
    else:
        acc = _arith(impl, multiply, acc, b, a_len, b_len, length, call)
    return length


def fold(impl: LiteralImpl, multiply: Bool, values: List[LiteralValue], lengths: List[Int], mut call: Call) raises KernelError -> LiteralValue:
    """Combine the literal arguments of an `ADD` or `MUL` spine, in the order given (C1.1, step 3).

    Every intermediate result is checked against the ceiling, so the first
    one that exceeds it raises `CAPACITY`. With no values the result is the
    unit.

    Args:
        impl: The implementation.
        multiply: True for `MUL`, False for `ADD`.
        values: The values, in the spine's canonical order.
        lengths: Their encoded lengths.
        call: Charged per operation.

    Returns:
        The combined value.

    Raises:
        KernelError: `CAPACITY`; `LIMIT`.
    """
    var acc = unit_value(impl, multiply)
    var acc_len = 1
    var spare = PolyValue()
    for i in range(len(values)):
        acc_len = _fold_step(impl, multiply, acc, values[i], acc_len, lengths[i], spare, call)
    return acc^
