"""The Mojo client's hand-written exact values: apn numbers in the value encoding, and the kernel's literals.

The generated `exact` module uses these. An `Integer` crosses as a sign byte,
a u32 magnitude length and the little-endian magnitude (no trailing zero); a
`Rational` as its numerator and denominator; the custom records as
`bindings/core/jd_values.mojo` states. Importing this module compiles apn_mojo.
"""

from apn_mojo import Integer, Rational

from ._runtime import _Reader, _Writer, _sym_or_abort, _write_status
from .errors import LibError, LibErrorKind


def _enc_integer(mut w: _Writer, v: Integer):
    var mag = v.to_bytes()
    w.u8(UInt8(1) if v.sign() < 0 else UInt8(0))
    w.count(len(mag))
    for b in mag:
        w.u8(b)


def _dec_integer(mut r: _Reader) raises LibError -> Integer:
    var sign = r.u8()
    var mag = r.bytes(r.count())
    if len(mag) == 0:
        return Integer(0)
    return Integer.from_bytes(Span(mag), negative=sign == 1)


def _enc_rational(mut w: _Writer, v: Rational):
    _enc_integer(w, v.numerator())
    _enc_integer(w, v.denominator())


def _dec_rational(mut r: _Reader) raises LibError -> Rational:
    var n = _dec_integer(r)
    var d = _dec_integer(r)
    try:
        return Rational(n, d)
    except e:
        raise LibError(LibErrorKind.FORMAT, String("a rational from the core: ", e))


struct ComplexBall(Copyable):
    """An exact enclosure of a complex number, the clients' view of apn's `ComplexBall`: the real part lies within
    `real_rad` of `real_mid`, the imaginary part within `imag_rad` of `imag_mid`."""

    var real_mid: Rational
    var real_rad: Rational
    var imag_mid: Rational
    var imag_rad: Rational

    def __init__(out self, real_mid: Rational, real_rad: Rational, imag_mid: Rational, imag_rad: Rational):
        """The enclosure from its midpoints and radii."""
        self.real_mid = real_mid.copy()
        self.real_rad = real_rad.copy()
        self.imag_mid = imag_mid.copy()
        self.imag_rad = imag_rad.copy()


def _dec_complex_ball(mut r: _Reader) raises LibError -> ComplexBall:
    var a = _dec_rational(r)
    var b = _dec_rational(r)
    var c = _dec_rational(r)
    var d = _dec_rational(r)
    return ComplexBall(a, b, c, d)


def _write_value[name: StaticString](mut writer: Some[Writer], var w: _Writer):
    var err = 0
    var p = 0
    var n = 0
    var status = _sym_or_abort[name, Int32]()(w.address(), len(w.buf), Int(Pointer(to=p)), Int(Pointer(to=n)),
                                              Int(Pointer(to=err)))
    _ = w^
    _write_status(writer, status, err, p, n)


struct PolyTerm(Copyable, Equatable, Writable):
    """The kernel's `PolyTerm`: a monomial (indeterminate, exponent) list and a rational coefficient."""

    var monomial: List[Tuple[Int64, UInt32]]
    var coefficient: Rational

    def __init__(out self, var monomial: List[Tuple[Int64, UInt32]], var coefficient: Rational):
        """As the kernel's constructor."""
        self.monomial = monomial^
        self.coefficient = coefficient^

    def __eq__(self, other: Self) -> Bool:
        """Equal monomials and coefficients."""
        var a = _Writer()
        _enc_poly_term(a, self)
        var b = _Writer()
        _enc_poly_term(b, other)
        return a.buf == b.buf

    def write_to(self, mut writer: Some[Writer]):
        """Write the term as the kernel does (the core writes it)."""
        var w = _Writer()
        _enc_poly_term(w, self)
        _write_value["jd_poly_term_write"](writer, w^)


struct PolyValue(Copyable, Equatable, Writable):
    """The kernel's `PolyValue`: a list of terms."""

    var terms: List[PolyTerm]

    def __init__(out self):
        """The zero polynomial."""
        self.terms = List[PolyTerm]()

    def __init__(out self, var terms: List[PolyTerm]):
        """As the kernel's constructor."""
        self.terms = terms^

    def __eq__(self, other: Self) -> Bool:
        """Equal terms."""
        var a = _Writer()
        _enc_poly_value(a, self)
        var b = _Writer()
        _enc_poly_value(b, other)
        return a.buf == b.buf

    def write_to(self, mut writer: Some[Writer]):
        """Write the polynomial as the kernel does (the core writes it)."""
        var w = _Writer()
        _enc_poly_value(w, self)
        _write_value["jd_poly_value_write"](writer, w^)


def _enc_poly_term(mut w: _Writer, t: PolyTerm):
    w.count(len(t.monomial))
    for m in t.monomial:
        w.int(Int(m[0]))
        w.u32(m[1])
    _enc_rational(w, t.coefficient)


def _dec_poly_term(mut r: _Reader) raises LibError -> PolyTerm:
    var mono = List[Tuple[Int64, UInt32]]()
    for _ in range(r.count()):
        var x = Int64(r.int())
        var e = r.u32()
        mono.append((x, e))
    var c = _dec_rational(r)
    return PolyTerm(mono^, c^)


def _enc_poly_value(mut w: _Writer, v: PolyValue):
    w.count(len(v.terms))
    for t in v.terms:
        _enc_poly_term(w, t)


def _dec_poly_value(mut r: _Reader) raises LibError -> PolyValue:
    var terms = List[PolyTerm]()
    for _ in range(r.count()):
        terms.append(_dec_poly_term(r))
    return PolyValue(terms^)


struct LiteralValue(Copyable, Writable):
    """The kernel's `LiteralValue`: an exact integer, an exact rational or a formal polynomial."""

    var _tag: UInt8
    var _integer: Integer
    var _rational: Rational
    var _polynomial: PolyValue

    def __init__(out self, value: Integer):
        """An exact integer."""
        self._tag = 1
        self._integer = value.copy()
        self._rational = Rational(0)
        self._polynomial = PolyValue()

    def __init__(out self, value: Rational):
        """An exact rational."""
        self._tag = 2
        self._integer = Integer(0)
        self._rational = value.copy()
        self._polynomial = PolyValue()

    def __init__(out self, var value: PolyValue):
        """A formal polynomial."""
        self._tag = 3
        self._integer = Integer(0)
        self._rational = Rational(0)
        self._polynomial = value^

    def is_integer(self) -> Bool:
        """Whether the value is an integer."""
        return self._tag == 1

    def is_polynomial(self) -> Bool:
        """Whether the value is a polynomial."""
        return self._tag == 3

    def integer(self) raises LibError -> Integer:
        """The integer; `SHAPE` for another form."""
        if self._tag != 1:
            raise LibError(LibErrorKind.SHAPE, "the literal value is not an integer")
        return self._integer.copy()

    def rational(self) raises LibError -> Rational:
        """The rational, or the integer as a rational (as the kernel's); `SHAPE` for a polynomial."""
        if self._tag == 1:
            return Rational(self._integer)
        if self._tag != 2:
            raise LibError(LibErrorKind.SHAPE, "the literal value is a polynomial, not a rational")
        return self._rational.copy()

    def polynomial(self) raises LibError -> PolyValue:
        """The polynomial; `SHAPE` for another form."""
        if self._tag != 3:
            raise LibError(LibErrorKind.SHAPE, "the literal value is not a polynomial")
        return self._polynomial.copy()

    def write_to(self, mut writer: Some[Writer]):
        """Write the value as the kernel does (the core writes it)."""
        var w = _Writer()
        _enc_literal_value(w, self)
        _write_value["jd_literal_value_write"](writer, w^)


def _enc_literal_value(mut w: _Writer, v: LiteralValue):
    w.u8(v._tag)
    if v._tag == 1:
        _enc_integer(w, v._integer)
    elif v._tag == 2:
        _enc_rational(w, v._rational)
    else:
        _enc_poly_value(w, v._polynomial)


def _dec_literal_value(mut r: _Reader) raises LibError -> LiteralValue:
    var tag = r.u8()
    if tag == 1:
        return LiteralValue(_dec_integer(r))
    if tag == 2:
        return LiteralValue(_dec_rational(r))
    if tag == 3:
        return LiteralValue(_dec_poly_value(r))
    raise LibError(LibErrorKind.FORMAT, String("a literal value from the core with tag ", tag))
