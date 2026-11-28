"""The values of the literal kinds: `LiteralImpl`, `LiteralValue`, and the formal polynomials `PolyValue` of `PolyTerm`s (C1.4, K2.1, Definitions P-1 and P-2).

A leaf of the kernel's modules: the data records, caches, and public
value types hold literal values without depending on the kinds'
arithmetic, which is in `literals.mojo` and `poly.mojo`.
"""
from apn_mojo import Integer, Rational

from fp.adt import Cases, Choice, Data, Value
from fp.matching import `match` as _match

from .codec import encoding_error
from .errors import ErrorKind, KernelError


struct PolyTerm(Copyable, Equatable, Writable):
    """A term of a formal polynomial: a monomial and its nonzero rational coefficient."""

    var monomial: List[Tuple[Int64, UInt32]]
    """The monomial's (index, exponent) pairs: indices strictly increasing, exponents at least 1; none for a constant term."""
    var coefficient: Rational
    """The coefficient, nonzero."""

    def __init__(out self, var monomial: List[Tuple[Int64, UInt32]], var coefficient: Rational):
        """Make a term.

        Args:
            monomial: The monomial's pairs.
            coefficient: The coefficient.
        """
        self.monomial = monomial^
        self.coefficient = coefficient^

    def __eq__(self, other: Self) -> Bool:
        """Compare two terms.

        Args:
            other: The term to compare with.

        Returns:
            True when the monomials and the coefficients are equal.
        """
        return compare_monomials(self.monomial, other.monomial) == 0 and self.coefficient == other.coefficient

    def write_to(self, mut writer: Some[Writer]):
        """Write the term: its coefficient, then `*X[i]^e` for each pair, the exponent omitted when it is 1.

        Args:
            writer: The writer to write to.
        """
        writer.write(self.coefficient)
        for p in self.monomial:
            writer.write("*X[", p[0], "]")
            if p[1] != 1:
                writer.write("^", p[1])


struct PolyValue(Copyable, Equatable, Writable):
    """A formal polynomial with rational coefficients: a value of the `FORMAL_POLYNOMIAL` kind.

    The kernel accepts a value only in canonical form (`check_poly`).
    """

    var terms: List[PolyTerm]
    """The terms, in strictly increasing monomial order, none with a zero coefficient; none for the zero polynomial."""

    def __init__(out self):
        """Make the zero polynomial."""
        self.terms = List[PolyTerm]()

    def __init__(out self, var terms: List[PolyTerm]):
        """Make a polynomial from terms already in canonical form.

        Args:
            terms: The terms.
        """
        self.terms = terms^

    @staticmethod
    def constant(c: Rational) -> PolyValue:
        """Make a constant polynomial.

        Args:
            c: The constant.

        Returns:
            `c`: no term for 0.
        """
        var out = PolyValue()
        if c:
            out.terms.append(PolyTerm(List[Tuple[Int64, UInt32]](), c.copy()))
        return out^

    @staticmethod
    def indeterminate(index: Int64) -> PolyValue:
        """Make an indeterminate.

        Args:
            index: Its index.

        Returns:
            `X_index`.
        """
        var monomial: List[Tuple[Int64, UInt32]] = [(index, UInt32(1))]
        var out = PolyValue()
        out.terms.append(PolyTerm(monomial^, Rational(1)))
        return out^

    def __eq__(self, other: Self) -> Bool:
        """Compare two polynomials term by term.

        Args:
            other: The polynomial to compare with.

        Returns:
            True when they have the same terms.
        """
        if len(self.terms) != len(other.terms):
            return False
        for i in range(len(self.terms)):
            if not (self.terms[i] == other.terms[i]):
                return False
        return True

    def write_to(self, mut writer: Some[Writer]):
        """Write the polynomial as a sum of its terms, or `0`.

        Args:
            writer: The writer to write to.
        """
        if len(self.terms) == 0:
            writer.write("0")
            return
        for i in range(len(self.terms)):
            if i > 0:
                writer.write(" + ")
            writer.write(self.terms[i])


@always_inline
def compare_monomials(a: List[Tuple[Int64, UInt32]], b: List[Tuple[Int64, UInt32]]) -> Int:
    """Compare two monomials pair by pair, a proper prefix first (Definition P-2).

    Args:
        a: A monomial.
        b: Another.

    Returns:
        -1, 0, or 1.
    """
    for i in range(min(len(a), len(b))):
        if a[i][0] != b[i][0]:
            return -1 if a[i][0] < b[i][0] else 1
        if a[i][1] != b[i][1]:
            return -1 if a[i][1] < b[i][1] else 1
    if len(a) == len(b):
        return 0
    return -1 if len(a) < len(b) else 1


def check_poly(v: PolyValue) raises KernelError:
    """Check that a polynomial is in canonical form.

    Args:
        v: The polynomial.

    Raises:
        KernelError: `ENCODING` for a zero coefficient, an exponent of 0, indices out of order, or terms out of order.
    """
    for t in range(len(v.terms)):
        ref term = v.terms[t]
        if not term.coefficient:
            raise encoding_error("a polynomial term with a zero coefficient")
        for i in range(len(term.monomial)):
            if term.monomial[i][1] == 0:
                raise encoding_error("a monomial with an exponent of 0")
            if i > 0 and term.monomial[i][0] <= term.monomial[i - 1][0]:
                raise encoding_error("a monomial whose indices do not increase")
        if t > 0 and compare_monomials(v.terms[t - 1].monomial, term.monomial) >= 0:
            raise encoding_error("polynomial terms out of order")


def poly_is_zero(v: PolyValue) -> Bool:
    """Tell whether a polynomial is 0.

    Args:
        v: A canonical polynomial.

    Returns:
        True for 0.
    """
    return len(v.terms) == 0


def poly_is_one(v: PolyValue) -> Bool:
    """Tell whether a polynomial is 1.

    Args:
        v: A canonical polynomial.

    Returns:
        True for 1.
    """
    return len(v.terms) == 1 and len(v.terms[0].monomial) == 0 and v.terms[0].coefficient == 1


@fieldwise_init
struct LiteralImpl(Equatable, ImplicitlyCopyable, Writable):
    """A literal implementation of the kernel."""

    var code: UInt8
    """The implementation's number; compare with `==`."""

    comptime EXACT_INTEGER = LiteralImpl(1)
    """Integers: apn_mojo `Integer`."""
    comptime EXACT_RATIONAL = LiteralImpl(2)
    """Rationals: apn_mojo `Rational`; adds `INV`."""
    comptime FORMAL_POLYNOMIAL = LiteralImpl(3)
    """Polynomials with rational coefficients: `PolyValue`; adds `INDET` and `COEFF`, over a base kind."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two implementations.

        Args:
            other: The implementation to compare with.

        Returns:
            True when they are the same.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the implementation's name.

        Args:
            writer: The writer to write to.
        """
        if self == LiteralImpl.EXACT_INTEGER:
            writer.write("EXACT_INTEGER")
        elif self == LiteralImpl.EXACT_RATIONAL:
            writer.write("EXACT_RATIONAL")
        elif self == LiteralImpl.FORMAL_POLYNOMIAL:
            writer.write("FORMAL_POLYNOMIAL")
        else:
            writer.write("UNKNOWN")


@fieldwise_init
struct IntegerForm(Copyable):
    """A `LiteralValue` given as an `Integer`."""

    var value: Integer
    """The integer."""


@fieldwise_init
struct RationalForm(Copyable):
    """A `LiteralValue` given as a `Rational`."""

    var value: Rational
    """The rational."""


@fieldwise_init
struct PolyForm(Copyable):
    """A `LiteralValue` given as a `PolyValue`."""

    var value: PolyValue
    """The polynomial."""


struct LiteralForm(Data):
    """The forms a `LiteralValue` is given in: a closed sum, matched exhaustively."""

    comptime Layer[R: Value] = Cases[IntegerForm, RationalForm, PolyForm]
    """The constructors.

    Parameters:
        R: The recursive position, unused: the type is not recursive.
    """


struct LiteralValue(Copyable, Writable):
    """A literal's value: an apn_mojo `Integer` or `Rational`, or a `PolyValue`."""

    var _value: Choice[LiteralForm]
    """The value, in the form it was given: only that form's payload is stored."""

    @implicit
    def __init__(out self, value: Integer):
        """Make an integer value.

        Args:
            value: The integer.
        """
        self._value = IntegerForm(value.copy())

    @implicit
    def __init__(out self, value: Rational):
        """Make a rational value.

        Args:
            value: The rational.
        """
        self._value = RationalForm(value.copy())

    @implicit
    def __init__(out self, var value: PolyValue):
        """Make a polynomial value; the kernel accepts it only in canonical form (`check_kind`).

        Args:
            value: The polynomial.
        """
        self._value = PolyForm(value^)

    def __init__(out self, *, var form: Choice[LiteralForm]):
        """Make a value from its stored form, moving the payload in.

        Args:
            form: The form and its payload.
        """
        self._value = form^

    def is_integer(self) -> Bool:
        """Tell whether the value was given as an `Integer`.

        Returns:
            True for an `Integer`.
        """
        return self._value.isa[IntegerForm]()

    def is_polynomial(self) -> Bool:
        """Tell whether the value was given as a `PolyValue`.

        Returns:
            True for a `PolyValue`.
        """
        return self._value.isa[PolyForm]()

    def integer(self) raises KernelError -> Integer:
        """Read an `Integer` value.

        Returns:
            The integer.

        Raises:
            KernelError: `ENCODING` when the value is a `Rational` or a `PolyValue`.
        """
        return _read_integer(self).value.copy()

    def rational(self) raises KernelError -> Rational:
        """Read the value as a `Rational`.

        Returns:
            The rational, or the integer as a rational.

        Raises:
            KernelError: `ENCODING` when the value is a `PolyValue`.
        """
        var promoted = RationalForm(Rational(0))
        return _read_rational(self, promoted).value.copy()

    def polynomial(self) raises KernelError -> PolyValue:
        """Read a `PolyValue`.

        Returns:
            The polynomial.

        Raises:
            KernelError: `ENCODING` when the value is an `Integer` or a `Rational`.
        """
        if not self._value.isa[PolyForm]():
            raise encoding_error("an integer or rational value where a polynomial is required")
        return self._value[PolyForm].value.copy()

    def write_to(self, mut writer: Some[Writer]):
        """Write the value: a number in decimal, a polynomial as a sum of terms.

        Args:
            writer: The writer to write to.
        """
        writer.write(_match(self._value,
            lambda (f: IntegerForm) -> String: String(f.value),
            lambda (f: RationalForm) -> String: String(f.value),
            lambda (f: PolyForm) -> String: String(f.value)))


def _owned_integer(var value: Integer) -> LiteralValue:
    # Fresh internal results move their payload in; public constructors keep
    # their borrowing/copying contract.
    return LiteralValue(form=IntegerForm(value^))


def _owned_rational(var value: Rational) -> LiteralValue:
    return LiteralValue(form=RationalForm(value^))


def _read_integer(value: LiteralValue) raises KernelError -> ref [value._value._value] IntegerForm:
    if not value._value.isa[IntegerForm]():
        raise encoding_error("a rational or polynomial value where an integer is required")
    return value._value[IntegerForm]


def _read_rational(value: LiteralValue, mut promoted: RationalForm) raises KernelError -> ref [value._value._value, promoted] RationalForm:
    # Integer-form values are legal for the rational kind. Keep their promoted
    # value in caller-owned storage for exactly as long as its borrow is used.
    if value._value.isa[IntegerForm]():
        promoted.value = Rational(value._value[IntegerForm].value)
        return promoted
    if not value._value.isa[RationalForm]():
        raise encoding_error("a polynomial value where a rational is required")
    return value._value[RationalForm]


def _read_poly(ref value: LiteralValue) -> ref [value._value._value] PolyForm:
    # Only after `_polynomials` or `check_kind` established the form.
    debug_assert(value._value.isa[PolyForm](), "a polynomial read of another form")
    return value._value[PolyForm]


def _read_integer_checked(value: LiteralValue) -> ref [value._value._value] IntegerForm:
    # Only after `_integers` established the form.
    debug_assert(value._value.isa[IntegerForm](), "an integer read of another form")
    return value._value[IntegerForm]
