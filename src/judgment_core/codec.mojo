"""The byte codec of the exact literal kinds: integers and rationals.

Canonical encodings shared by the integer and rational kinds and by the
coefficients of the formal-polynomial kind (K2.1). An integer is a sign
byte, 0 or 1, then its magnitude, little-endian, without trailing zero
bytes; a rational is its numerator's encoding, prefixed by its length in
four little-endian bytes, then its denominator's magnitude. apn_mojo reads
and writes magnitudes with `from_bytes` and `to_bytes`, in time linear in
their length; it raises plain `Error`, which is wrapped here: decoding
errors become `ENCODING`, and an arithmetic error after the size checks,
which make them impossible, becomes `INTERNAL` (K1.1).
"""
from apn_mojo import Integer, Rational

from .errors import ErrorKind, KernelError

comptime MAX_LITERAL_BYTES = 1 << 20
"""The ceiling on a literal's encoding, in bytes."""
comptime POWER_LIMIT = 4096
"""The largest exponent magnitude `POW` evaluates."""


def apn_error(e: Error) -> KernelError:
    """Wrap an apn_mojo error that the size checks should have made impossible.

    Args:
        e: The error.

    Returns:
        An `INTERNAL` kernel error.
    """
    return KernelError(ErrorKind.INTERNAL, String("apn_mojo: ", e))


def encoding_error(message: String) -> KernelError:
    """Make an encoding error.

    Args:
        message: What is wrong.

    Returns:
        An `ENCODING` kernel error.
    """
    return KernelError(ErrorKind.ENCODING, message)


def read_le[width: Int](data: Span[UInt8, _], at: Int) -> UInt64:
    """Read a fixed-width little-endian field after the caller checks its bounds.

    Parameters:
        width: Four or eight bytes.

    Args:
        data: The encoding; format validation remains with its decoder.
        at: The start of a complete field within `data`.

    Returns:
        The unsigned bit pattern, without sign extension.
    """
    comptime assert width == 4 or width == 8, "literal fields are four or eight bytes"
    var value: UInt64 = 0
    for i in range(width):
        value |= UInt64(data[at + i]) << UInt64(8 * i)
    return value


def write_le[width: Int](mut out: List[UInt8], at: Int, value: UInt64):
    """Overwrite a complete little-endian field already reserved by the caller.

    Parameters:
        width: Four or eight bytes.

    Args:
        out: The encoding with room for the entire field.
        at: The start of the reserved field.
        value: The unsigned bit pattern; its low `width` bytes are written.
    """
    comptime assert width == 4 or width == 8, "literal fields are four or eight bytes"
    for i in range(width):
        out[at + i] = UInt8((value >> UInt64(8 * i)) & 0xFF)


def append_le[width: Int](mut out: List[UInt8], value: UInt64):
    """Append a fixed-width little-endian field.

    Parameters:
        width: Four or eight bytes.

    Args:
        out: The encoding to append to.
        value: The unsigned bit pattern; its low `width` bytes are written.
    """
    comptime assert width == 4 or width == 8, "literal fields are four or eight bytes"
    # Append directly: resizing then overwriting adds work in literal encoding.
    for i in range(width):
        out.append(UInt8((value >> UInt64(8 * i)) & 0xFF))


def magnitude_length(value: Integer) -> Int:
    """Count the bytes of `|value|` without trailing zero bytes.

    Args:
        value: The integer.

    Returns:
        The byte count; 0 for zero.
    """
    return (value.magnitude_bit_length() + 7) // 8


def integer_from_magnitude(data: Span[UInt8, _], negative: Bool) raises KernelError -> Integer:
    """Read a little-endian magnitude without trailing zero bytes, with apn_mojo's `from_bytes`, in time linear in its length.

    Args:
        data: The bytes; none for zero.
        negative: Whether to negate the result.

    Returns:
        The integer.

    Raises:
        KernelError: `ENCODING` for a trailing zero byte.
    """
    if len(data) == 0:
        return Integer(0)
    if data[len(data) - 1] == 0:
        raise encoding_error("a magnitude with a trailing zero byte")
    return Integer.from_bytes(data, negative=negative)


def integer_into(value: Integer, mut out: List[UInt8]) raises KernelError:
    """Append an integer's encoding: a sign byte, then the magnitude.

    Args:
        value: The integer.
        out: The list to append to.

    Raises:
        KernelError: `INTERNAL` when apn_mojo fails.
    """
    out.append(UInt8(1) if value.sign() < 0 else UInt8(0))
    out.extend(Span(value.to_bytes()))


def integer_from_bytes(data: Span[UInt8, _]) raises KernelError -> Integer:
    """Decode an integer encoding, checking that it is canonical.

    Args:
        data: The encoding.

    Returns:
        The integer.

    Raises:
        KernelError: `ENCODING` for a bad sign byte, a negative zero, or a trailing zero byte.
    """
    if len(data) == 0 or data[0] > 1:
        raise encoding_error("an integer encoding needs a sign byte of 0 or 1")
    if data[0] == 1 and len(data) == 1:
        raise encoding_error("negative zero")
    return integer_from_magnitude(data[1:], data[0] == 1)


def integer_length(value: Integer) -> Int:
    """Measure an integer's encoding.

    Args:
        value: The integer.

    Returns:
        The length in bytes: the sign byte and the magnitude.
    """
    return 1 + magnitude_length(value)


def rational_into(q: Rational, mut out: List[UInt8]) raises KernelError:
    """Append a rational's encoding: the numerator's length in four little-endian bytes, the numerator, the denominator's magnitude.

    Args:
        q: The rational, reduced, with a positive denominator.
        out: The list to append to.

    Raises:
        KernelError: `INTERNAL` when apn_mojo fails.
    """
    # The numerator's length goes first, written once it is known.
    var start = len(out)
    append_le[4](out, 0)
    integer_into(q.numerator(), out)
    var length = len(out) - start - 4
    write_le[4](out, start, UInt64(length))
    out.extend(Span(q.denominator().to_bytes()))


def rational_from_bytes(data: Span[UInt8, _]) raises KernelError -> Rational:
    """Decode a rational encoding, checking that it is canonical.

    Args:
        data: The encoding.

    Returns:
        The rational.

    Raises:
        KernelError: `ENCODING` for a short encoding, a numerator length out of range, a non-canonical part, a zero denominator, or a fraction that is not reduced.
    """
    if len(data) < 5:
        raise encoding_error("a rational encoding has at least 5 bytes")
    var length = Int(read_le[4](data, 0))
    if length < 1 or 4 + length >= len(data):
        raise encoding_error("a rational encoding's numerator length is out of range")
    var numerator = integer_from_bytes(data[4 : 4 + length])
    var denominator = integer_from_magnitude(data[4 + length :], False)
    var q: Rational
    try:
        q = Rational(numerator, denominator)
    except e:
        raise encoding_error(String("apn_mojo: ", e))
    if q.numerator() != numerator or q.denominator() != denominator:
        raise encoding_error("a rational encoding that is not reduced")
    return q^


def rational_length(q: Rational) -> Int:
    """Measure a rational's encoding (`rational_into`).

    Args:
        q: The rational.

    Returns:
        The length in bytes.
    """
    return 4 + integer_length(q.numerator()) + magnitude_length(q.denominator())
