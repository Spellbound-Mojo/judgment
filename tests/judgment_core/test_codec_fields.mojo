"""Literal field widths, append offsets, signed indices, and malformed length errors."""
from apn_mojo import Integer, Rational
from judgment_core import ErrorKind, PolyTerm, PolyValue
from judgment_core.codec import rational_from_bytes, rational_into
from judgment_core.poly import poly_from_bytes, poly_into
from support.check import Checker
from support.vectors import hex_of, parse_bytes


def run() raises:
    """Check hand-written byte encodings, including every truncation of one polynomial."""
    var c = Checker("test_codec_fields")
    var q = Rational(Integer(-257), Integer(3))
    var data: List[UInt8] = [0xA5, 0x5A]
    rational_into(q, data)
    c.check(hex_of(data) == "a55a0300000001010103", "rational length patched after an existing prefix")
    c.check(rational_from_bytes(Span(data)[2:]) == q, "negative rational decoded after prefix")
    var pairs: List[Tuple[Int64, UInt32]] = [(Int64.MIN, UInt32.MAX), (Int64(-1), UInt32(1)), (Int64.MAX, UInt32(2))]
    var p = PolyValue()
    p.terms.append(PolyTerm(pairs^, q))
    var expected = parse_bytes("01000000030000000000000000000080ffffffffffffffffffffffff01000000ffffffffffffff7f02000000080000000300000001010103")
    c.check(poly_from_bytes(Span(expected)) == p, "signed index extremes and maximum exponent decode")
    data = [0xA5, 0x5A]
    poly_into(p, data)
    c.check(hex_of(data) == String("a55a", hex_of(expected)), "polynomial coefficient length patched after prefix")
    for end in range(len(expected)):
        try:
            _ = poly_from_bytes(Span(expected)[:end])
            c.fail(String("truncation at ", end, " accepted"))
        except e:
            c.error_kind(e.kind, ErrorKind.ENCODING, "truncated polynomial")
    for length in ["00000000", "00000080", "ffffffff"]:
        var bad = parse_bytes(String(length, "0001"))
        try:
            _ = rational_from_bytes(Span(bad))
            c.fail("out-of-range rational numerator length accepted")
        except e:
            c.error_kind(e.kind, ErrorKind.ENCODING, "bad rational length")
            c.check(e.message == "a rational encoding's numerator length is out of range", "rational length error precedence")
    var short: List[UInt8] = [0, 0, 0]
    try:
        _ = poly_from_bytes(Span(short))
        c.fail("short polynomial accepted")
    except e:
        c.check(e.message == "a polynomial encoding that ends too early", "polynomial short-field message")
    c.finish()


def main() raises:
    run()
