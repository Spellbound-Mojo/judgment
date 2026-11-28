"""C1.4, law-determined literal evaluation, the actual-result size ceiling: the size ceiling on actual results, the power bound, fold order, and kind checks.

The cases and their expected values are those of the reference's
`self_test` (tests/reference/literal_reference.py), with literals up to the
ceiling of 2^20 bytes.
"""
from apn_mojo import Integer, Rational
from support.check import Checker
from judgment_core import ErrorKind, KernelError, Limits
from judgment_core.limits import Call
from judgment_core.literals import (
    MAX_LITERAL_BYTES, POWER_LIMIT, LiteralImpl, LiteralValue, add, check_kind, decode, encoded_length, fold, inv, mul,
    power,
)

comptime INT = LiteralImpl.EXACT_INTEGER
comptime RAT = LiteralImpl.EXACT_RATIONAL


def two_to(k: Int) raises -> Integer:
    """2^k."""
    return Integer(2) ** k


def same(a: LiteralValue, b: Integer) raises -> Bool:
    """Compare a value with an integer."""
    var q = a.rational()
    return q.denominator() == 1 and q.numerator() == b


def capacity_add(impl: LiteralImpl, a: LiteralValue, b: LiteralValue) raises -> Bool:
    """Whether a + b raises CAPACITY."""
    var call = Call(Limits(), 0)
    try:
        _ = add(impl, a, b, encoded_length(impl, a), encoded_length(impl, b), call)
    except e:
        return e.kind == ErrorKind.CAPACITY
    return False


def run() raises:
    """Run the test's checks."""
    var c = Checker("test_literal_ceiling")
    var call = Call(Limits(), 0)

    # The power bound: |n| times the base's length, checked before computing.
    var base = LiteralValue(two_to(8 * 1024 - 1))
    var base_len = encoded_length(INT, base)
    c.equal_int(base_len, 1025, "a 1,025-byte integer literal")
    c.check(Bool(power(INT, base, LiteralValue(Integer(1023)), base_len, call)), "1,048,575 bytes of bound: evaluated")
    c.check(not power(INT, base, LiteralValue(Integer(1024)), base_len, call), "1,049,600 bytes of bound: declined")
    var two = LiteralValue(Integer(2))
    var p = power(INT, two, LiteralValue(Integer(POWER_LIMIT)), 2, call)
    c.check(Bool(p) and same(p.value(), two_to(POWER_LIMIT)), "2^4096")
    c.check(not power(INT, two, LiteralValue(Integer(POWER_LIMIT + 1)), 2, call), "2^4097 declines")

    # Addition and multiplication check the actual result.
    var a = two_to(8 * 600 * 1024)
    var a_plus = a + Integer(2)
    var r = add(INT, LiteralValue(a), two, encoded_length(INT, LiteralValue(a)), 2, call)
    c.check(same(r, a_plus), "a 600 KB literal plus 2, integer kind")
    r = add(RAT, LiteralValue(Rational(a)), LiteralValue(Rational(2)), encoded_length(RAT, LiteralValue(Rational(a))), 2, call)
    c.check(same(r, a_plus), "a 600 KB literal plus 2, rational kind")
    var b = two_to(8 * 900 * 1024)
    var minus_b = -b
    r = add(INT, LiteralValue(b), LiteralValue(minus_b), encoded_length(INT, LiteralValue(b)), encoded_length(INT, LiteralValue(minus_b)), call)
    c.check(same(r, Integer(0)), "b + (-b) = 0 for a 900 KB b")
    var top = two_to(8 * (MAX_LITERAL_BYTES - 1)) - Integer(1)
    c.equal_int(encoded_length(INT, LiteralValue(top)), MAX_LITERAL_BYTES, "an integer literal exactly at the ceiling")
    r = add(INT, LiteralValue(top), LiteralValue(Integer(-1)), MAX_LITERAL_BYTES, 2, call)
    c.check(same(r, top - Integer(1)), "top - 1 is within the ceiling")
    c.check(capacity_add(INT, LiteralValue(top), LiteralValue(Integer(1))), "top + 1 raises CAPACITY")
    var half = two_to(8 * 524288 - 1)
    var half_len = encoded_length(INT, LiteralValue(half))
    try:
        _ = mul(INT, LiteralValue(half), LiteralValue(half), half_len, half_len, call)
        c.fail("half * half must raise CAPACITY")
    except e:
        c.error_kind(e.kind, ErrorKind.CAPACITY, "half * half")
    var inverse = Rational(Integer(1), half)
    r = mul(RAT, LiteralValue(Rational(half)), LiteralValue(inverse), encoded_length(RAT, LiteralValue(Rational(half))), encoded_length(RAT, LiteralValue(inverse)), call)
    c.check(same(r, Integer(1)), "half * (1/half) = 1")

    # A fold checks every intermediate result, so the order matters.
    var tops: List[LiteralValue] = [LiteralValue(top), LiteralValue(top), LiteralValue(-top)]
    var lens: List[Int] = [MAX_LITERAL_BYTES, MAX_LITERAL_BYTES, MAX_LITERAL_BYTES]
    try:
        _ = fold(INT, False, tops, lens, call)
        c.fail("top + top - top must raise CAPACITY")
    except e:
        c.error_kind(e.kind, ErrorKind.CAPACITY, "fold [top, top, -top]")
    var tops2: List[LiteralValue] = [LiteralValue(top), LiteralValue(-top), LiteralValue(top)]
    c.check(same(fold(INT, False, tops2, lens, call), top), "fold [top, -top, top] = top")
    var none = List[LiteralValue]()
    var no_lens = List[Int]()
    c.check(same(fold(RAT, True, none, no_lens, call), Integer(1)) and same(fold(INT, False, none, no_lens, call), Integer(0)), "empty folds give the units")

    # Kinds and budgets.
    var a_half = LiteralValue(Rational(1, 2))
    try:
        check_kind(INT, a_half)
        c.fail("a rational for the integer kind must raise")
    except e:
        c.error_kind(e.kind, ErrorKind.ENCODING, "a rational for the integer kind")
    try:
        _ = inv(INT, two, 2, call)
        c.fail("INV of the integer kind must raise")
    except e:
        c.error_kind(e.kind, ErrorKind.INTERNAL, "INV of the integer kind")
    var oversized = List[UInt8](length=MAX_LITERAL_BYTES + 1, fill=1)
    try:
        _ = decode(INT, Span(oversized))
        c.fail("an encoding past the ceiling must raise")
    except e:
        c.error_kind(e.kind, ErrorKind.CAPACITY, "decoding past the ceiling")
    var small = Limits()
    small.steps = 10
    var tight = Call(small, 0)
    try:
        _ = mul(INT, LiteralValue(a), LiteralValue(a), encoded_length(INT, LiteralValue(a)), encoded_length(INT, LiteralValue(a)), tight)
        c.fail("a large product under a small budget must raise")
    except e:
        c.error_kind(e.kind, ErrorKind.LIMIT, "a large product under a small budget")
    c.finish()


def main() raises:
    run()
