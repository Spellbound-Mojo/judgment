"""Literal budgets and bounded integer conversions retain their exact boundaries."""
from apn_mojo import Integer, Rational
from judgment_core import ErrorKind, Limits, LiteralImpl, LiteralValue
from judgment_core.limits import Call
from judgment_core.literals import neg, power
from judgment_core.poly import poly_indet, poly_neg
from judgment_core.literal_values import PolyValue
from support.check import Checker


def run() raises:
    """Check hand-calculated word charges, exponent refusal, and signed index limits."""
    var c = Checker("test_literal_numeric")
    # The cost includes a word even at an exact multiple of eight bytes.
    var sizes: List[Int] = [0, 1, 7, 8, 9, 15, 16, 17]
    var charges: List[Int] = [1, 1, 1, 2, 2, 2, 3, 3]
    for i in range(len(sizes)):
        var call = Call(Limits(UInt64(charges[i]), UInt64.MAX), 0)
        _ = neg(LiteralImpl.EXACT_INTEGER, LiteralValue(Integer(1)), sizes[i], call)
        c.equal(call.budget.remaining, 0, "integer exact word charge")
        var poly_call = Call(Limits(UInt64(charges[i]), UInt64.MAX), 0)
        _ = poly_neg(PolyValue.constant(Rational(1)), sizes[i], poly_call)
        c.equal(poly_call.budget.remaining, 0, "polynomial exact word charge")
        var short = Call(Limits(UInt64(charges[i] - 1), UInt64.MAX), 0)
        try:
            _ = neg(LiteralImpl.EXACT_INTEGER, LiteralValue(Integer(1)), sizes[i], short)
            c.fail("short word budget accepted")
        except e:
            c.error_kind(e.kind, ErrorKind.LIMIT, "short word budget")
    for n in [-4097, -4096, -1, 0, 1, 4096, 4097]:
        var call = Call(Limits(), 0)
        var result = power(LiteralImpl.EXACT_RATIONAL, LiteralValue(Rational(1)), LiteralValue(Integer(n)), 6, call)
        c.check(Bool(result) == (n >= -4096 and n <= 4096), String("rational exponent ", n))
        if result:
            c.check(result.value().rational() == Rational(1), "one to every accepted power is one")
        var integer = power(LiteralImpl.EXACT_INTEGER, LiteralValue(Integer(1)), LiteralValue(Integer(n)), 2, call)
        c.check(Bool(integer) == (n >= 0 and n <= 4096), String("integer exponent ", n))
    var zero_budget = Call(Limits(0, UInt64.MAX), 0)
    c.check(not power(LiteralImpl.EXACT_RATIONAL, LiteralValue(Rational(1)), LiteralValue(Rational(1, 2)), 6, zero_budget), "fractional exponent declines before charging")
    c.check(not power(LiteralImpl.EXACT_INTEGER, LiteralValue(Integer(1)), LiteralValue(Integer("18446744073709551616")), 2, zero_budget), "huge exponent declines before machine conversion")
    c.check(not power(LiteralImpl.EXACT_RATIONAL, LiteralValue(Rational(0)), LiteralValue(Integer(0)), 6, zero_budget), "numeric zero to zero declines")
    var indices: List[String] = ["-9223372036854775809", "-9223372036854775808", "-9223372036854775807", "-1", "0", "1", "9223372036854775807", "9223372036854775808"]
    for i in range(len(indices)):
        var result = poly_indet(Rational(Integer(indices[i])))
        c.check(Bool(result) == (i >= 2 and i <= 6), String("indeterminate index ", indices[i]))
        if result:
            c.check(Integer(Int(result.value().terms[0].monomial[0][0])) == Integer(indices[i]), "accepted index preserves its sign and bits")
    c.check(not poly_indet(Rational(1, 2)), "fractional indeterminate index declines")
    c.finish()


def main() raises:
    run()
