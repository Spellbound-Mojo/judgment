"""P-R1: independently counted products, cancellation, limits and nonmultiplicative order."""
from apn_mojo import Rational
from judgment_core import ErrorKind, PolyTerm, PolyValue
from judgment_core.limits import Call, Limits
from judgment_core.literal_values import check_poly
from judgment_core.poly import poly_length, poly_mul
from support.check import Checker
from support.streaming import polynomial


def run() raises:
    """Check convolution coefficients without using the polynomial arithmetic as an oracle."""
    var c = Checker("test_poly_streaming")
    for n in [2, 15, 16, 17, 127, 128, 129]:
        for shape in range(3):
            var size = 12 if shape == 2 and n > 100 else (3 if shape == 2 else n)
            var a = polynomial(size, shape)
            var call = Call(Limits(), 0)
            var result = poly_mul(a, a, poly_length(a), poly_length(a), call)
            check_poly(result)
            c.equal_int(len(result.terms), (2 * size - 1) ** 2 if shape == 2 else 2 * size - 1, "number of surviving monomials")
            for t in result.terms:
                var want: Int
                if shape == 2:
                    var x = 0
                    var y = 0
                    for pair in t.monomial:
                        if pair[0] == -3:
                            x = Int(pair[1])
                        else:
                            y = Int(pair[1])
                    want = min(x + 1, 2 * size - 1 - x) * min(y + 1, 2 * size - 1 - y)
                else:
                    var exponent = Int(t.monomial[0][1])
                    want = min(exponent - 1, 2 * size + 1 - exponent)
                c.check(t.coefficient == Rational(want), "triangular coefficient")
    var a = polynomial(128, 0)
    var b = polynomial(128, 0, 0, True)
    var call = Call(Limits(), 0)
    var result = poly_mul(a, b, poly_length(a), poly_length(b), call)
    c.equal_int(len(result.terms), 128, "alternating cancellation")
    for t in result.terms:
        var exponent = Int(t.monomial[0][1])
        c.check(exponent % 2 == 0, "odd powers cancel")
        c.check(t.coefficient == Rational(1 if exponent <= 128 else -1), "remaining signed coefficient")
    # Unequal lengths exercise the transposed heap and its stable collision order.
    var short = polynomial(17, 0)
    for reverse in range(2):
        var work = Call(Limits(), 0)
        var product = poly_mul(a, short, poly_length(a), poly_length(short), work) if reverse else poly_mul(short, a, poly_length(short), poly_length(a), work)
        c.equal_int(len(product.terms), 144, "rectangular convolution")
        for t in product.terms:
            var exponent = Int(t.monomial[0][1])
            c.check(t.coefficient == Rational(min(min(exponent - 1, 17), 146 - exponent)), "rectangular coefficient")
    var failures = 0
    var successes = 0
    for steps in [1, 1000, 100000, 10000000]:
        var work = Call(Limits(UInt64(steps), UInt64.MAX), 0)
        try:
            var product = poly_mul(a, b, poly_length(a), poly_length(b), work)
            c.check(product == result, "bounded call agrees with unbounded result")
            successes += 1
        except e:
            c.error_kind(e.kind, ErrorKind.LIMIT, "bounded stream exhaustion")
            failures += 1
        var retry = Call(Limits(), 0)
        c.check(poly_mul(a, b, poly_length(a), poly_length(b), retry) == result, "retry preserves borrowed operands")
    c.check(failures > 0 and successes > 0, "both budget outcomes exercised")
    var huge = polynomial(1025, 0)
    var capacity = Call(Limits(), 0)
    try:
        _ = poly_mul(huge, huge, poly_length(huge), poly_length(huge), capacity)
        c.fail("term-pair limit was ignored")
    except e:
        c.error_kind(e.kind, ErrorKind.CAPACITY, "term-pair cap remains in force")
    var limited = Call(Limits(1, UInt64.MAX), 0)
    try:
        _ = poly_mul(a, b, poly_length(a), poly_length(b), limited)
        c.fail("budget was ignored")
    except e:
        c.error_kind(e.kind, ErrorKind.LIMIT, "product budget")
    a.terms[len(a.terms) - 1].monomial[0] = (Int64(-3), UInt32.MAX)
    var overflow = Call(Limits(), 0)
    try:
        _ = poly_mul(a, b, poly_length(a), poly_length(b), overflow)
        c.fail("exponent overflow was ignored")
    except e:
        c.error_kind(e.kind, ErrorKind.CAPACITY, "product exponent")
    c.finish()


def main() raises:
    run()
