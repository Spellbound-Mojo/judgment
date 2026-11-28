"""P-R1: affine products agree with their independently expanded quadratic form."""
from apn_mojo import Integer, Rational
from judgment_core import ErrorKind, PolyTerm, PolyValue
from judgment_core.limits import Call, Limits
from judgment_core.literal_values import check_poly
from judgment_core.poly import poly_length, poly_mul
from support.check import Checker


def _form(coefficients: List[Rational], ids: List[Int64]) -> PolyValue:
    var out = PolyValue()
    for i in range(len(coefficients)):
        if coefficients[i]:
            var monomial = List[Tuple[Int64, UInt32]]()
            if i:
                monomial.append((ids[i - 1], UInt32(1)))
            out.terms.append(PolyTerm(monomial^, coefficients[i].copy()))
    return out^


def _coefficient(p: PolyValue, monomial: List[Tuple[Int64, UInt32]]) -> Rational:
    for term in p.terms:
        if term.monomial == monomial:
            return term.coefficient.copy()
    return Rational(0)


def _check(mut c: Checker, a: List[Rational], b: List[Rational], ids: List[Int64]) raises:
    var left = _form(a, ids)
    var right = _form(b, ids)
    var saved_left = left.copy()
    var saved_right = right.copy()
    var call = Call(Limits(), 0)
    var result = poly_mul(left, right, poly_length(left), poly_length(right), call)
    check_poly(result)
    var count = Int(Bool(a[0] * b[0]))
    c.check(_coefficient(result, []) == a[0] * b[0], "constant coefficient")
    for i in range(1, len(a)):
        var linear = a[0] * b[i] + a[i] * b[0]
        c.check(_coefficient(result, [(ids[i - 1], UInt32(1))]) == linear, "linear coefficient")
        count += Int(Bool(linear))
        for j in range(i, len(a)):
            var monomial = List[Tuple[Int64, UInt32]]()
            var coefficient = a[i] * b[j]
            if i == j:
                monomial.append((ids[i - 1], UInt32(2)))
            else:
                coefficient += a[j] * b[i]
                monomial.append((ids[i - 1], UInt32(1)))
                monomial.append((ids[j - 1], UInt32(1)))
            c.check(_coefficient(result, monomial) == coefficient, "quadratic coefficient")
            count += Int(Bool(coefficient))
    c.equal_int(len(result.terms), count, "no additional or canceled monomials")
    c.check(left == saved_left and right == saved_right, "borrowed operands unchanged")


def run() raises:
    """Exercise dispatch boundaries, signed IDs, constants, cancellation and unequal supports."""
    var c = Checker("test_poly_linear")
    for n in [15, 16, 17, 33]:
        var ids = List[Int64]()
        for i in range(n):
            ids.append(Int64.MIN if i == 0 else (Int64.MAX if i == n - 1 else Int64(i - n // 2)))
        for shape in range(6):
            var a = List[Rational]()
            var b = List[Rational]()
            for i in range(n + 1):
                var coefficient = Rational(Integer(i + 1), Integer(i + 2))
                a.append(coefficient.copy() if shape != 4 or i % 2 == 0 else Rational(0))
                b.append(-coefficient if i % 2 else coefficient.copy())
            if shape == 0:
                a[0] = Rational(0)
                b[0] = Rational(0)
            elif shape == 2:
                a[0] = Rational(0)
            elif shape == 3:
                for i in range(n // 2):
                    a[i] = Rational(0)
            elif shape == 4:
                for i in range(0, n + 1, 2):
                    b[i] = Rational(0)
            elif shape == 5:
                a[n // 2] = Rational(Integer(1) << 1024, Integer(3))
            _check(c, a, b, ids)
            _check(c, b, a, ids)
    # (x_0 + ... + x_15)^2: 256 products and 120 coefficient additions.
    # Each operand encodes to 436 bytes (55 words). The existing allowance is
    # 55^2 + 256*10 + 120*(1+1)^2 = 6065, including the dispatch boundary.
    var ones = PolyValue()
    for i in range(16):
        ones.terms.append(PolyTerm([(Int64(i), UInt32(1))], Rational(1)))
    for steps in [6064, 6065]:
        var call = Call(Limits(UInt64(steps), UInt64.MAX), 0)
        var failed = False
        try:
            var product = poly_mul(ones, ones, poly_length(ones), poly_length(ones), call)
            c.equal_int(len(product.terms), 136, "sixteen squares and 120 cross terms")
            c.check(call.budget.remaining == 0, "unchanged successful budget total")
        except e:
            failed = True
            c.error_kind(e.kind, ErrorKind.LIMIT, "exact affine budget cutoff")
        c.check(failed == (steps == 6064), "one below the prepaid work fails")
    # A one-term operand must not scan the square of the other support size.
    # Constants and variables both enter the affine dispatch at 257 pairs.
    var wide = PolyValue()
    for i in range(257):
        wide.terms.append(PolyTerm([(Int64(i), UInt32(1))], Rational(i + 1)))
    for constant in range(2):
        var factor = PolyValue.constant(Rational(-2)) if constant else PolyValue.indeterminate(Int64.MIN)
        for reverse in range(2):
            var work = Call(Limits(), 0)
            var product = poly_mul(wide, factor, poly_length(wide), poly_length(factor), work) if reverse else poly_mul(factor, wide, poly_length(factor), poly_length(wide), work)
            check_poly(product)
            c.equal_int(len(product.terms), 257, "skewed product retains every term")
            for i in range(257):
                var want = List[Tuple[Int64, UInt32]]()
                if not constant:
                    want.append((Int64.MIN, UInt32(1)))
                want.append((Int64(i), UInt32(1)))
                c.check(product.terms[i].monomial == want, "skewed monomial")
                c.check(product.terms[i].coefficient == Rational((i + 1) * (-2 if constant else 1)), "skewed coefficient")
    c.finish()


def main() raises:
    run()
