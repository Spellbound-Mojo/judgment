"""P-R1, Q7 and the actual-result size ceiling: powers preserve binomial coefficients, budgets and refusal boundaries."""
from apn_mojo import Integer, Rational
from judgment_core import ErrorKind, PolyTerm, PolyValue
from judgment_core.literal_values import check_poly
from judgment_core.limits import Call, Limits
from judgment_core.poly import poly_length, poly_pow
from support.check import Checker


def run() raises:
    """Compare powers with the binomial formula, including borrowed inputs and exact charges."""
    var c = Checker("test_poly_power_storage")
    for bits in [0, 1024]:
        var a = Rational((Integer(1) << bits) + 1, Integer(3))
        var b = Rational(-2, 5)
        var base = PolyValue.constant(a)
        base.terms.append(PolyTerm([(Int64(-7), UInt32(3))], b.copy()))
        var saved = base.copy()
        for n in [0, 1, 2, 3, 4, 7, 16]:
            var call = Call(Limits(), 0)
            var got = poly_pow(base, n, poly_length(base), 1 << 20, call)
            c.check(Bool(got), "binomial power accepted")
            if got:
                ref p = got.value()
                check_poly(p)
                c.equal_int(len(p.terms), n + 1, "binomial term count")
                var choose = 1
                for k in range(n + 1):
                    var monomial = List[Tuple[Int64, UInt32]]()
                    if k:
                        monomial.append((Int64(-7), UInt32(3 * k)))
                    c.check(p.terms[k].monomial == monomial, "binomial monomial order")
                    c.check(p.terms[k].coefficient == Rational(choose) * (a ** (n - k)) * (b ** k), "independent binomial coefficient")
                    choose = choose * (n - k) // (k + 1)
            c.check(base == saved, "borrowed input unchanged")
    var base = PolyValue.constant(Rational(1))
    base.terms.append(PolyTerm([(Int64(0), UInt32(1))], Rational(1)))
    # (1+x)^1: 3*6 words + 2*3 ordering = 24. For the square,
    # 6*6+4*4+2² = 56, then multiplying by the initial one costs
    # 3*10+3*3 = 39. The exact total is 95, including raw unit length.
    for n in [1, 2]:
        var cost = 24 if n == 1 else 95
        for delta in [-1, 0]:
            var call = Call(Limits(UInt64(cost + delta), UInt64.MAX), 0)
            var failed = False
            try:
                var got = poly_pow(base, n, 46, 1 << 20, call)
                c.check(Bool(got), "exact-budget power accepted")
                c.equal(call.budget.remaining, 0, "power spends the exact original budget")
            except e:
                failed = True
                c.error_kind(e.kind, ErrorKind.LIMIT, "one below exact power budget")
            c.check(failed == (delta == -1), "exact power cutoff")
    for unit in [0, 1]:
        base = PolyValue.constant(Rational(unit))
        for n in [0, 1]:
            var cost = 0 if n == 0 else (3 if unit == 0 else 11)
            var call = Call(Limits(UInt64(cost), UInt64.MAX), 0)
            var got = poly_pow(base, n, 1, 1 << 20, call)
            c.check(got and got.value() == PolyValue.constant(Rational(1 if n == 0 else unit)), "zero and one powers")
            c.equal(call.budget.remaining, 0, "raw unit length budget is preserved")
    base = PolyValue()
    for i in range(4):
        base.terms.append(PolyTerm([(Int64(i), UInt32(2))], Rational(1)))
    var saved = base.copy()
    var call = Call(Limits(), 0)
    c.check(not poly_pow(base, 2, poly_length(base), 2 * poly_length(base), call), "actual square exceeds initial size bound")
    c.check(base == saved, "size refusal preserves borrowed input")
    base = PolyValue()
    base.terms.append(PolyTerm([(Int64(0), UInt32.MAX)], Rational(1)))
    call = Call(Limits(), 0)
    c.check(not poly_pow(base, 2, 31, 1 << 20, call), "exponent overflow declines")
    c.check(base.terms[0].monomial[0][1] == UInt32.MAX, "overflow preserves input")
    c.finish()


def main() raises:
    run()
