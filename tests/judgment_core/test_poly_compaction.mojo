"""P-R1: fallback products preserve independent coefficient sums, order, and bounded storage."""
from apn_mojo import Integer, Rational
from judgment_core import ErrorKind, PolyTerm, PolyValue
from judgment_core.literal_values import check_poly
from judgment_core.limits import Call, Limits
from judgment_core.poly import poly_length, poly_mul
from support.check import Checker


def _lookup(p: PolyValue, monomial: List[Tuple[Int64, UInt32]]) -> Rational:
    for term in p.terms:
        if term.monomial == monomial:
            return term.coefficient.copy()
    return Rational(0)


def run() raises:
    """Expand quadratic-variable inputs independently, then check cancellation and exact budgets."""
    var c = Checker("test_poly_compaction")
    for n in [0, 1, 2, 15, 16, 17, 33]:
        for disjoint in range(2):
            var a = PolyValue()
            var b = PolyValue()
            for i in range(n):
                a.terms.append(PolyTerm([(Int64(i - n), UInt32(2))], Rational(i + 1)))
                b.terms.append(PolyTerm([(Int64(i if disjoint else i - n), UInt32(2))], Rational((i + 2) * (1 if i % 2 else -1))))
            var saved_a = a.copy()
            var saved_b = b.copy()
            var call = Call(Limits(), 0)
            var p = poly_mul(a, b, poly_length(a), poly_length(b), call)
            check_poly(p)
            var count = 0
            for i in range(n):
                for j in range(0 if disjoint else i, n):
                    var expected = (i + 1) * (j + 2) * (1 if j % 2 else -1)
                    var monomial = List[Tuple[Int64, UInt32]]()
                    if not disjoint and i == j:
                        monomial.append((Int64(i - n), UInt32(4)))
                    else:
                        monomial.append((Int64(i - n), UInt32(2)))
                        monomial.append((Int64(j if disjoint else j - n), UInt32(2)))
                        if not disjoint:
                            expected += (j + 1) * (i + 2) * (1 if i % 2 else -1)
                    c.check(_lookup(p, monomial) == Rational(expected), "independent expanded coefficient")
                    count += Int(expected != 0)
            c.equal_int(len(p.terms), count, "no additional or canceled terms")
            c.check(a == saved_a and b == saved_b, "borrowed operands unchanged")
    # Fifteen-term geometric sums: each odd coefficient cancels, each even
    # coefficient is one. 225 pairs select the materialized fallback.
    var a = PolyValue.constant(Rational(1))
    var b = PolyValue.constant(Rational(1))
    for i in range(1, 15):
        a.terms.append(PolyTerm([(Int64(0), UInt32(i))], Rational(1)))
        b.terms.append(PolyTerm([(Int64(0), UInt32(i))], Rational(1 if i % 2 == 0 else -1)))
    var call = Call(Limits(), 0)
    var p = poly_mul(a, b, poly_length(a), poly_length(b), call)
    c.equal_int(len(p.terms), 15, "alternating geometric product has fifteen even powers")
    for i in range(15):
        c.check(p.terms[i].coefficient == 1, "closed-form even coefficient")
        var expected = List[Tuple[Int64, UInt32]]()
        if i != 0:
            expected.append((Int64(0), UInt32(2 * i)))
        c.check(p.terms[i].monomial == expected, "even power in canonical order")
    c.check(p.terms.capacity() <= max(64, 2 * len(p.terms)), "heavy cancellation releases oversized term storage")
    # (1+x)(1-x): 46-byte operands (6 words each), 4*4 sorting
    # allowance, and one 4-step coefficient sum: 36+16+4 = 56.
    a.terms.shrink(2)
    b.terms.shrink(2)
    for budget in [55, 56]:
        var bounded = Call(Limits(UInt64(budget), UInt64.MAX), 0)
        var failed = False
        try:
            var result = poly_mul(a, b, 46, 46, bounded)
            c.equal_int(len(result.terms), 2, "difference of squares")
            c.check(bounded.budget.remaining == 0, "unchanged exact budget")
        except e:
            failed = True
            c.error_kind(e.kind, ErrorKind.LIMIT, "one below exact budget")
        c.check(failed == (budget == 55), "budget cutoff")
    # (B-B*x+x²)(1+x+x²), B=2^1024. In the x² run [B,-B,1],
    # the partial zero must stay in the sum order and in the budget.
    var big = Integer(1) << 1024
    a = PolyValue.constant(Rational(big))
    a.terms.append(PolyTerm([(Int64(0), UInt32(1))], Rational(-big)))
    a.terms.append(PolyTerm([(Int64(0), UInt32(2))], Rational(1)))
    b = PolyValue.constant(Rational(1))
    for e in [1, 2]:
        b.terms.append(PolyTerm([(Int64(0), UInt32(e))], Rational(1)))
    # Lengths329/73 =>42*10; 9 pairs*(4+1); sums34²+34²+2²+18².
    # Rational B uses135 bytes (17 words); ±1 and0 each use1 word.
    var cubic = Rational(Integer(1) - big)
    for budget in [3104, 3105]:
        var bounded = Call(Limits(UInt64(budget), UInt64.MAX), 0)
        var failed = False
        try:
            var result = poly_mul(a, b, poly_length(a), poly_length(b), bounded)
            c.equal_int(len(result.terms), 4, "large cancellation survivor count")
            c.check(result.terms[0].coefficient == Rational(big), "large constant")
            c.check(result.terms[1].coefficient == 1 and result.terms[1].monomial[0][1] == 2, "partial zero followed by one")
            c.check(result.terms[2].coefficient == cubic, "negative cubic")
            c.check(result.terms[3].coefficient == 1, "monic quartic")
            c.check(bounded.budget.remaining == 0, "stable addition exact budget")
        except e:
            failed = True
            c.error_kind(e.kind, ErrorKind.LIMIT, "large coefficient budget cutoff")
        c.check(failed == (budget == 3104), "large coefficient exact cutoff")
    c.finish()


def main() raises:
    run()
