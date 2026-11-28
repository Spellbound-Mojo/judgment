"""P-R1 and the actual-result size ceiling: folds preserve coefficients, owned inputs, unit lengths, and numeric forms."""
from apn_mojo import Integer, Rational
from judgment_core import ErrorKind, Limits, LiteralImpl, LiteralValue, PolyTerm, PolyValue
from judgment_core.limits import Call
from judgment_core.literal_values import check_poly, _read_poly
from judgment_core.literals import decode, encode, encoded_length, fold
from support.check import Checker


def _coefficient(input: Int, variable: Int, shape: Int) -> Int:
    if shape == 0:
        return (input + 1) * (variable + 1)
    if shape == 1:
        return input + 1 if variable % 7 == input % 7 else 0
    if shape == 2:
        return (variable + 1) * (1 if input % 2 == 0 else -1)
    return (input + 1) if (variable + input) % 3 else -(input + 1)


def run() raises:
    """Check every prefix against independently summed coefficients, including empty and canceled results."""
    var c = Checker("test_literal_fold_owned")
    for shape in range(4):
        var inputs = List[LiteralValue]()
        var lengths = List[Int]()
        for count in range(18):
            var call = Call(Limits(), 0)
            var result = fold(LiteralImpl.FORMAL_POLYNOMIAL, False, inputs, lengths, call)
            check_poly(_read_poly(result).value)
            var at = 0
            for variable in range(33):
                var expected = 0
                for i in range(count):
                    expected += _coefficient(i, variable, shape)
                if expected:
                    c.check(at < len(_read_poly(result).value.terms), "surviving coefficient is present")
                    if at < len(_read_poly(result).value.terms):
                        ref term = _read_poly(result).value.terms[at]
                        c.check(term.monomial == [(Int64(variable - 16), UInt32(1))], "canonical signed variable order")
                        c.check(term.coefficient == Rational(expected), "independent coefficient sum")
                    at += 1
            c.equal_int(len(_read_poly(result).value.terms), at, "no extra or canceled terms")
            for i in range(len(inputs)):
                var index = 0
                for variable in range(33):
                    var expected = _coefficient(i, variable, shape)
                    if expected:
                        c.check(_read_poly(inputs[i]).value.terms[index].coefficient == Rational(expected), "borrowed input remains intact")
                        index += 1
            var next = PolyValue()
            for variable in range(33):
                var coefficient = _coefficient(count, variable, shape)
                if coefficient:
                    next.terms.append(PolyTerm([(Int64(variable - 16), UInt32(1))], Rational(coefficient)))
            var value = LiteralValue(next^)
            lengths.append(encoded_length(LiteralImpl.FORMAL_POLYNOMIAL, value))
            inputs.append(value^)
    # A scalar polynomial has raw length 19, but the unit uses length one.
    # Fold [2, -1, 2]: 1+3, then 3+3+4, then 1+3+4 = 22 budget steps.
    var units: List[LiteralValue] = [LiteralValue(PolyValue.constant(Rational(2))),
        LiteralValue(PolyValue.constant(Rational(-1))), LiteralValue(PolyValue.constant(Rational(2)))]
    var unit_lengths: List[Int] = [19, 19, 19]
    for steps in [21, 22]:
        var call = Call(Limits(UInt64(steps), UInt64.MAX), 0)
        var failed = False
        try:
            var result = fold(LiteralImpl.FORMAL_POLYNOMIAL, False, units, unit_lengths, call)
            c.check(_read_poly(result).value == PolyValue.constant(Rational(3)), "fold through one")
            c.check(call.budget.remaining == 0, "unit has the original exact charge")
        except e:
            failed = True
            c.error_kind(e.kind, ErrorKind.LIMIT, "one below unit budget")
        c.check(failed == (steps == 21), "unit cutoff is exact")
    for bits in [0, 1024, 4096]:
        var large = (Integer(1) << bits) + 7
        var integer = LiteralValue(large)
        large += 1
        c.check(integer.integer() == large - 1, "public integer construction owns a copy")
        var fraction = Rational(large, Integer(3))
        var rational = LiteralValue(fraction)
        fraction += 1
        c.check(rational.rational() == fraction - 1, "public rational construction owns a copy")
        var values: List[LiteralValue] = [integer.copy(), rational.copy(), LiteralValue(-integer.integer())]
        var lengths = List[Int]()
        for value in values:
            lengths.append(encoded_length(LiteralImpl.EXACT_RATIONAL, value))
        var call = Call(Limits(), 0)
        var result = fold(LiteralImpl.EXACT_RATIONAL, False, values, lengths, call)
        c.check(result.rational() == rational.rational(), "mixed-form rational cancellation")
        var data = encode(LiteralImpl.EXACT_RATIONAL, result)
        c.equal_int(encoded_length(LiteralImpl.EXACT_RATIONAL, result), len(data), "measured rational length")
        c.check(decode(LiteralImpl.EXACT_RATIONAL, Span(data)).rational() == rational.rational(), "numeric round trip")
        var read = values[1].rational()
        read += 1
        c.check(values[1].rational() == rational.rational(), "public getter owns a copy")
    c.finish()


def main() raises:
    run()
