"""K2.1, K2.5: the formal-polynomial kind agrees with tests/reference/poly_reference.py on every generated case.

The reference's vector file lists encodings, with the polynomial written
out, encodings that must be rejected (the values 0 and 1 among them, which
are the bound `ZERO` and `ONE` and never atoms), and the result of every
operation on generated values, including the declining cases and folds.
The cap on term products needs operands too large for the file, and is
checked here directly, as are the values `check_kind` refuses.
"""
from apn_mojo import Integer, Rational
from support.check import Checker
from support.vectors import clip, hex_of, parse_bytes
from support.literal_vectors import parse_rational
from judgment_core import ErrorKind, KernelError, Limits, PolyTerm, PolyValue
from judgment_core.limits import Call
from judgment_core.literals import (
    LiteralImpl, LiteralValue, add, check_kind, coeff, decode, encode, encoded_length, equal, fold, indet, is_one,
    is_zero, mul, neg, power,
)

comptime VECTOR_FILE = "tests/reference/poly_vectors.txt"
comptime POLY = LiteralImpl.FORMAL_POLYNOMIAL
comptime RAT = LiteralImpl.EXACT_RATIONAL


def parse_poly(text: String) raises -> PolyValue:
    """Read the reference's writing of a polynomial: terms separated by commas, each `c*i^e*…`."""
    var out = PolyValue()
    for term in text.split(","):
        var factors = String(term).split("*")
        var monomial = List[Tuple[Int64, UInt32]]()
        for i in range(1, len(factors)):
            var pair = String(factors[i]).split("^")
            monomial.append((Int64(Int(String(pair[0]))), UInt32(Int(String(pair[1])))))
        out.terms.append(PolyTerm(monomial^, parse_rational(String(factors[0]))))
    return out^


def operand(text: String) raises -> LiteralValue:
    """Read an operand: `0`, `1`, or a hexadecimal encoding."""
    if text == "0":
        return LiteralValue(PolyValue())
    if text == "1":
        return LiteralValue(PolyValue.constant(Rational(1)))
    return decode(POLY, Span(parse_bytes(text)))


def show(value: LiteralValue) raises KernelError -> String:
    """Write a polynomial result as the reference does: `0`, `1`, or its encoding in hexadecimal."""
    if is_zero(value):
        return "0"
    if is_one(value):
        return "1"
    return hex_of(encode(POLY, value))


def outcome(op: String, a: LiteralValue, b: LiteralValue) raises -> String:
    """Run one operation and describe its result as the reference does."""
    var call = Call(Limits(), 0)
    try:
        if op == "add":
            return show(add(POLY, a, b, encoded_length(POLY, a), encoded_length(POLY, b), call))
        if op == "mul":
            return show(mul(POLY, a, b, encoded_length(POLY, a), encoded_length(POLY, b), call))
        if op == "eq":
            # EQ evaluates to True on equal values and declines on distinct ones.
            return "True" if equal(POLY, a, b, encoded_length(POLY, a), encoded_length(POLY, b), call) else "DECLINE"
        if op == "neg":
            return show(neg(POLY, a, encoded_length(POLY, a), call))
        if op == "pow":
            var r = power(POLY, a, b, encoded_length(POLY, a), call)
            return show(r.value()) if r else "DECLINE"
        if op == "indet":
            var r = indet(a, encoded_length(RAT, a), call)
            return show(r.value()) if r else "DECLINE"
        return show(coeff(a, encoded_length(RAT, a), call))
    except e:
        if e.kind == ErrorKind.CAPACITY:
            return "CAPACITY"
        raise Error(String(e))


def kind_error(impl: LiteralImpl, value: LiteralValue) -> Optional[ErrorKind]:
    """The kind of error `check_kind` raises, if any."""
    try:
        check_kind(impl, value)
    except e:
        return e.kind
    return None


def term(index: Int, exponent: Int, c: Int) -> PolyTerm:
    """`c·X_index^exponent`."""
    var monomial: List[Tuple[Int64, UInt32]] = [(Int64(index), UInt32(exponent))]
    return PolyTerm(monomial^, Rational(c))


def check_vectors(mut c: Checker) raises:
    """Every line of the reference's vector file."""
    var text: String
    with open(VECTOR_FILE, "r") as f:
        text = f.read()
    var counts = Dict[String, Int]()
    for line in text.split("\n"):
        if line.byte_length() == 0 or line.startswith("poly-vectors"):
            continue
        var f = line.split(" ")
        var tag = String(f[0])
        counts[tag] = counts.get(tag, 0) + 1
        if tag == "enc":
            var v = LiteralValue(parse_poly(String(f[1])))
            check_kind(POLY, v)
            var data = encode(POLY, v)
            c.check(hex_of(data) == String(f[2]), String("encode ", clip(String(f[1]), 60)))
            c.check(encoded_length(POLY, v) == len(data), String("the length of ", clip(String(f[1]), 60)))
            var back = decode(POLY, Span(data))
            c.check(back.is_polynomial() and back.polynomial() == v.polynomial(), String("decode ", clip(String(f[1]), 60)))
        elif tag == "bad":
            var data = parse_bytes(String(f[1])) if String(f[1]) != "-" else List[UInt8]()
            try:
                _ = decode(POLY, Span(data))
                c.fail(String("decoding ", f[1], " must fail"))
            except e:
                c.error_kind(e.kind, ErrorKind.ENCODING, String("decoding ", clip(String(f[1]), 60)))
        elif tag == "op":
            var op = String(f[1])
            var want = String(f[4])
            var got: String
            if op == "indet" or op == "coeff":
                got = outcome(op, LiteralValue(parse_rational(String(f[2]))), LiteralValue(Rational(0)))
            elif op == "pow":
                got = outcome(op, operand(String(f[2])), LiteralValue(parse_rational(String(f[3]))))
            elif op == "neg":
                got = outcome(op, operand(String(f[2])), LiteralValue(PolyValue()))
            else:
                got = outcome(op, operand(String(f[2])), operand(String(f[3])))
            c.check(got == want, String(op, " ", clip(String(f[2]), 40), " ", clip(String(f[3]), 40), " gave ", clip(got, 40), " want ", clip(want, 40)))
        elif tag == "fold":
            var multiply = String(f[1]) == "mul"
            var n = Int(f[2])
            var values = List[LiteralValue]()
            var lengths = List[Int]()
            for i in range(n):
                var v = operand(String(f[3 + i]))
                lengths.append(encoded_length(POLY, v))
                values.append(v^)
            var want = String(f[3 + n])
            var call = Call(Limits(), 0)
            var got: String
            try:
                got = show(fold(POLY, multiply, values, lengths, call))
            except e:
                got = "CAPACITY" if e.kind == ErrorKind.CAPACITY else String(e)
            c.check(got == want, String("fold ", clip(String(line), 60), " gave ", clip(got, 40)))
        else:
            c.fail(String("an unknown record: ", clip(String(line), 40)))
    c.check(counts.get("enc", 0) >= 120 and counts.get("bad", 0) >= 14, "read the encodings")
    c.check(counts.get("op", 0) >= 800 and counts.get("fold", 0) >= 100, "read the operations")


def check_products(mut c: Checker) raises:
    """The cap on term products: a product of more than `MAX_POLY_PRODUCTS`, 2²⁰, raises `CAPACITY` before computing."""
    var wide = PolyValue()
    for i in range(1025):
        wide.terms.append(term(i, 1, 2))
    var narrow = PolyValue()
    for i in range(1024):
        narrow.terms.append(term(i, 1, 3))
    var a = LiteralValue(wide^)
    var b = LiteralValue(narrow^)
    check_kind(POLY, a)
    var la = encoded_length(POLY, a)
    var lb = encoded_length(POLY, b)
    var call = Call(Limits(), 0)
    try:
        _ = mul(POLY, a, b, la, lb, call)
        c.fail("1025 · 1024 term products must raise")
    except e:
        c.error_kind(e.kind, ErrorKind.CAPACITY, "1025 · 1024 term products")
    # A power whose squaring passes the cap declines.
    var r = power(POLY, a, LiteralValue(Rational(2)), la, call)
    c.check(not r, "a power past the cap declines")
    # The exponent overflow: X_0^(2^32 - 1) · X_0.
    var high = PolyValue()
    high.terms.append(term(0, Int(UInt32.MAX), 1))
    var x0 = PolyValue.indeterminate(0)
    try:
        _ = mul(POLY, LiteralValue(high.copy()), LiteralValue(x0.copy()), 31, 31, call)
        c.fail("an exponent past 2^32 - 1 must raise")
    except e:
        c.error_kind(e.kind, ErrorKind.CAPACITY, "an exponent past 2^32 - 1")
    # And X_0^(2^31) squared declines as a power.
    var half = PolyValue()
    half.terms.append(term(0, 1 << 31, 1))
    c.check(not power(POLY, LiteralValue(half^), LiteralValue(Rational(2)), 31, call), "a power past the exponent limit declines")


def check_forms(mut c: Checker) raises:
    """`check_kind` refuses a value of another form, and a polynomial not in canonical form."""
    var x0 = PolyValue.indeterminate(0)
    c.check(kind_error(POLY, LiteralValue(Rational(2))) == ErrorKind.ENCODING, "a rational for the polynomial kind")
    c.check(kind_error(RAT, LiteralValue(x0.copy())) == ErrorKind.ENCODING, "a polynomial for the rational kind")
    c.check(kind_error(LiteralImpl.EXACT_INTEGER, LiteralValue(x0.copy())) == ErrorKind.ENCODING, "a polynomial for the integer kind")
    var zero_coefficient = PolyValue()
    zero_coefficient.terms.append(term(0, 1, 0))
    var zero_exponent = PolyValue()
    zero_exponent.terms.append(term(0, 0, 1))
    var unordered = PolyValue()
    unordered.terms.append(term(1, 1, 1))
    unordered.terms.append(term(0, 1, 1))
    var repeated = PolyValue()
    repeated.terms.append(term(0, 1, 1))
    repeated.terms.append(term(0, 1, 2))
    var pairs: List[Tuple[Int64, UInt32]] = [(Int64(1), UInt32(1)), (Int64(0), UInt32(1))]
    var unordered_pairs = PolyValue()
    unordered_pairs.terms.append(PolyTerm(pairs^, Rational(1)))
    var bad: List[PolyValue] = [zero_coefficient^, zero_exponent^, unordered^, repeated^, unordered_pairs^]
    for i in range(len(bad)):
        var v = LiteralValue(bad[i].copy())
        try:
            check_kind(POLY, v)
            c.fail(String("non-canonical value ", i, " must be refused"))
        except e:
            c.error_kind(e.kind, ErrorKind.ENCODING, String("non-canonical value ", i))
    # 0 and 1 are canonical values; they are the bound ZERO and ONE, never atoms, so their encodings do not decode.
    check_kind(POLY, LiteralValue(PolyValue()))
    check_kind(POLY, LiteralValue(PolyValue.constant(Rational(1))))
    for v in [PolyValue(), PolyValue.constant(Rational(1))]:
        var data = encode(POLY, LiteralValue(v.copy()))
        try:
            _ = decode(POLY, Span(data))
            c.fail(String("the encoding of ", v, " must not decode"))
        except e:
            c.error_kind(e.kind, ErrorKind.ENCODING, String("the encoding of ", v))
    c.check(encoded_length(POLY, LiteralValue(PolyValue())) == 1 and encoded_length(POLY, LiteralValue(x0.copy())) == 31, "lengths: 1 for 0 and 1")
    try:
        _ = LiteralValue(x0^).rational()
        c.fail("a polynomial read as a rational must raise")
    except e:
        c.error_kind(e.kind, ErrorKind.ENCODING, "a polynomial read as a rational")
    c.check(String(LiteralValue(parse_poly("-1/2,1*-1^2"))) == "-1/2 + 1*X[-1]^2", "a polynomial written out")


def run() raises:
    """Run the test's checks."""
    var c = Checker("test_poly_codec")
    check_vectors(c)
    check_products(c)
    check_forms(c)
    c.finish()


def main() raises:
    run()
