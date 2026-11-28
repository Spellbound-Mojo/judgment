"""V13, C1.4: the literal kinds agree with tests/reference/literal_reference.py on every generated case.

The reference's vector file lists encodings, encodings that must be
rejected, and the result of every operation on generated values,
including the declining cases (L5) and folds.
"""
from apn_mojo import Integer
from support.check import Checker
from support.vectors import clip, hex_of, parse_bytes
from support.literal_vectors import parse_rational
from judgment_core import ErrorKind, KernelError, Limits
from judgment_core.limits import Call
from judgment_core.literals import (
    LiteralImpl, LiteralValue, add, decode, encode, encoded_length, equal, fold, inv, less, less_equal, mul, neg, power,
)

comptime VECTOR_FILE = "tests/reference/literal_vectors.txt"


def parse_value(impl: LiteralImpl, text: String) raises -> LiteralValue:
    """Read a decimal value, `N` or `N/D`, as a value of the kind."""
    if impl == LiteralImpl.EXACT_INTEGER:
        var parts = text.split("/")
        return LiteralValue(Integer(String(parts[0])))
    return LiteralValue(parse_rational(text))


def show(value: LiteralValue) raises KernelError -> String:
    """Write a value as the reference does."""
    var q = value.rational()
    if q.denominator() == 1:
        return String(q.numerator())
    return String(q.numerator(), "/", q.denominator())


def kind_of(name: String) -> LiteralImpl:
    """Map the reference's kind name to the implementation."""
    return LiteralImpl.EXACT_INTEGER if name == "integer" else LiteralImpl.EXACT_RATIONAL


def outcome_value(impl: LiteralImpl, op: String, a: LiteralValue, b: LiteralValue) raises -> String:
    """Run one binary operation and describe its result as the reference does."""
    var call = Call(Limits(), 0)
    var la = encoded_length(impl, a)
    var lb = encoded_length(impl, b)
    try:
        if op == "add":
            return show(add(impl, a, b, la, lb, call))
        if op == "mul":
            return show(mul(impl, a, b, la, lb, call))
        if op == "lt":
            return "True" if less(impl, a, b, la, lb, call) else "False"
        if op == "le":
            return "True" if less_equal(impl, a, b, la, lb, call) else "False"
        if op == "eq":
            return "True" if equal(impl, a, b, la, lb, call) else "False"
        var r = power(impl, a, b, la, call)
        return show(r.value()) if r else "DECLINE"
    except e:
        if e.kind == ErrorKind.CAPACITY:
            return "CAPACITY"
        raise Error(String(e))


def run() raises:
    """Run the test's checks."""
    var c = Checker("test_literals")
    var text: String
    with open(VECTOR_FILE, "r") as f:
        text = f.read()
    var cases = 0
    for line in text.split("\n"):
        if line.byte_length() == 0 or line.startswith("literal-vectors"):
            continue
        var f = line.split(" ")
        var tag = String(f[0])
        var impl = kind_of(String(f[1]))
        cases += 1
        if tag == "enc":
            var v = parse_value(impl, String(f[2]))
            var data = encode(impl, v)
            c.check(hex_of(data) == String(f[3]), String("encode ", f[2]))
            var back = decode(impl, Span(data))
            c.check(show(back) == show(v) and back.is_integer() == (impl == LiteralImpl.EXACT_INTEGER), String("decode ", f[2]))
        elif tag == "bad":
            var data = parse_bytes(String(f[2])) if String(f[2]) != "-" else List[UInt8]()
            try:
                _ = decode(impl, Span(data))
                c.fail(String("decoding ", f[2], " must fail"))
            except e:
                c.error_kind(e.kind, ErrorKind.ENCODING, String("decoding ", f[2]))
        elif tag == "op":
            var op = String(f[2])
            var a = parse_value(impl, String(f[3]))
            var want = String(f[5])
            if op == "neg" or op == "inv":
                var call = Call(Limits(), 0)
                var la = encoded_length(impl, a)
                var got: String
                if op == "neg":
                    got = show(neg(impl, a, la, call))
                else:
                    var r = inv(impl, a, la, call)
                    got = show(r.value()) if r else "DECLINE"
                c.check(got == want, String(line, " gave ", got))
            else:
                var b = parse_value(impl, String(f[4]))
                var got = outcome_value(impl, op, a, b)
                c.check(got == want, String(f[0], " ", f[1], " ", f[2], " ", clip(String(f[3]), 40), " ", clip(String(f[4]), 40), " gave ", clip(String(got), 40), " want ", clip(String(want), 40)))
        elif tag == "fold":
            var multiply = String(f[2]) == "mul"
            var n = Int(f[3])
            var values = List[LiteralValue]()
            var lengths = List[Int]()
            for i in range(n):
                var v = parse_value(impl, String(f[4 + i]))
                lengths.append(encoded_length(impl, v))
                values.append(v^)
            var want = String(f[4 + n])
            var call = Call(Limits(), 0)
            var got: String
            try:
                got = show(fold(impl, multiply, values, lengths, call))
            except e:
                got = "CAPACITY" if e.kind == ErrorKind.CAPACITY else String(e)
            c.check(got == want, String("fold ", clip(String(line), 60), " gave ", clip(String(got), 40)))
    c.check(cases > 4000, String("read ", cases, " cases"))
    c.finish()


def main() raises:
    run()
