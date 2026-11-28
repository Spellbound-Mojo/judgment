"""Owned-fold timings with complete canonical output fingerprints.

Arguments: mode, inputs, repetitions, coefficient bits. Modes: overlap,
disjoint, cancel, integer, rational, mixed. Inputs precede operation timing;
process peak RSS precedes output encoding and validation.
"""
from std.sys import argv
from std.time import perf_counter_ns
from apn_mojo import Integer, Rational
from judgment_core import Limits, LiteralImpl, LiteralValue, PolyTerm, PolyValue
from judgment_core.limits import Call
from judgment_core.literals import encode, encoded_length, fold
from termbank.hash import fnv1a64
from support.streaming import peak_rss


def main() raises:
    var mode = String(argv()[1])
    var count = Int(String(argv()[2]))
    var repeats = Int(String(argv()[3]))
    var bits = Int(String(argv()[4]))
    var numeric = mode == "integer" or mode == "rational" or mode == "mixed"
    var impl = LiteralImpl.EXACT_INTEGER if mode == "integer" else (LiteralImpl.EXACT_RATIONAL if numeric else LiteralImpl.FORMAL_POLYNOMIAL)
    var values = List[LiteralValue]()
    var lengths = List[Int]()
    for i in range(count):
        var scale = (Integer(1) << bits) + i + 2
        var value: LiteralValue
        if numeric:
            value = LiteralValue(scale) if mode == "integer" or (mode == "mixed" and i % 2 == 0) else LiteralValue(Rational(scale, Integer(3)))
        else:
            var p = PolyValue()
            for j in range(32):
                var id = i * 32 + j if mode == "disjoint" else j
                var coefficient = Rational(Integer(1) << bits) if mode == "cancel" else Rational(scale)
                if mode == "cancel" and i % 2:
                    coefficient = -coefficient
                p.terms.append(PolyTerm([(Int64(id), UInt32(1))], coefficient^))
            value = LiteralValue(p^)
        lengths.append(encoded_length(impl, value))
        values.append(value^)
    var last = LiteralValue(Integer(0))
    var start = perf_counter_ns()
    for _ in range(repeats):
        var call = Call(Limits(), 0)
        last = fold(impl, False, values, lengths, call)
    var elapsed = perf_counter_ns() - start
    var peak = peak_rss()
    var data = encode(impl, last)
    print(elapsed, fnv1a64(Span(data)), peak)
