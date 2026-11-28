"""The prebuilt core's codecs for apn numbers and the kernel's literal values.

The generated codecs (`jd_core_types.mojo`) encode records field by field;
these are the values with no public fields to follow. In the value encoding
(`Reader`, `Writer`, and `abi.json` "conventions"):

- an `Integer` is a sign byte (0 or 1), the magnitude's length (u32) and its
  little-endian bytes with no trailing zero; zero has no bytes and sign 0;
- a `Rational` is its numerator and its denominator as two `Integer`s; the
  core reduces it, and refuses a zero denominator;
- a `ComplexBall` (a result only) is four `Rational`s: the real part's
  midpoint and radius, then the imaginary part's;
- a `LiteralValue` is a tag (1 integer, 2 rational, 3 polynomial) and the
  value; a polynomial is its terms, each a monomial (a list of
  (`Int64` indeterminate, `UInt32` exponent)) and a `Rational` coefficient.

Integers cross as bytes, not decimal text: conversion is linear in the
length, and clients need no text limits (CPython refuses int-to-text
conversion past 4300 digits by default).
"""

from apn_mojo import Integer, Rational
from apn_mojo.ball import Ball
from apn_mojo.complex_ball import ComplexBall
from judgment_core import LiteralValue, PolyTerm, PolyValue

from jd_runtime import Fail, LIB_SHAPE, Reader, Writer


def dec_integer(mut r: Reader) raises Fail -> Integer:
    var sign = r.u8()
    if sign > 1:
        raise Fail.lib(LIB_SHAPE, "an integer sign that is not 0 or 1")
    var k = r.count()
    var mag = r.bytes(k)
    if k == 0:
        if sign == 1:
            raise Fail.lib(LIB_SHAPE, "a negative zero")
        return Integer(0)
    if mag[k - 1] == 0:
        raise Fail.lib(LIB_SHAPE, "an integer magnitude with a trailing zero byte")
    try:
        return Integer.from_bytes(Span(mag), negative=sign == 1)
    except e:
        raise Fail.lib(LIB_SHAPE, String("an integer the core cannot read: ", e))


def enc_integer(mut w: Writer, v: Integer) raises Fail:
    var mag = v.to_bytes()
    w.u8(UInt8(1) if v.sign() < 0 else UInt8(0))
    w.count(len(mag))
    w.bytes(Span(mag))


def dec_rational(mut r: Reader) raises Fail -> Rational:
    var n = dec_integer(r)
    var d = dec_integer(r)
    if d.sign() == 0:
        raise Fail.lib(LIB_SHAPE, "a rational with a zero denominator")
    try:
        return Rational(n, d)
    except e:
        raise Fail.lib(LIB_SHAPE, String("a rational the core cannot read: ", e))


def enc_rational(mut w: Writer, v: Rational) raises Fail:
    enc_integer(w, v.numerator())
    enc_integer(w, v.denominator())


def _ball_parts(v: ComplexBall) raises Fail -> List[Rational]:
    try:
        var re = v.real()
        var im = v.imag()
        return [re.midpoint_rational(), Ball(re.radius()).midpoint_rational(), im.midpoint_rational(),
                Ball(im.radius()).midpoint_rational()]
    except e:
        raise Fail.lib(LIB_SHAPE, String("a ball the core cannot write: ", e))


def enc_complex_ball(mut w: Writer, v: ComplexBall) raises Fail:
    for q in _ball_parts(v):
        enc_rational(w, q)


def dec_poly_value(mut r: Reader) raises Fail -> PolyValue:
    var terms = List[PolyTerm]()
    for _ in range(r.count()):
        var monomial = List[Tuple[Int64, UInt32]]()
        for _ in range(r.count()):
            var x = Int64(r.int())
            var e = r.u32()
            monomial.append((x, e))
        var c = dec_rational(r)
        terms.append(PolyTerm(monomial^, c^))
    return PolyValue(terms^)


def enc_poly_value(mut w: Writer, v: PolyValue) raises Fail:
    w.count(len(v.terms))
    for t in v.terms:
        w.count(len(t.monomial))
        for m in t.monomial:
            w.int(Int(m[0]))
            w.u32(m[1])
        enc_rational(w, t.coefficient)


def dec_poly_term(mut r: Reader) raises Fail -> PolyTerm:
    var monomial = List[Tuple[Int64, UInt32]]()
    for _ in range(r.count()):
        var x = Int64(r.int())
        var e = r.u32()
        monomial.append((x, e))
    var c = dec_rational(r)
    return PolyTerm(monomial^, c^)


def enc_poly_term(mut w: Writer, t: PolyTerm) raises Fail:
    w.count(len(t.monomial))
    for m in t.monomial:
        w.int(Int(m[0]))
        w.u32(m[1])
    enc_rational(w, t.coefficient)


def dec_literal_value(mut r: Reader) raises Fail -> LiteralValue:
    var tag = r.u8()
    if tag == 1:
        return LiteralValue(dec_integer(r))
    if tag == 2:
        return LiteralValue(dec_rational(r))
    if tag == 3:
        return LiteralValue(dec_poly_value(r))
    raise Fail.lib(LIB_SHAPE, "a literal value tag that is not 1, 2 or 3")


def _literal_integer(v: LiteralValue) raises Fail -> Integer:
    try:
        return v.integer()
    except e:
        raise Fail.lib(LIB_SHAPE, String(e))


def _literal_rational(v: LiteralValue) raises Fail -> Rational:
    try:
        return v.rational()
    except e:
        raise Fail.lib(LIB_SHAPE, String(e))


def _literal_polynomial(v: LiteralValue) raises Fail -> PolyValue:
    try:
        return v.polynomial()
    except e:
        raise Fail.lib(LIB_SHAPE, String(e))


def enc_literal_value(mut w: Writer, v: LiteralValue) raises Fail:
    if v.is_integer():
        w.u8(1)
        enc_integer(w, _literal_integer(v))
    elif v.is_polynomial():
        w.u8(3)
        enc_poly_value(w, _literal_polynomial(v))
    else:
        w.u8(2)
        enc_rational(w, _literal_rational(v))
