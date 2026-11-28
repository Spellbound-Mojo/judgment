"""Conservative three-valued decisions, including extended-real order."""
from apn_mojo import Rational
from apn_mojo.ball import Ball, contains_integer
from apn_mojo.complex_ball import ComplexBall, overlaps
from ._numeric_exact import _q, _cz, _rational, _ca, _cs
from ._numeric_values import _Number, _finite, _class, _unknown, _integer, _zero, _sign, _plus, _neg, _same_direction
from ._op_codes import _OpCode


def _not(a: Int) -> Int:
    return 1 - a if a >= 0 else -1


def _and(a: Int, b: Int) -> Int:
    return 0 if a == 0 or b == 0 else 1 if a == 1 and b == 1 else -1


def _or(a: Int, b: Int) -> Int:
    return 1 if a == 1 or b == 1 else 0 if a == 0 and b == 0 else -1


@no_inline
def _equal(x: _Number, y: _Number, bits: Int) raises -> Int:
    if x.kind == 4 or y.kind == 4:
        return -1
    if x.kind != y.kind:
        return 0
    if x.kind == 1:
        return _same_direction(x, y, bits)
    if x.kind >= 2:
        return 1
    var difference = _plus(x, _neg(y, bits), bits)
    var zero = _zero(difference)
    if zero >= 0:
        return zero
    return -1 if overlaps(x.ball.value(), y.ball.value()) else 0


def _real(x: _Number) raises -> Int:
    if x.kind == 4:
        return -1
    if x.kind != 0:
        return 0
    var sign = _sign(x, True)
    return -1 if sign == 2 else 1 if sign == 0 else 0


@no_inline
def _integral(x: _Number) raises -> Int:
    var real = _real(x)
    if real != 1:
        return real
    var q = _rational(x.re)
    if q:
        return 1 if q.value().denominator() == 1 else 0
    if x.re and x.re.value().pi:
        return 0
    return -1 if contains_integer(x.ball.value().real()) else 0


def _coordinate(x: _Number, imaginary: Bool, bits: Int) raises -> _Number:
    if x.kind == 4:
        return x
    if x.kind != 0:
        return _class(3)
    return _finite(ComplexBall(x.ball.value().imag() if imaginary else x.ball.value().real(), Ball(0, precision=bits)), x.im if imaginary else x.re, _q())


def _ordered(x: _Number) raises -> Int:
    # 0 finite real, -2/+2 real infinities, 3 outside extended reals, 4 unknown.
    if x.kind == 4:
        return 4
    if x.kind >= 2:
        return 3
    var sy = _sign(x, True)
    if sy == 2:
        return 4
    if sy != 0:
        return 3
    if x.kind == 0:
        return 0
    var sx = _sign(x)
    return 4 if sx == 2 else 2 * sx


@no_inline
def _compare(x: _Number, y: _Number, le: Bool, bits: Int) raises -> Int:
    var a = _ordered(x)
    var b = _ordered(y)
    if a == 3 or b == 3:
        return 0
    if a == 4 or b == 4:
        return -1
    if a != 0 or b != 0:
        return 1 if (a <= b if le else a < b) else 0
    var diff = _plus(x, _neg(y, bits), bits)
    var sign = _sign(diff)
    if sign != 2:
        return 1 if (sign <= 0 if le else sign < 0) else 0
    return -1


@no_inline
def _offcut(function: _OpCode, x: _Number, bits: Int) raises -> Int:
    if x.kind == 4:
        return -1
    if x.kind != 0:
        # F-5 defines cuts through re/im, which are Indeterminate here.
        return 1
    var real_axis = not function.is_vertical_cut()
    var u = _coordinate(x, not real_axis, bits)
    var perpendicular = _coordinate(x, real_axis, bits)
    var axis = _zero(perpendicular)
    if axis == 0:
        return 1
    var zero = _integer(0, bits)
    var one = _integer(1, bits)
    var minus_one = _integer(-1, bits)
    var inside: Int
    if function == _OpCode.LOG or function == _OpCode.SQRT or function == _OpCode.ARCCOSH:
        inside = _compare(u, one if function == _OpCode.ARCCOSH else zero, function == _OpCode.LOG, bits)
    elif function == _OpCode.ARCSECH:
        inside = _or(_compare(one, u, False, bits), _compare(u, zero, False, bits))
    elif function == _OpCode.ARCCOT or function == _OpCode.ARCSEC or function == _OpCode.ARCCSC or function == _OpCode.ARCCOTH or function == _OpCode.ARCCSCH:
        inside = _or(_and(_compare(zero, u, False, bits), _compare(u, one, False, bits)), _and(_compare(minus_one, u, False, bits), _compare(u, zero, False, bits)))
    else:
        inside = _or(_compare(one, u, False, bits), _compare(u, minus_one, False, bits))
    return _not(_and(axis, inside))
