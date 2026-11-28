"""Enclosures and exact coordinate evidence for the extended scalar carrier."""
from apn_mojo import Rational
from apn_mojo.ball import Ball, BallContext
from apn_mojo.complex_ball import ComplexBall, add, multiply, divide, abs, contains_zero, overlaps
from ._numeric_types import ExactValue, InfiniteClass, NumericValue
from ._numeric_exact import _Coord, _q, _coords, _cz, _rational, _cs, _ca, _cm, _cb, _bounded


@fieldwise_init
struct _Number(ImplicitlyCopyable):
    # 0 finite, 1 directed (ball is an unnormalized representative), 2 Cinf,
    # 3 Indeterminate, 4 unavailable. Exact coordinates refer to the ball.
    var kind: Int
    var ball: Optional[ComplexBall]
    var re: Optional[_Coord]
    var im: Optional[_Coord]
    var reason: String


def _unknown(reason: String = "unresolved boundary at the precision limit") -> _Number:
    return _Number(4, None, None, None, reason)


def _class(kind: Int) -> _Number:
    return _Number(kind, None, None, None, "")


def _exact_ball_coordinate(ball: Ball) raises -> Optional[_Coord]:
    if not ball.is_exact():
        return None
    if ball.midpoint().is_zero():
        return _q()
    var exponent = ball.midpoint().exponent()
    if exponent < -4096 or exponent > 4096 or ball.precision() > 4096:
        return None
    return _bounded(_q(ball.midpoint_rational()))


@no_inline
def _finite(ball: ComplexBall, re: Optional[_Coord] = None, im: Optional[_Coord] = None) raises -> _Number:
    if not ball.is_finite():
        return _unknown("ball operation could not enclose a finite value")
    var r = re
    var i = im
    if not r:
        r = _exact_ball_coordinate(ball.real())
    if not i:
        i = _exact_ball_coordinate(ball.imag())
    return _Number(0, ball, r, i, "")


@no_inline
def _exact(x: ExactValue, bits: Int) raises -> _Number:
    var pair = _coords(x)
    return _finite(ComplexBall(_cb(pair[0], bits), _cb(pair[1], bits)), pair[0], pair[1])


def _integer(n: Int, bits: Int, imaginary: Bool = False) raises -> _Number:
    return _exact(ExactValue(Rational(0) if imaginary else Rational(n), Rational(n) if imaginary else Rational(0)), bits)


@no_inline
def _with_exact(ball: ComplexBall, re: Optional[_Coord], im: Optional[_Coord], bits: Int) raises -> _Number:
    var r = _bounded(re)
    var i = _bounded(im)
    return _finite(ComplexBall(_cb(r.value(), bits) if r else ball.real(), _cb(i.value(), bits) if i else ball.imag()), r, i)


def _sign(x: _Number, imaginary: Bool = False) raises -> Int:
    # -1/0/1 certain sign, 2 undecided. Only finite/directed carry coordinates.
    if x.kind > 1:
        return 2
    if _cz(x.im if imaginary else x.re):
        return 0
    var part = x.ball.value().imag() if imaginary else x.ball.value().real()
    var result = part.sign_if_certain()
    return result.value() if result else 2


def _zero(x: _Number) raises -> Int:
    # 1 zero, 0 nonzero, -1 undecided.
    if x.kind == 4:
        return -1
    if x.kind != 0:
        return 0
    if _cz(x.re) and _cz(x.im):
        return 1
    if not contains_zero(x.ball.value()):
        return 0
    return -1


@no_inline
def _neg(x: _Number, bits: Int) raises -> _Number:
    if x.kind > 1:
        return x.copy()
    var result = _with_exact(-x.ball.value(), _cs(x.re, Rational(-1)), _cs(x.im, Rational(-1)), bits)
    result.kind = x.kind
    return result^


@no_inline
def _finite_add(x: _Number, y: _Number, bits: Int) raises -> _Number:
    return _with_exact(add(x.ball.value(), y.ball.value(), context=BallContext(bits)), _ca(x.re, y.re), _ca(x.im, y.im), bits)


@no_inline
def _finite_mul(x: _Number, y: _Number, bits: Int) raises -> _Number:
    var re = _ca(_cm(x.re, y.re), _cs(_cm(x.im, y.im), Rational(-1)))
    var im = _ca(_cm(x.re, y.im), _cm(x.im, y.re))
    return _with_exact(multiply(x.ball.value(), y.ball.value(), context=BallContext(bits)), re, im, bits)


def _direction(x: _Number) raises -> _Number:
    if x.kind == 4:
        return x.copy()
    if x.kind != 0:
        return _class(3)
    var zero = _zero(x)
    if zero < 0:
        return _unknown("direction may be zero")
    if zero == 1:
        return _class(3)
    var result = x.copy()
    result.kind = 1
    return result^


@no_inline
def _same_direction(x: _Number, y: _Number, bits: Int) raises -> Int:
    var conjugate = y.copy()
    conjugate.kind = 0
    conjugate.im = _cs(y.im, Rational(-1))
    conjugate.ball = ComplexBall(y.ball.value().real(), -y.ball.value().imag())
    var cross = _finite_mul(x, conjugate, bits)
    var im = _sign(cross, True)
    var re = _sign(cross)
    if im == 0 and re == 1:
        return 1
    if (im != 0 and im != 2) or re == -1:
        return 0
    return -1


@no_inline
def _plus(x: _Number, y: _Number, bits: Int) raises -> _Number:
    if x.kind == 3 or y.kind == 3:
        return _class(3)
    if x.kind == 4 or y.kind == 4:
        return _unknown()
    if x.kind == 0 and y.kind == 0:
        return _finite_add(x, y, bits)
    if x.kind == 0:
        return y.copy()
    if y.kind == 0:
        return x.copy()
    if x.kind == 1 and y.kind == 1:
        var same = _same_direction(x, y, bits)
        return x.copy() if same == 1 else _class(3) if same == 0 else _unknown("infinity directions may coincide")
    return _class(3)


@no_inline
def _times(x: _Number, y: _Number, bits: Int) raises -> _Number:
    if x.kind == 3 or y.kind == 3:
        return _class(3)
    if x.kind == 4 or y.kind == 4:
        return _unknown()
    if x.kind == 0 and y.kind == 0:
        return _finite_mul(x, y, bits)
    var zx = _zero(x)
    var zy = _zero(y)
    if zx == 1 or zy == 1:
        return _class(3)
    if zx < 0 or zy < 0:
        return _unknown("finite factor may be zero")
    if x.kind == 2 or y.kind == 2:
        return _class(2)
    return _direction(_finite_mul(x, y, bits))


@no_inline
def _inv(x: _Number, bits: Int) raises -> _Number:
    if x.kind == 4 or x.kind == 3:
        return x.copy()
    if x.kind != 0:
        return _integer(0, bits)
    var zero = _zero(x)
    if zero == 1:
        return _class(2)
    if zero < 0:
        return _unknown("divisor may be zero")
    var norm = _rational(_ca(_cm(x.re, x.re), _cm(x.im, x.im)))
    var re: Optional[_Coord] = None
    var im: Optional[_Coord] = None
    if norm and norm.value():
        re = _cs(x.re, Rational(1) / norm.value())
        im = _cs(x.im, -Rational(1) / norm.value())
    elif _cz(x.im):
        im = _q()
    elif _cz(x.re):
        re = _q()
    return _with_exact(divide(_integer(1, bits).ball.value(), x.ball.value(), context=BallContext(bits)), re, im, bits)


@no_inline
def _public(x: _Number, bits: Int) raises -> NumericValue:
    if x.kind == 0:
        return NumericValue(NumericValue.BALL, x.ball, None, "")
    if x.kind == 4:
        return NumericValue(NumericValue.INCONCLUSIVE, None, None, x.reason)
    var direction: Optional[ComplexBall] = None
    if x.kind == 1:
        var c = BallContext(bits)
        direction = divide(x.ball.value(), ComplexBall(abs(x.ball.value(), context=c)), context=c)
        if not direction.value().is_finite():
            return NumericValue(NumericValue.INCONCLUSIVE, None, None, "direction normalization needs more precision")
    return NumericValue(NumericValue.INFINITE, None, InfiniteClass(UInt8(x.kind - 1), direction), "")
