"""F-1 formulas with exact cut closures and generated F-2 infinity values."""
from apn_mojo import Integer, Rational
from apn_mojo.ball import Ball, BallContext, exp as real_exp, sinh as real_sinh, cosh as real_cosh
from apn_mojo.complex_ball import ComplexBall, exp, log, sqrt, sin, cos, pow_int
from ._numeric_types import ExactValue
from ._numeric_exact import _Coord, _q, _cz, _rational, _cs, _cm, _ca, _root, _cb, _half_turn
from ._numeric_values import _Number, _finite, _with_exact, _exact, _integer, _class, _unknown, _zero, _sign, _neg, _plus, _times, _inv, _direction, _finite_mul
from ._elementary_tables import _elementary_rows


def _pi(bits: Int, imaginary: Bool = False, factor: Rational = Rational(1)) raises -> _Number:
    return _exact(ExactValue(pi_re=Rational(0) if imaginary else factor, pi_im=factor if imaginary else Rational(0)), bits)


@no_inline
def _sqrt_finite(x: _Number, bits: Int) raises -> _Number:
    var sx = _sign(x)
    var sy = _sign(x, True)
    if sy == 2 and sx != 1:
        return _unknown("square-root ball intersects its cut")
    var re: Optional[_Coord] = None
    var im: Optional[_Coord] = None
    var q = _rational(x.re)
    if sy == 0 and q:
        var root = _q()
        _root(root, Rational(1), abs(q.value()))
        re = _q() if q.value().sign() < 0 else root
        im = root if q.value().sign() < 0 else _q()
    elif sy == 0 and sx == 1:
        im = _q()
    elif sy == 0 and sx == -1:
        re = _q()
    return _with_exact(sqrt(x.ball.value(), context=BallContext(bits)), re, im, bits)


@no_inline
def _sqrt(x: _Number, bits: Int) raises -> _Number:
    if x.kind > 1:
        return x
    if x.kind == 1:
        var finite = x
        finite.kind = 0
        return _direction(_sqrt_finite(finite, bits))
    return _sqrt_finite(x, bits)


@no_inline
def _log(x: _Number, bits: Int) raises -> _Number:
    if x.kind == 3 or x.kind == 4:
        return x
    if x.kind != 0:
        return _direction(_integer(1, bits))
    var zero = _zero(x)
    if zero == 1:
        return _direction(_integer(-1, bits))
    if zero < 0:
        return _unknown("logarithm argument may be zero")
    var sx = _sign(x)
    var sy = _sign(x, True)
    if sy == 2 and sx != 1:
        return _unknown("logarithm ball intersects its cut")
    var re: Optional[_Coord] = None
    var im: Optional[_Coord] = None
    if sy == 0 and sx == 1:
        im = _q()
    elif sy == 0 and sx == -1:
        im = _q(Rational(0), Rational(1))
    elif sx == 0 and (sy == 1 or sy == -1):
        im = _q(Rational(0), Rational(sy, 2))
    var norm = _rational(_ca(_cm(x.re, x.re), _cm(x.im, x.im)))
    if norm and norm.value() == Rational(1):
        re = _q()
    return _with_exact(log(x.ball.value(), context=BallContext(bits)), re, im, bits)


@no_inline
def _exp(x: _Number, bits: Int) raises -> _Number:
    if x.kind == 4 or x.kind == 3:
        return x
    if x.kind == 2:
        return _class(3)
    if x.kind == 1:
        var sx = _sign(x)
        var sy = _sign(x, True)
        if sx == -1:
            return _integer(0, bits)
        if sx == 0:
            return _class(3)
        if sx == 1 and sy == 0:
            return _direction(_integer(1, bits))
        if sx == 1 and sy != 2:
            return _class(2)
        return _unknown("exponential infinity direction needs a sign decision")
    var quadrant = _half_turn(x.im)
    if quadrant:
        var amp = _finite(ComplexBall(real_exp(x.ball.value().real(), context=BallContext(bits)), Ball(0, precision=bits)))
        if _cz(x.re):
            amp = _integer(1, bits)
        var q = quadrant.value()
        return _times(amp, _integer(1 if q < 2 else -1, bits, q % 2 == 1), bits)
    return _finite(exp(x.ball.value(), context=BallContext(bits)))


@no_inline
def _trig(x: _Number, cosine: Bool, bits: Int) raises -> _Number:
    var quadrant = _half_turn(x.re)
    if quadrant:
        var q = (quadrant.value() + (1 if cosine else 0)) % 4
        var imaginary = q % 2 == 0
        var part = real_sinh(x.ball.value().imag(), context=BallContext(bits)) if imaginary else real_cosh(x.ball.value().imag(), context=BallContext(bits))
        var result = _finite(ComplexBall(Ball(0, precision=bits) if imaginary else part, part if imaginary else Ball(0, precision=bits)))
        # sin(x+iy): (sin x)cosh y + i(cos x)sinh y;
        # cos(x+iy): (cos x)cosh y - i(sin x)sinh y.
        if q >= 2:
            result = _neg(result, bits)
        return result
    var ball = cos(x.ball.value(), context=BallContext(bits)) if cosine else sin(x.ball.value(), context=BallContext(bits))
    return _with_exact(ball, None, Optional[_Coord](_q()) if _cz(x.im) else None, bits)


def _table(code: Int, bits: Int) raises -> _Number:
    if code < 2:
        return _class(3 if code == 0 else 2)
    if code < 7:
        return _integer(0 if code == 2 else 1 if code == 3 or code == 5 else -1, bits, code >= 5)
    if code < 11:
        return _direction(_integer(1 if code == 7 or code == 9 else -1, bits, code >= 9))
    return _pi(bits, code >= 13, Rational(-1 if code == 12 or code == 14 else 1, 2))


def _infinite_function(kind: Int, x: _Number, bits: Int) raises -> _Number:
    if x.kind == 4 or x.kind == 3:
        return x
    var row = _elementary_rows()[kind].copy()
    if x.kind == 2:
        return _table(row[8], bits)
    var sx = _sign(x)
    var sy = _sign(x, True)
    if sx == 2 or sy == 2:
        return _unknown("function's infinity quadrant is undecided")
    var column = (0 if sx > 0 else 1) if sy == 0 else (2 if sy > 0 else 3) if sx == 0 else (4 if sx > 0 else 5) if sy > 0 else (7 if sx > 0 else 6)
    return _table(row[column], bits)


def _trig_or_hyp(kind: Int, x: _Number, bits: Int) raises -> _Number:
    if kind < 2:
        return _trig(x, kind == 1, bits)
    var i = _integer(1, bits, True)
    var result = _trig(_times(i, x, bits), kind == 3, bits)
    return _times(_neg(i, bits), result, bits) if kind == 2 else result


def _arcsin_finite(x: _Number, bits: Int) raises -> _Number:
    var i = _integer(1, bits, True)
    var one = _integer(1, bits)
    var square = _times(x, x, bits)
    var complement = _plus(one, _neg(square, bits), bits)
    var root = _sqrt(complement, bits)
    var result = _times(_neg(i, bits), _log(_plus(_times(i, x, bits), root, bits), bits), bits)
    var sign = _sign(complement)
    if result.kind == 0 and _cz(x.im) and (sign == 0 or sign == 1):
        # On [-1,1], i*x + sqrt(1-x*x) is exactly on the unit circle.
        return _with_exact(result.ball.value(), result.re, _q(), bits)
    return result


def _elementary_direct(kind: Int, x: _Number, bits: Int) raises -> _Number:
    if x.kind != 0:
        return _infinite_function(kind, x, bits)
    if kind < 4:
        return _trig_or_hyp(kind, x, bits)
    if kind < 12:
        var offset = 0 if kind < 8 else 2
        var a = _trig_or_hyp(offset, x, bits)
        var b = _trig_or_hyp(offset + 1, x, bits)
        var op = (kind - 4) % 4
        return _times(a, _inv(b, bits), bits) if op == 0 else _times(b, _inv(a, bits), bits) if op == 1 else _inv(b if op == 2 else a, bits)
    if kind == 12:
        return _arcsin_finite(x, bits)
    if kind == 13:
        return _plus(_pi(bits, False, Rational(1, 2)), _neg(_arcsin_finite(x, bits), bits), bits)
    var i = _integer(1, bits, True)
    var one = _integer(1, bits)
    var half = _exact(ExactValue(Rational(1, 2)), bits)
    if kind == 14 or kind == 20:
        var u = _times(i, x, bits) if kind == 14 else x
        var a = _log(_plus(one, u, bits), bits)
        var b = _log(_plus(one, _neg(u, bits), bits), bits)
        var difference = _plus(b, _neg(a, bits), bits) if kind == 14 else _plus(a, _neg(b, bits), bits)
        var result = _times(_times(i, half, bits) if kind == 14 else half, difference, bits)
        if kind == 14 and result.kind == 0 and _cz(x.im):
            # 1+i*x and 1-i*x have equal moduli for real x; their log real
            # parts cancel exactly even when the separate balls overlap.
            return _with_exact(result.ball.value(), result.re, _q(), bits)
        return result
    if kind == 18:
        return _log(_plus(x, _sqrt(_plus(_times(x, x, bits), one, bits), bits), bits), bits)
    var root = _times(_sqrt(_plus(x, one, bits), bits), _sqrt(_plus(x, _neg(one, bits), bits), bits), bits)
    return _log(_plus(x, root, bits), bits)


@no_inline
def _elementary(kind: Int, x: _Number, bits: Int) raises -> _Number:
    if x.kind != 0:
        return _infinite_function(kind, x, bits)
    if kind < 15 or kind == 18 or kind == 19 or kind == 20:
        return _elementary_direct(kind, x, bits)
    if kind == 15 or kind == 21:
        var zero = _zero(x)
        if zero == 1:
            return _pi(bits, kind == 21, Rational(1, 2))
        if zero < 0:
            return _unknown("exceptional inverse-function value may apply")
    var target = 14 if kind == 15 else 13 if kind == 16 else 12 if kind == 17 else 20 if kind == 21 else 19 if kind == 22 else 18
    return _elementary_direct(target, _inv(x, bits), bits)


@no_inline
def _power(x: _Number, y: _Number, bits: Int) raises -> _Number:
    if x.kind == 3 or y.kind == 3:
        return _class(3)
    if x.kind == 4 or y.kind == 4:
        return _unknown()
    if y.kind == 2:
        return _class(3)
    if y.kind == 1:
        var s = _sign(y)
        var zero = _zero(x)
        if zero < 0:
            return _unknown()
        if zero == 1 or x.kind > 0:
            if s == -1:
                return _class(2) if zero == 1 else _integer(0, bits)
            if s == 0:
                return _class(3)
            if s == 1:
                if zero == 1:
                    return _integer(0, bits)
                if x.kind == 1 and _sign(x) == 1 and _sign(x, True) == 0 and _sign(y, True) == 0:
                    return _direction(_integer(1, bits))
                return _class(2)
            return _unknown()
        var one_test = _zero(_plus(x, _integer(-1, bits), bits))
        if one_test == 1:
            return _class(3)
        if one_test < 0:
            return _unknown()
        var direction = y
        direction.kind = 0
        return _exp(_direction(_times(direction, _log(x, bits), bits)), bits)
    var exponent = _rational(y.re) if _cz(y.im) else None
    if exponent and exponent.value().denominator() == 1:
        var n = exponent.value().numerator()
        var zero = _zero(x)
        if zero < 0:
            return _unknown()
        if not n:
            return _integer(1, bits) if x.kind == 0 and zero == 0 else _class(3)
        if zero == 1:
            return _integer(0, bits) if n.sign() > 0 else _class(2)
        if x.kind > 0 and n.sign() < 0:
            return _integer(0, bits)
        if x.kind == 2:
            return x
        # Repeated squaring preserves exact coordinates at boundaries.
        var base = _inv(x, bits) if n.sign() < 0 else x
        var magnitude = -n if n.sign() < 0 else n
        var result = _integer(1, bits)
        while magnitude:
            if magnitude % Integer(2):
                result = _times(result, base, bits)
            magnitude //= Integer(2)
            if magnitude:
                base = _times(base, base, bits)
        return result
    var zero = _zero(x)
    if zero < 0:
        return _unknown()
    if x.kind == 0 and zero == 0:
        return _exp(_times(y, _log(x, bits), bits), bits)
    var s = _sign(y)
    if s == 2:
        return _unknown()
    if s == 0:
        return _class(3)
    if zero == 1:
        return _integer(0, bits) if s > 0 else _class(2)
    if s < 0:
        return _integer(0, bits)
    if x.kind == 2:
        return _class(2)
    var imaginary = _sign(y, True)
    if imaginary == 2:
        return _unknown()
    if imaginary != 0:
        return _class(2)
    var representative = x
    representative.kind = 0
    var angle = _log(representative, bits)
    if angle.kind != 0:
        return angle
    var phase = _finite(ComplexBall(Ball(0, precision=bits), angle.ball.value().imag()), _q(), angle.im)
    return _direction(_exp(_times(y, phase, bits), bits))
