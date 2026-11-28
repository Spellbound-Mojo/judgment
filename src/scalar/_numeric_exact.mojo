"""Small exact coordinate algebra used only to certify numeric boundaries."""
from apn_mojo import Integer, Rational
from apn_mojo.rational import root_exact
from apn_mojo.ball import Ball, BallContext, pi_ball, sqrt, add, multiply
from ._numeric_types import ExactValue


@fieldwise_init
struct _Coord(ImplicitlyCopyable):
    var a: Rational
    var pi: Rational
    var roots: List[Tuple[Rational, Rational]]

    def __init__(out self, *, copy: Self):
        self.a = copy.a
        self.pi = copy.pi
        self.roots = copy.roots.copy()


def _q(a: Rational = Rational(0), pi: Rational = Rational(0)) -> _Coord:
    return _Coord(a, pi, [])


@no_inline
def _root(mut x: _Coord, coefficient: Rational, radicand: Rational) raises:
    if not coefficient or not radicand:
        return
    var exact = root_exact(radicand, Integer(2))
    if exact:
        x.a += coefficient * exact.value()
        return
    for i in range(len(x.roots)):
        var ratio = root_exact(radicand / x.roots[i][1], Integer(2))
        if ratio:
            x.roots[i] = (x.roots[i][0] + coefficient * ratio.value(), x.roots[i][1])
            if not x.roots[i][0]:
                _ = x.roots.pop(i)
            return
    x.roots.append((coefficient, radicand))


@no_inline
def _coords(x: ExactValue) raises -> Tuple[_Coord, _Coord]:
    var re = _q(x.re, x.pi_re)
    var im = _q(x.im, x.pi_im)
    for pair in x.roots:
        if pair[1].sign() < 0:
            _root(im, pair[0], -pair[1])
        else:
            _root(re, pair[0], pair[1])
    return (re^, im^)


def _cz(x: Optional[_Coord]) -> Bool:
    if not x:
        return False
    return not x.value().a and not x.value().pi and not len(x.value().roots)


def _rational(x: Optional[_Coord]) -> Optional[Rational]:
    if x and not x.value().pi and not len(x.value().roots):
        return x.value().a
    return None


def _cs(x: Optional[_Coord], factor: Rational) raises -> Optional[_Coord]:
    if not factor:
        return _q()
    if not x:
        return None
    var result = _q(x.value().a * factor, x.value().pi * factor)
    for term in x.value().roots:
        result.roots.append((term[0] * factor, term[1]))
    return result^


@no_inline
def _ca(x: Optional[_Coord], y: Optional[_Coord]) raises -> Optional[_Coord]:
    if not x or not y:
        return None
    var result = x.value().copy()
    result.a += y.value().a
    result.pi += y.value().pi
    for term in y.value().roots:
        _root(result, term[0], term[1])
    return result^


@no_inline
def _cm(x: Optional[_Coord], y: Optional[_Coord]) raises -> Optional[_Coord]:
    if _cz(x) or _cz(y):
        return _q()
    if not x or not y:
        return None
    var a = x.value()
    var b = y.value()
    if (a.pi and (b.pi or len(b.roots))) or (b.pi and len(a.roots)):
        return None
    # Exact metadata is optional. Bound its expansion independently of depth.
    if len(a.roots) * len(b.roots) > 64:
        return None
    var result = _q(a.a * b.a, a.a * b.pi + b.a * a.pi)
    for term in a.roots:
        _root(result, term[0] * b.a, term[1])
    for term in b.roots:
        _root(result, term[0] * a.a, term[1])
    for left in a.roots:
        for right in b.roots:
            _root(result, left[0] * right[0], left[1] * right[1])
    return result^


@no_inline
def _cb(x: _Coord, bits: Int) raises -> Ball:
    var c = BallContext(bits)
    var result = Ball(x.a, precision=bits)
    if x.pi:
        result = add(result, multiply(Ball(x.pi, precision=bits), pi_ball(bits + 8), context=c), context=c)
    for term in x.roots:
        result = add(result, multiply(Ball(term[0], precision=bits), sqrt(Ball(term[1], precision=bits), context=c), context=c), context=c)
    return result


def _half_turn(x: Optional[_Coord]) raises -> Optional[Int]:
    # The quadrant of an exact integer multiple of pi/2, without Float64.
    if not x or x.value().a or len(x.value().roots):
        return None
    var n = x.value().pi * Rational(2)
    if n.denominator() != 1:
        return None
    var quadrant = Int(n.numerator() % Integer(4))
    return (quadrant + 4) % 4


def _bounded(x: Optional[_Coord]) -> Optional[_Coord]:
    if not x:
        return None
    var size = x.value().a.numerator().magnitude_bit_length() + x.value().a.denominator().magnitude_bit_length()
    size += x.value().pi.numerator().magnitude_bit_length() + x.value().pi.denominator().magnitude_bit_length()
    for pair in x.value().roots:
        for q in [pair[0], pair[1]]:
            size += q.numerator().magnitude_bit_length() + q.denominator().magnitude_bit_length()
        if size > 4096:
            return None
    return x if size <= 4096 else None
