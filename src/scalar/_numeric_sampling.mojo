"""Exact affine cut arrangements and deterministic structured sample points."""
from apn_mojo import Rational
from apn_mojo.rational import maximum as rational_max
from apn_mojo.ball import Ball
from std.collections import Dict
from std.iter import iter
from fp.iteration import any, collect_list, map
from ._numeric_types import ExactValue
from ._numeric_exact import _Coord, _q, _coords, _rational, _ca, _cs, _cz, _cb
from ._numeric_values import _Number, _exact, _integer, _plus, _times, _inv, _neg
from ._numeric_functions import _pi
from ._numeric_program import _Program
from ._numeric_run import _run
from ._op_codes import _OpCode


@fieldwise_init
struct _XY(ImplicitlyCopyable):
    var x: _Coord
    var y: _Coord


@fieldwise_init
struct _Line(ImplicitlyCopyable):
    var a: Rational
    var b: Rational
    var c: _Coord


@fieldwise_init
struct _Linear(ImplicitlyCopyable):
    var a: _Number
    var b: _Number
    var valid: Bool


def _xy(re: Rational = Rational(0), im: Rational = Rational(0), pi_re: Rational = Rational(0), pi_im: Rational = Rational(0)) -> _XY:
    return _XY(_q(re, pi_re), _q(im, pi_im))


def _external(var point: _XY) -> ExactValue:
    var roots = point.x.roots.copy()
    for pair in point.y.roots:
        roots.append((pair[0], -pair[1]))
    return ExactValue(point.x.a, point.y.a, point.x.pi, point.y.pi, roots^)


def _as_xy(x: _Number) -> Optional[_XY]:
    if x.kind == 0 and x.re and x.im:
        return _XY(x.re.value(), x.im.value())
    return None


def _coord_sign(x: _Coord, bits: Int, maximum: Int) raises -> Int:
    if _cz(x):
        return 0
    var precision = bits
    while True:
        var sign = _cb(x, precision).sign_if_certain()
        if sign:
            return sign.value()
        if precision == maximum: raise Error("sample arrangement needs more precision to order exact boundaries")
        precision = maximum if precision > maximum // 2 else min(maximum, precision * 2)


def _difference(a: _Coord, b: _Coord) raises -> _Coord:
    return _ca(a, _cs(b, Rational(-1))).value()


def _side(line: _Line, point: _XY) raises -> _Coord:
    return _difference(_ca(_cs(point.x, line.a), _cs(point.y, line.b)).value(), line.c)


def _insert(mut points: List[_XY], p: _XY) raises:
    def same(old: _XY) raises {imm p} -> Bool:
        return _cz(_difference(old.x, p.x)) and _cz(_difference(old.y, p.y))
    if any(iter(points), same):
        return
    points.append(p)


def _line(mut lines: List[_Line], a: Rational, b: Rational, c: _Coord) raises:
    if not a and not b:
        return
    var scale = a if a else b
    var next = _Line(a / scale, b / scale, _cs(c, Rational(1) / scale).value())
    def same(old: _Line) raises {imm next} -> Bool:
        return old.a == next.a and old.b == next.b and _cz(_difference(old.c, next.c))
    if any(iter(lines), same):
        return
    lines.append(next)


def _intersection(a: _Line, b: _Line) raises -> Optional[_XY]:
    var determinant = a.a * b.b - b.a * a.b
    if not determinant:
        return None
    return _XY(_cs(_ca(_cs(a.c, b.b), _cs(b.c, -a.b)), Rational(1) / determinant).value(), _cs(_ca(_cs(b.c, a.a), _cs(a.c, -b.a)), Rational(1) / determinant).value())


def _affine(program: _Program, variable: Int, constants: List[_Number], bits: Int) raises -> List[_Linear]:
    var zero = _integer(0, bits)
    var one = _integer(1, bits)
    var result = List[_Linear]()
    for op in program.ops:
        var value = _Linear(zero, zero, False)
        if op.assignment >= 0:
            value = _Linear(one, zero, op.assignment == variable)
        elif not len(op.args):
            value = _Linear(zero, constants[len(result)], constants[len(result)].kind == 0)
        elif op.code == _OpCode.NEG:
            var x = result[op.args[0]]
            value = _Linear(_neg(x.a, bits), _neg(x.b, bits), x.valid)
        elif op.code == _OpCode.PLUS or op.code == _OpCode.TIMES:
            value = _Linear(zero, zero if op.code == _OpCode.PLUS else one, True)
            for child in op.args:
                var x = result[child]
                if not x.valid or not value.valid:
                    value.valid = False
                    break
                if op.code == _OpCode.PLUS:
                    value.a = _plus(value.a, x.a, bits)
                    value.b = _plus(value.b, x.b, bits)
                else:
                    var av = _cz(value.a.re) and _cz(value.a.im)
                    var ax = _cz(x.a.re) and _cz(x.a.im)
                    if not av and not ax:
                        value.valid = False
                        break
                    value.a = _plus(_times(value.a, x.b, bits), _times(x.a, value.b, bits), bits)
                    value.b = _times(value.b, x.b, bits)
        elif op.code == _OpCode.INV:
            var x = result[op.args[0]]
            if x.valid and _cz(x.a.re) and _cz(x.a.im):
                value = _Linear(zero, _inv(x.b, bits), True)
        if value.valid:
            value.valid = Bool(_as_xy(value.a)) and Bool(_as_xy(value.b))
        result.append(value)
    return result^


def _pi_coefficient(x: _Coord) -> Optional[Rational]:
    if not x.a and not len(x.roots):
        return x.pi
    return None


def _affine_line(mut lines: List[_Line], linear: _Linear, imaginary: Bool, offset: _Coord = _q()) raises:
    if not linear.valid:
        return
    var a = _rational(linear.a.re)
    var b = _rational(linear.a.im)
    var constant = linear.b.im.value() if imaginary else linear.b.re.value()
    var c = _difference(offset, constant)
    if not a or not b:
        a = _pi_coefficient(linear.a.re.value())
        b = _pi_coefficient(linear.a.im.value())
        var coefficient = _pi_coefficient(c)
        if not a or not b or not coefficient:
            return
        c = _q(coefficient.value())
    _line(lines, b.value() if imaginary else a.value(), a.value() if imaginary else -b.value(), c)


def _preimage(linear: _Linear, target: _Number, bits: Int) raises -> Optional[_XY]:
    if not linear.valid or (_cz(linear.a.re) and _cz(linear.a.im)):
        return None
    var numerator = _plus(target, _neg(linear.b, bits), bits)
    var result = _as_xy(_times(numerator, _inv(linear.a, bits), bits))
    if result:
        return result
    # Common pi factors cancel exactly, even though 1/pi itself is outside
    # ExactValue's input field. Do not approximate a missing exact preimage.
    if numerator.re and numerator.im:
        var ar = _pi_coefficient(linear.a.re.value())
        var ai = _pi_coefficient(linear.a.im.value())
        var br = _pi_coefficient(numerator.re.value())
        var bi = _pi_coefficient(numerator.im.value())
        if ar and ai and br and bi:
            var a = _exact(ExactValue(ar.value(), ai.value()), bits)
            var b = _exact(ExactValue(br.value(), bi.value()), bits)
            return _as_xy(_times(b, _inv(a, bits), bits))
    return None


def _arrangement(lines: List[_Line], anchors: List[_XY], bits: Int, maximum: Int) raises -> Tuple[List[_XY], List[_XY]]:
    var on = anchors.copy()
    var bound = Rational(4)
    for point in anchors:
        for c in [point.x, point.y]:
            var ball = _cb(c, maximum)
            var extent = rational_max(abs(ball.lower_rational()), abs(ball.upper_rational())) + Rational(2)
            if extent > bound:
                bound = extent
    for line in lines:
        var intercept = _cs(line.c, Rational(1) / (line.a if line.a else line.b)).value()
        var ball = _cb(intercept, maximum)
        bound = rational_max(bound, rational_max(abs(ball.lower_rational()), abs(ball.upper_rational())) + Rational(2))
    for i in range(len(lines)):
        for j in range(i):
            var intersection = _intersection(lines[i], lines[j])
            if intersection:
                _insert(on, intersection.value())
                for c in [intersection.value().x, intersection.value().y]:
                    var ball = _cb(c, maximum)
                    bound = rational_max(bound, rational_max(abs(ball.lower_rational()), abs(ball.upper_rational())) + Rational(2))
    var box: List[_Line] = [_Line(Rational(1), Rational(0), _q(bound)), _Line(Rational(1), Rational(0), _q(-bound)), _Line(Rational(0), Rational(1), _q(bound)), _Line(Rational(0), Rational(1), _q(-bound))]
    var cells = List[_XY]()
    var pieces = List[_XY]()
    for line in lines:
        var ordered = List[_XY]()
        for point in on:
            if _cz(_side(line, point)):
                _insert(ordered, point)
        for edge in box:
            var crossing = _intersection(line, edge)
            if crossing:
                _insert(ordered, crossing.value())
        # A line's rational tangent gives a total order on its exact points.
        for i in range(1, len(ordered)):
            var j = i
            while j > 0:
                var diff = _difference(ordered[j].x if line.b else ordered[j].y, ordered[j - 1].x if line.b else ordered[j - 1].y)
                if _coord_sign(diff, bits, maximum) >= 0:
                    break
                var saved = ordered[j]
                ordered[j] = ordered[j - 1]
                ordered[j - 1] = saved
                j -= 1
        for j in range(1, len(ordered)):
            var center = _XY(_cs(_ca(ordered[j - 1].x, ordered[j].x), Rational(1, 2)).value(), _cs(_ca(ordered[j - 1].y, ordered[j].y), Rational(1, 2)).value())
            _insert(pieces, center)
            var delta = _q(Rational(1))
            for other in lines:
                var dot = other.a * line.a + other.b * line.b
                if not dot:
                    continue
                var distance = _cs(_side(other, center), Rational(1) / dot).value()
                var sign = _coord_sign(distance, bits, maximum)
                if sign == 0:
                    continue
                if sign < 0:
                    distance = _cs(distance, Rational(-1)).value()
                if _coord_sign(_difference(distance, delta), bits, maximum) < 0:
                    delta = distance
            delta = _cs(delta, Rational(1, 2)).value()
            for sign in [-1, 1]:
                _insert(cells, _XY(_ca(center.x, _cs(delta, line.a * Rational(sign))).value(), _ca(center.y, _cs(delta, line.b * Rational(sign))).value()))
    return (cells^, pieces^)


def _samples(program: _Program, variable: Int, assigned: List[ExactValue], bits: Int,
             maximum: Int) raises -> List[ExactValue]:
    var constants = _run(program, assigned, bits)[0].copy()
    var affine = _affine(program, variable, constants, bits)
    var lines = List[_Line]()
    var branch = List[_XY]()
    var singular = List[_XY]()
    # Primitive cut geometry and conventional function strip boundaries.
    _line(lines, Rational(1), Rational(0), _q())
    _line(lines, Rational(0), Rational(1), _q())
    for op in program.ops:
        if not len(op.args):
            continue
        var a = affine[op.args[0]]
        var vertical = op.code.is_vertical_cut()
        var cut = op.code == _OpCode.LOG or op.code == _OpCode.SQRT or op.code.is_arc() or op.code == _OpCode.POW or op.code == _OpCode.INV
        if cut:
            _affine_line(lines, a, not vertical)
            for n in [-1, 0, 1]:
                var point = _preimage(a, _integer(n, bits, vertical), bits)
                if point:
                    _insert(branch, point.value())
            var root = _preimage(a, _integer(0, bits), bits)
            if root:
                _insert(singular, root.value())
        if op.code == _OpCode.SIN or op.code == _OpCode.COS or op.code == _OpCode.TAN or op.code == _OpCode.COT or op.code == _OpCode.SEC or op.code == _OpCode.CSC:
            for n in [-1, 1]:
                _affine_line(lines, a, False, _q(Rational(0), Rational(n, 2)))
                for im in [-1, 0, 1]:
                    var point = _preimage(a, _plus(_pi(bits, False, Rational(n, 2)), _integer(im, bits, True), bits), bits)
                    if point:
                        _insert(branch, point.value())
        if op.code == _OpCode.EQ or op.code == _OpCode.LT or op.code == _OpCode.LE:
            var left = op.args[0]
            var right = op.args[1]
            for side in range(2):
                var l = left if side == 0 else right
                var r = right if side == 0 else left
                ref child = program.ops[l]
                if (child.code == _OpCode.RE or child.code == _OpCode.IM) and len(child.args):
                    var bound = constants[r]
                    if bound.kind == 0 and bound.re and _cz(bound.im):
                        _affine_line(lines, affine[child.args[0]], child.code == _OpCode.IM, bound.re.value())
                elif affine[l].valid and affine[r].valid:
                    var difference = _Linear(_plus(affine[l].a, _neg(affine[r].a, bits), bits), _plus(affine[l].b, _neg(affine[r].b, bits), bits), True)
                    _affine_line(lines, difference, False)
                    _affine_line(lines, difference, True)
    var arrangement = _arrangement(lines, branch, bits, maximum)
    var points = List[_XY]()
    # Early representatives keep bounded multivariable products useful.
    for x in [-1, 1]:
        for y in [-1, 1]:
            _insert(points, _xy(Rational(x), Rational(y)))
    for point in arrangement[0]:
        _insert(points, point)
    for q in [Rational(-1), Rational(2), Rational(1, 2), Rational(-2), Rational(-1, 2)]:
        _insert(points, _xy(q))
        _insert(points, _xy(Rational(0), q))
    for point in arrangement[1]:
        _insert(points, point)
    for point in branch:
        _insert(points, point)
    for point in singular:
        _insert(points, point)
    _insert(points, _xy())
    _insert(points, _xy(Rational(1)))
    return collect_list[ExactValue](map(points^, _external))


def _splitmix(mut state: UInt64) -> UInt64:
    state += 0x9E3779B97F4A7C15
    var z = state
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
    z = (z ^ (z >> 27)) * 0x94D049BB133111EB
    return z ^ (z >> 31)
