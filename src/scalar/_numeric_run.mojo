"""Execute flat numeric programs without term-depth recursion."""
from apn_mojo import Integer, Rational
from apn_mojo.rational import root_exact
from apn_mojo.ball import Ball, BallContext, rootn
from apn_mojo.complex_ball import ComplexBall, abs as magnitude
from ._numeric_exact import _q, _cz, _rational, _cs, _ca, _cm
from ._numeric_types import ExactValue
from ._numeric_values import _Number, _class, _unknown, _finite, _with_exact, _integer, _exact, _zero, _sign, _neg, _plus, _times, _inv, _direction
from ._numeric_functions import _pi, _exp, _log, _sqrt, _elementary, _power
from ._numeric_predicates import _not, _and, _or, _equal, _real, _integral, _coordinate, _ordered, _compare, _offcut
from ._numeric_program import _Program
from ._op_codes import _OpCode


def _surd(x: _Number, n: _Number, bits: Int) raises -> _Number:
    var real = _real(x)
    var integral = _integral(n)
    if real == 0 or integral == 0:
        return _class(3)
    if real < 0 or integral < 0:
        return _unknown()
    var q = _rational(n.re)
    if not q:
        return _unknown()
    if q.value().sign() <= 0:
        return _class(3)
    var sign = _sign(x)
    if sign == 2:
        return _unknown()
    var degree = q.value().numerator()
    if sign < 0 and not degree % Integer(2):
        return _class(3)
    var exact = _rational(x.re)
    if exact:
        var r = root_exact(exact.value(), degree)
        if r:
            return _exact(ExactValue(r.value()), bits)
    if degree > Integer(Int.MAX):
        return _unknown("root degree exceeds the ball API capacity")
    var result = rootn(-x.ball.value().real() if sign < 0 else x.ball.value().real(), Int(degree), context=BallContext(bits))
    return _finite(ComplexBall(-result if sign < 0 else result, Ball(0, precision=bits)), None, _q())


@no_inline
def _run(program: _Program, assigned: List[ExactValue], bits: Int) raises -> Tuple[List[_Number], List[Int]]:
    var values = List[_Number]()
    var truths = List[Int]()
    for op in program.ops:
        var result = _unknown("unknown constant, local, or function")
        var truth = -1
        var code = op.code
        var x = values[op.args[0]] if len(op.args) else _unknown()
        var y = values[op.args[1]] if len(op.args) > 1 else _unknown()
        if op.assignment >= 0:
            result = _exact(assigned[op.assignment], bits)
        elif code.value >= _OpCode.OFFCUT.value:
            truth = _offcut(code.cut_function(), x, bits)
        elif code.value >= _OpCode.ELEMENTARY.value:
            result = _elementary(code.value - _OpCode.ELEMENTARY.value, x, bits)
        else:
            match code:
                case _OpCode.LITERAL:
                    result = _exact(ExactValue(op.literal.value()), bits)
                case _OpCode.ZERO | _OpCode.ONE | _OpCode.IMAG:
                    result = _integer(0 if code == _OpCode.ZERO else 1, bits, code == _OpCode.IMAG)
                case _OpCode.PI:
                    result = _pi(bits)
                case _OpCode.E:
                    result = _exp(_integer(1, bits), bits)
                case _OpCode.INDET | _OpCode.CINF:
                    result = _class(3 if code == _OpCode.INDET else 2)
                case _OpCode.PLUS | _OpCode.TIMES:
                    result = _integer(0 if code == _OpCode.PLUS else 1, bits)
                    for child in op.args:
                        result = _plus(result, values[child], bits) if code == _OpCode.PLUS else _times(result, values[child], bits)
                case _OpCode.NEG:
                    result = _neg(x, bits)
                case _OpCode.INV:
                    result = _inv(x, bits)
                case _OpCode.DINF:
                    result = _direction(x)
                case _OpCode.POW:
                    result = _power(x, y, bits)
                case _OpCode.EXP:
                    result = _exp(x, bits)
                case _OpCode.LOG:
                    result = _log(x, bits)
                case _OpCode.SQRT:
                    result = _sqrt(x, bits)
                case _OpCode.SURD:
                    result = _surd(x, y, bits)
                case _OpCode.RE | _OpCode.IM:
                    result = _coordinate(x, code == _OpCode.IM, bits)
                case _OpCode.CONJ:
                    if x.kind == 0:
                        result = _with_exact(ComplexBall(x.ball.value().real(), -x.ball.value().imag()), x.re, _cs(x.im, Rational(-1)), bits)
                    else:
                        result = _class(3) if x.kind != 4 else x
                case _OpCode.ABS2 | _OpCode.ABS:
                    if x.kind == 0:
                        var re = _coordinate(x, False, bits)
                        var im = _coordinate(x, True, bits)
                        result = _plus(_times(re, re, bits), _times(im, im, bits), bits)
                        if code == _OpCode.ABS:
                            result = _sqrt(result, bits)
                    else:
                        result = _class(3) if x.kind != 4 else x
                case _OpCode.TRUE | _OpCode.FALSE:
                    truth = 1 if code == _OpCode.TRUE else 0
                case _OpCode.NOT:
                    truth = _not(truths[op.args[0]])
                case _OpCode.AND | _OpCode.OR | _OpCode.IMP:
                    var a = truths[op.args[0]]
                    var b = truths[op.args[1]]
                    truth = _and(a, b) if code == _OpCode.AND else _or(a, b) if code == _OpCode.OR else _or(_not(a), b)
                case _OpCode.EQ:
                    truth = 1 if op.args[0] == op.args[1] else _equal(x, y, bits)
                case _OpCode.ITE:
                    var condition = truths[op.args[0]]
                    if condition >= 0:
                        result = values[op.args[1] if condition == 1 else op.args[2]]
                        truth = truths[op.args[1] if condition == 1 else op.args[2]]
                case _OpCode.FINITE:
                    truth = -1 if x.kind == 4 else 1 if x.kind == 0 else 0
                case _OpCode.REAL:
                    truth = _real(x)
                case _OpCode.INTEGER | _OpCode.NAT0 | _OpCode.NATURAL:
                    truth = _integral(x)
                    if code != _OpCode.INTEGER:
                        truth = _and(truth, _compare(_integer(0, bits), x, True, bits))
                case _OpCode.RATIONAL:
                    truth = _real(x)
                    if truth == 1:
                        truth = 1 if _rational(x.re) else 0 if x.re else -1
                case _OpCode.LT | _OpCode.LE:
                    truth = _compare(x, y, code == _OpCode.LE, bits)
                case _OpCode.EXT:
                    var order = _ordered(x)
                    truth = -1 if order == 4 else 0 if order == 3 else 1
                case _OpCode.POSITIVE | _OpCode.NONNEGATIVE | _OpCode.NEGATIVE | _OpCode.NONPOSITIVE:
                    var zero = _integer(0, bits)
                    var positive = code == _OpCode.POSITIVE or code == _OpCode.NONNEGATIVE
                    truth = _compare(zero, x, code == _OpCode.NONNEGATIVE, bits) if positive else _compare(x, zero, code == _OpCode.NONPOSITIVE, bits)
                case _:
                    pass
        values.append(result)
        truths.append(truth)
    return (values^, truths^)
