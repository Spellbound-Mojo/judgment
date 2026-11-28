"""Primitive case definitions over native complex and real operations in the conservative HOL model.

Each of the seventeen scalar primitives is a transparent definition `scalar.<name>` over the carrier, recorded in the
model's profile under its role, as `_prelude_into` records the profile's own; the carrier's role is
`scalar.model.Scalar`.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession, lambda_ as dag_lambda
from ._dag_classical import _DagProfile, _Fresh
from ._dag_model_terms import _DagModelTerms
from ._handles import _primitive_names


def _model_power(d: _DagSession, s: _DagModelTerms, x: DagExpr, y: DagExpr) raises LibError -> DagExpr:
    """W-1 and W-1a, including the integer values of X-4."""
    var z = s.value(d, x)
    var w = s.value(d, y)
    var zero = s.zero(d, s.complex)
    var one = s.one(d, s.complex)
    var rzero = s.zero(d, s.real)
    var fzero = s.finite(zero)
    var positive = s.lt(d, rzero, s.re(d, w))
    var negative = s.lt(d, s.re(d, w), rzero)
    var zero_base = s.choose(positive, fzero, s.choose(negative, s.cinf, s.indet))
    var powr = s.native(d, "Transcendental.powr", [s.complex], [z, w])
    var finite_base = s.choose(z == zero, zero_base, s.finite(powr))
    var directed_positive = s.choose(s.im(d, w) == rzero, s.directed(powr), s.cinf)
    var infinite_positive = s.choose(s.class_(d, x, 1), directed_positive, s.cinf)
    var infinite_base = s.choose(negative, fzero, s.choose(positive, infinite_positive, s.indet))
    var finite_exponent = s.choose(s.class_(d, x, 0), finite_base, infinite_base)
    var logarithm = s.native(d, "Transcendental.ln_class.ln", [s.complex], [z])
    var growth = s.growth(d, s.native(d, "Groups.times_class.times", [s.complex], [w, logarithm]))
    finite_base = s.choose(z == zero, zero_base, s.choose(z == one, s.indet, growth))
    var fixed_ray = s.class_(d, x, 1) & ((z == one) & (w == one))
    infinite_positive = s.choose(fixed_ray, s.directed(one), s.cinf)
    infinite_base = s.choose(negative, fzero, s.choose(positive, infinite_positive, s.indet))
    var directed_exponent = s.choose(s.class_(d, x, 0), finite_base, infinite_base)
    var result = s.choose(s.class_(d, y, 0), finite_exponent,
                          s.choose(s.class_(d, y, 1), directed_exponent, s.indet))
    return s.choose(s.class_(d, x, 3), s.indet, result)


def _model_binary(d: _DagSession, s: _DagModelTerms, kind: Int, x: DagExpr, y: DagExpr) raises LibError -> DagExpr:
    var z = s.value(d, x)
    var w = s.value(d, y)
    var fx = s.class_(d, x, 0)
    var fy = s.class_(d, y, 0)
    var dx = s.class_(d, x, 1)
    var dy = s.class_(d, y, 1)
    var indeterminate = s.class_(d, x, 3) | s.class_(d, y, 3)
    if kind == 3:
        var finite_sum = s.finite(s.native(d, "Groups.plus_class.plus", [s.complex], [z, w]))
        var finite_row = s.choose(fy, finite_sum, y)
        var equal_directions = (dx & dy) & (z == w)
        var infinite_row = s.choose(fy, x, s.choose(equal_directions, x, s.indet))
        return s.choose(indeterminate, s.indet, s.choose(fx, finite_row, infinite_row))
    if kind == 4:
        var product = s.native(d, "Groups.times_class.times", [s.complex], [z, w])
        var finite_product = s.finite(product)
        var zero = s.zero(d, s.complex)
        var left_zero = fx & (z == zero)
        var right_zero = fy & (w == zero)
        var left_direction = s.choose_complex(fx, s.phase(d, z), z)
        var right_direction = s.choose_complex(fy, s.phase(d, w), w)
        var direction = s.native(d, "Groups.times_class.times", [s.complex], [left_direction, right_direction])
        var has_cinf = s.class_(d, x, 2) | s.class_(d, y, 2)
        var infinite_product = s.choose(has_cinf, s.cinf, s.directed(direction))
        infinite_product = s.choose(left_zero | right_zero, s.indet, infinite_product)
        return s.choose(indeterminate, s.indet, s.choose(fx & fy, finite_product, infinite_product))
    return _model_power(d, s, x, y)


def _model_real(d: _DagSession, s: _DagModelTerms, x: DagExpr) raises LibError -> DagExpr:
    return s.class_(d, x, 0) & (s.im(d, s.value(d, x)) == s.zero(d, s.real))


def _model_order(d: _DagSession, s: _DagModelTerms, x: DagExpr, y: DagExpr, weak: Bool) raises LibError -> DagExpr:
    var rx = _model_real(d, s, x)
    var ry = _model_real(d, s, y)
    var one = s.one(d, s.complex)
    var xp = s.class_(d, x, 1) & (s.value(d, x) == one)
    var xn = s.class_(d, x, 1) & (s.value(d, x) == s.neg(d, one))
    var yp = s.class_(d, y, 1) & (s.value(d, y) == one)
    var finite_order = (rx & ry) & s.lt(d, s.re(d, s.value(d, x)), s.re(d, s.value(d, y)))
    var below = xn & (ry | yp)
    var above = rx & yp
    var result = finite_order | (below | above)
    if weak:
        var extended_real = rx | (xp | xn)
        result = result | (extended_real & (x == y))
    return result


def _model_unary(d: _DagSession, s: _DagModelTerms, kind: Int, x: DagExpr) raises LibError -> DagExpr:
    var z = s.value(d, x)
    var finite = s.class_(d, x, 0)
    var directed = s.class_(d, x, 1)
    var zero = s.zero(d, s.complex)
    var one = s.one(d, s.complex)
    if kind == 5:
        var negative = s.neg(d, z)
        return s.choose(finite, s.finite(negative), s.choose(directed, s.directed(negative), x))
    if kind == 6:
        var inverse = s.native(d, "Fields.inverse_class.inverse", [s.complex], [z])
        var finite_inverse = s.choose(z == zero, s.cinf, s.finite(inverse))
        var infinite_inverse = s.choose(s.class_(d, x, 3), s.indet, s.finite(zero))
        return s.choose(finite, finite_inverse, infinite_inverse)
    if kind == 8:
        return finite
    if kind == 9:
        return _model_real(d, s, x)
    if kind == 14:
        var valid = finite & ~(z == zero)
        return s.choose(valid, s.directed(s.phase(d, z)), s.indet)
    if kind == 16:
        var value = s.finite(s.native(d, "Transcendental.exp", [s.complex], [z]))
        return s.choose(finite, value, s.choose(directed, s.growth(d, z), s.indet))
    var logarithm = s.finite(s.native(d, "Transcendental.ln_class.ln", [s.complex], [z]))
    var finite_log = s.choose(z == zero, s.directed(s.neg(d, one)), logarithm)
    var infinite_log = s.choose(s.class_(d, x, 3), s.indet, s.directed(one))
    return s.choose(finite, finite_log, infinite_log)


def _model_primitives_into(d: _DagSession, s: _DagModelTerms, mut profile: _DagProfile,
                           mut v: _Fresh) raises LibError:
    """Define the seventeen scalar primitives conservatively in declaration order, recording each role."""
    profile.record("carrier", "scalar.model.Scalar", s.scalar)
    var names = _primitive_names()
    for kind in range(1, 18):
        var body: DagExpr
        if kind == 1 or kind == 2:
            body = s.finite(s.zero(d, s.complex) if kind == 1 else s.one(d, s.complex))
        elif kind == 12 or kind == 13:
            body = s.indet if kind == 12 else s.cinf
        elif kind == 15:
            body = s.finite(s.native(d, "Complex.imaginary_unit"))
        else:
            var x = v(d, "x", s.scalar)
            if kind == 3 or kind == 4 or kind == 7 or kind == 10 or kind == 11:
                var y = v(d, "y", s.scalar)
                body = _model_order(d, s, x, y, kind == 11) if kind >= 10 else _model_binary(d, s, kind, x, y)
                body = dag_lambda(y, body)
            else:
                body = _model_unary(d, s, kind, x)
            body = dag_lambda(x, body)
        var name = String("scalar.", names[kind - 1])
        profile.record(names[kind - 1], name, d.define(name, body).symbol())
