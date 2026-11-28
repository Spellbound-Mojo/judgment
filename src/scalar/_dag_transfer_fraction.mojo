"""Finite fractions with certificates x*denominator=numerator, over a proof-DAG session.

The nonzero motive is closed, so its binder is a bound variable.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _INV, _FINITE
from ._dag_literal_facts import _not_by_conversion
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import (
    _Equation, _congr, _distribution, _equation, _nonzero_product, _refl, _subst, _sym, _trans,
)
from ._dag_transfer_poly import _Monomial, _Polynomial, _normal, _poly_add, _poly_mul, _sum


@fieldwise_init
struct _Fraction(Copyable):
    var term: DagExpr
    var finite: DagStep
    var numerator: _Polynomial
    var denominator: _Polynomial
    var denominator_nonzero: DagStep
    var equation: _Equation


def _nz_motive(d: _DagSession, mut p: _DagProofs) raises LibError -> DagExpr:
    var s = p.s.copy()
    var x = p.fresh(d, "denominator", s.scalar)
    return dag_lambda(x, s.not_(s.eq(x, s.op(_ZERO, []))))


def _leaf(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr, fx: DagStep, literal: Bool,
          mut budget: Budget) raises LibError -> _Fraction:
    var s = p.s.copy()
    var one = s.op(_ONE, [])
    var fo = p.g2(d, c, 1, [], [])
    var row = _Monomial(x if literal else one, one if literal else x, fx if literal else fo, fo if literal else fx)
    var numerator = _normal(d, p, c, [row], budget)
    var denominator = _sum(d, p, c, [_Monomial(one, one, fo, fo)], budget)
    var nonzero = _not_by_conversion(d, p, c, s.eq(one, s.op(_ZERO, [])))
    return _Fraction(x, fx, numerator[0].copy(), denominator^, nonzero, numerator[1])


def _fraction_binary(d: _DagSession, mut p: _DagProofs, c: DagFrame, a: _Fraction, b: _Fraction, multiply: Bool,
                     mut budget: Budget) raises LibError -> _Fraction:
    var s = p.s.copy()
    var op = _TIMES if multiply else _PLUS
    var term = s.op(op, [a.term, b.term])
    var finite = p.g2(d, c, 4 if multiply else 3, [a.term, b.term], [a.finite, b.finite])
    var denominator = _poly_mul(d, p, c, a.denominator, b.denominator, budget)
    var nz = _nonzero_product(d, p, c, a.denominator.term, b.denominator.term, a.denominator.finite,
                              a.denominator_nonzero, b.denominator.finite, b.denominator_nonzero, budget)
    nz = _subst(d, _nz_motive(d, p), denominator[1], nz)
    var numerator: _Polynomial
    var equation: _Equation
    if multiply:
        var product = _poly_mul(d, p, c, a.numerator, b.numerator, budget)
        equation = _trans(d, _congr(d, s, c, _TIMES, [a.equation, b.equation]), product[1])
        numerator = product[0].copy()
    else:
        var left = _poly_mul(d, p, c, a.numerator, b.denominator, budget)
        var right = _poly_mul(d, p, c, b.numerator, a.denominator, budget)
        var sum_ = _poly_add(d, p, c, left[0], right[0], budget)
        var den = s.op(_TIMES, [a.denominator.term, b.denominator.term])
        var fd = p.g2(d, c, 4, [a.denominator.term, b.denominator.term], [a.denominator.finite, b.denominator.finite])
        equation = _distribution(d, p, c, den, a.term, b.term, fd, a.finite, b.finite, budget)
        var le = _trans(d, _congr(d, s, c, _TIMES, [a.equation, _refl(d, c, b.denominator.term)]), left[1])
        var re = _trans(d, _congr(d, s, c, _TIMES, [b.equation, _refl(d, c, a.denominator.term)]), right[1])
        equation = _trans(d, _trans(d, equation, _congr(d, s, c, _PLUS, [le, re])), sum_[1])
        numerator = sum_[0].copy()
    equation = _trans(d, _congr(d, s, c, _TIMES, [_refl(d, c, term), _sym(d, denominator[1])]), equation)
    return _Fraction(term, finite, numerator^, denominator[0].copy(), nz, equation)


def _fraction_inverse(d: _DagSession, mut p: _DagProofs, c: DagFrame, a: _Fraction, nonzero: DagStep,
                      mut budget: Budget) raises LibError -> _Fraction:
    var s = p.s.copy()
    var term = s.op(_INV, [a.term])
    var inverse = p.g2(d, c, 14, [a.term], [a.finite, nonzero])
    var nz = _nonzero_product(d, p, c, a.term, a.denominator.term, a.finite, nonzero, a.denominator.finite,
                              a.denominator_nonzero, budget)
    nz = _subst(d, _nz_motive(d, p), a.equation, nz)
    var expand = _congr(d, s, c, _TIMES, [_refl(d, c, term), a.equation])
    var unit = _equation(d, s.op(_TIMES, [a.term, term]), s.op(_ONE, []), d.and_right(inverse))
    var cancel = _congr(d, s, c, _TIMES, [unit, _refl(d, c, a.denominator.term)])
    return _Fraction(term, d.and_left(inverse), a.denominator.copy(), a.numerator.copy(), nz,
                     _trans(d, _sym(d, expand), cancel))


def _fraction_rewrite(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, equation: _Equation,
                      a: _Fraction) raises LibError -> _Fraction:
    # equation: x = a.term.
    var s = p.s.copy()
    var finite = _subst(d, s.op(_FINITE, []), _sym(d, equation), a.finite)
    var proof = _trans(d, _congr(d, s, c, _TIMES, [equation, _refl(d, c, a.denominator.term)]), a.equation)
    return _Fraction(x, finite, a.numerator.copy(), a.denominator.copy(), a.denominator_nonzero, proof)


def _fraction_compare(d: _DagSession, p: _DagProofs, c: DagFrame, a: _Fraction, b: _Fraction,
                      mut budget: Budget) raises LibError -> Optional[DagStep]:
    var s = p.s.copy()
    var left = _poly_mul(d, p, c, a.numerator, b.denominator, budget)
    var right = _poly_mul(d, p, c, b.numerator, a.denominator, budget)
    if left[0].term.node() != right[0].term.node():
        return None
    var le = _trans(d, _congr(d, s, c, _TIMES, [a.equation, _refl(d, c, b.denominator.term)]), left[1])
    var re = _trans(d, _congr(d, s, c, _TIMES, [b.equation, _refl(d, c, a.denominator.term)]), right[1])
    var cross = _trans(d, le, _sym(d, re))
    var den = s.op(_TIMES, [a.denominator.term, b.denominator.term])
    var fd = p.g2(d, c, 4, [a.denominator.term, b.denominator.term], [a.denominator.finite, b.denominator.finite])
    var nd = _nonzero_product(d, p, c, a.denominator.term, b.denominator.term, a.denominator.finite,
                              a.denominator_nonzero, b.denominator.finite, b.denominator_nonzero, budget)
    var unit = d.and_right(p.g2(d, c, 14, [den], [fd, nd]))
    var inverse = _equation(d, s.op(_TIMES, [den, s.op(_INV, [den])]), s.op(_ONE, []), unit)
    var expanded = _congr(d, s, c, _TIMES, [cross, _refl(d, c, s.op(_INV, [den]))])
    var lc = _congr(d, s, c, _TIMES, [_refl(d, c, a.term), inverse])
    var rc = _congr(d, s, c, _TIMES, [_refl(d, c, b.term), inverse])
    return _trans(d, _trans(d, _sym(d, lc), expanded), rc).proof
