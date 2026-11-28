"""Finite elementary identities certified by the rational proof machinery, over a proof-DAG session.

Literals go through `_rational_literal`. The exp-negation law is proved at its instance under the proof's frame, not
closed over a variable fixed at the base frame and eliminated there: that variable's chain is not the proof's `x`'s,
and the ∀-elimination would join locals of two chains. The definitions' nonfinite branches are rebuilt over the
proof's fixed `x`, so their direction variable is fixed under its frame.
"""
from apn_mojo import Rational
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import contradiction_convertible as _contradiction_convertible, move_to as _move_to, not_intro as _not_intro
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _FINITE, _REAL, _IMAG, _EXP
from ._dag_carrier import _dag_table
from ._dag_elementary import _elementary_formula, _elementary_nonfinite, _named
from ._dag_imaginary_reduction import _imag_fraction
from ._dag_literal_facts import _literal_facts, _not_by_conversion
from ._dag_literal_terms import _rational_literal
from ._dag_power_algebra import _exp_neg, _g7
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _equation, _nonzero_product
from ._dag_transfer_fraction import (
    _Fraction, _fraction_binary, _fraction_compare, _fraction_inverse, _fraction_rewrite, _leaf,
)
from ._dag_transfer_power import _positive_power
from ._elementary_tables import _elementary_rows
from ._handles import _elementary_names


def _negative(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: _Fraction,
              mut budget: Budget) raises LibError -> _Fraction:
    var s = p.s.copy()
    var one = s.op(_ONE, [])
    var minus = s.op(_NEG, [one])
    var fo = p.g2(d, c, 1, [], [])
    var fm = p.g2(d, c, 5, [one], [fo])
    var coefficient = _leaf(d, p, c, minus, fm, True, budget)
    var product = _fraction_binary(d, p, c, coefficient, x, True, budget)
    var term = s.op(_NEG, [x.term])
    var equation = _equation(d, term, product.term, _dag_table(d, p, c, "neg", [x.term]))
    return _fraction_rewrite(d, p, c, term, equation, product)


def _hyperbolic_identity(d: _DagSession, mut p: _DagProofs, mut budget: Budget,
                         trigonometric: Bool = False) raises LibError -> DagStep:
    """`∀x. finite x → cosh x ^ 2 − sinh x ^ 2 = 1` (or `sin x ^ 2 + cos x ^ 2 = 1`), closed at the base frame."""
    var s = p.s.copy()
    var profile = p.profile.copy()
    var root = d.base()
    var x = p.fix(d, root, s.scalar, "x")
    var xt = x[1]
    var c = p.assume(d, x[0], s.op(_FINITE, [xt]))
    var fx = d.hypothesis(c)
    var imag = s.op(_IMAG, [])
    var fi = p.clause(d, c, "G3", 7, 11, [])
    var u = s.op(_TIMES, [imag, xt]) if trigonometric else xt
    var fu = p.g2(d, c, 4, [imag, xt], [fi, fx]) if trigonometric else fx
    var expx = s.op(_EXP, [u])
    var range_ = _g7(d, p, c, 1, [u], [fu])
    var a = _leaf(d, p, c, expx, d.and_left(range_), False, budget)
    var inverse = _fraction_inverse(d, p, c, a, d.and_right(range_), budget)
    var exp_neg = s.op(_EXP, [s.op(_NEG, [u])])
    var negative_law = _exp_neg(d, p, c, u, fu)
    var b = _fraction_rewrite(d, p, c, exp_neg, _equation(d, exp_neg, inverse.term, negative_law), inverse)
    var half_value: Rational
    try:
        half_value = Rational(1, 2)
    except error:
        raise LibError(LibErrorKind.FORMAT, String(error))
    var half = _rational_literal(d, p, half_value)
    var facts = _literal_facts(d, p, half_value, budget)
    var half_fraction = _leaf(d, p, c, half, facts[1], True, budget)
    var sine_denominator = half_fraction.copy()
    if trigonometric:
        var zero = s.op(_ZERO, [])
        var hi = p.assume(d, c, s.eq(imag, zero))
        var real_zero = p.clause(d, hi, "G3", 1, 11, [])
        var real_i = d.eq_subst(s.op(_REAL, []), d.eq_sym(d.hypothesis(hi)), real_zero)
        var falsehood = _contradiction_convertible(d, p.clause(d, hi, "G3", 8, 11, []), real_i)
        var ni = _not_intro(d, hi, falsehood)
        var imaginary = _leaf(d, p, c, imag, fi, False, budget)
        var two = s.op(_PLUS, [s.op(_ONE, []), s.op(_ONE, [])])
        var ft = _literal_facts(d, p, Rational(2), budget)[1]
        var twice = _leaf(d, p, c, two, ft, True, budget)
        var denominator = _fraction_binary(d, p, c, twice, imaginary, True, budget)
        var nt = _not_by_conversion(d, p, c, s.eq(two, zero))
        var nz = _nonzero_product(d, p, c, two, imag, ft, nt, fi, ni, budget)
        sine_denominator = _fraction_inverse(d, p, c, denominator, nz, budget)
    var values = List[_Fraction]()
    for i in range(2):
        var function = i if trigonometric else 2 + i
        var second = _negative(d, p, c, b, budget) if i == 0 else b.copy()
        var numerator = _fraction_binary(d, p, c, a, second, False, budget)
        var value = _fraction_binary(d, p, c, numerator, sine_denominator if i == 0 else half_fraction, True, budget)
        var formula = _elementary_formula(d, profile, s, function, xt)
        var nonfinite = _elementary_nonfinite(d, p, profile, xt, _elementary_rows()[function], c)
        var ite = d.fact(profile.name("ite_true"))
        var proof = d.imp_elim(d.use(c, ite, [s.op(_FINITE, [xt]), formula, nonfinite], [s.scalar]), fx)
        var name = _elementary_names()[function]
        var term = _named(d, profile, name, [xt])
        proof = d.convert(proof, s.eq(term, value.term), [d.import_symbol(profile.name(name))])
        value = _fraction_rewrite(d, p, c, term, _equation(d, term, value.term, proof), value)
        values.append(_positive_power(d, p, c, value, 2, budget))
    var second = values[0].copy() if trigonometric else _negative(d, p, c, values[0], budget)
    var result = _fraction_binary(d, p, c, values[1], second, False, budget)
    if trigonometric:
        var atoms: List[Tuple[DagExpr, DagStep]] = [(expx, d.and_left(range_)), (imag, fi)]
        result = _imag_fraction(d, p, c, result, atoms, budget)
    var one = s.op(_ONE, [])
    var rhs = _leaf(d, p, c, one, p.g2(d, c, 1, [], []), True, budget)
    var compared = _fraction_compare(d, p, c, result, rhs, budget)
    if not compared:
        raise LibError(LibErrorKind.SHAPE, "the identity's fractions do not compare equal")
    return d.discharge(_move_to(d, compared.value(), c), [c, x[0]])
