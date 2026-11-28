"""Algebraic inverse-function endpoints from G6 and the generated infinity rows, over a proof-DAG session.

The endpoints are ground, so the definitions' nonfinite branches and the G1 scale witness bind their variables.
Literals go through `_rational_literal`.
"""
from apn_mojo import Rational
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Step as DagStep, Session as _DagSession
from judgment_shell import (
    conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, exists_intro as _exists_intro, iff_right as _iff_right, not_intro as _not_intro,
)
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _INV, _FINITE, _LOG, _IMAG, _DINF, _REAL, _LT
from ._dag_carrier import _dag_table
from ._dag_elementary import _elementary_formula, _elementary_nonfinite, _elementary_value, _ite, _named
from ._dag_elementary_axes import _imag_nonzero
from ._dag_field import _neg_neg
from ._dag_literal_facts import _literal_facts, _not_by_conversion
from ._dag_order import _g3
from ._dag_power_algebra import _g7
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _congr, _equation, _nonzero_product, _refl, _sym, _trans
from ._dag_x4_recipes import _conditional, _dag_x4_proof
from ._elementary_tables import _elementary_rows
from ._handles import _elementary_names


def _zero_endpoint(d: _DagSession, mut p: _DagProofs, kind: Int, mut budget: Budget) raises LibError -> DagStep:
    var functions: List[Int] = [16, 17, 22, 23]
    var targets: List[Int] = [13, 12, 19, 18]
    var function = functions[kind]
    var target = targets[kind]
    var s = p.s.copy()
    var profile = p.profile.copy()
    var c = d.base()
    var zero = s.op(_ZERO, [])
    var finite = p.g2(d, c, 0, [], [])
    var formula = _elementary_formula(d, profile, s, function, zero)
    var nonfinite = _elementary_nonfinite(d, p, profile, zero, _elementary_rows()[function])
    var branch = _conditional(d, p, c, _ite(d, profile, s, s.op(_FINITE, [zero]), formula, nonfinite), True, finite,
                              budget)
    var names = _elementary_names()
    var inverse = _dag_table(d, p, c, "inv_zero", [])
    var rewrite = d.congruence(d.eq_refl(c, _named(d, profile, names[target], [])), [inverse])
    var infinity = _dag_x4_proof(d, p, 48 + target, budget)
    var evaluated = d.eq_trans(rewrite, infinity)
    var result = d.eq_trans(branch.proof, evaluated)
    var value = _elementary_value(d, profile, s, _elementary_rows()[target][8])
    var goal = s.eq(_named(d, profile, names[function], [zero]), value)
    return d.convert(result, goal, [d.import_symbol(profile.name(names[function]))])


def _log_pole(d: _DagSession, mut p: _DagProofs, circular: Bool, negative: Bool,
              mut budget: Budget) raises LibError -> DagStep:
    var s = p.s.copy()
    var profile = p.profile.copy()
    var c = d.base()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var minus = s.op(_NEG, [one])
    var two = s.op(_PLUS, [one, one])
    var half = s.op(_INV, [two])
    var imag = s.op(_IMAG, [])
    var fone = p.g2(d, c, 1, [], [])
    var fminus = p.g2(d, c, 5, [one], [fone])
    var ntwo = _not_by_conversion(d, p, c, s.eq(two, zero))
    var none = _not_by_conversion(d, p, c, s.eq(one, zero))
    var nminus = _not_by_conversion(d, p, c, s.eq(minus, zero))
    var ftwo = _literal_facts(d, p, Rational(2), budget)[1]
    var half_value: Rational
    try:
        half_value = Rational(1, 2)
    except error:
        raise LibError(LibErrorKind.FORMAT, String(error))
    var fh = _literal_facts(d, p, half_value, budget)
    var nh = _not_by_conversion(d, p, c, s.eq(half, zero))
    var fi = _g3(d, p, c, 7, [], [])
    var ni = _imag_nonzero(d, p, c)
    var x = imag if circular else one
    var fx = fi if circular else fone
    if negative:
        fx = p.g2(d, c, 5, [x], [fx])
        x = s.op(_NEG, [x])
    var function = 14 if circular else 20
    var u = _refl(d, c, x)
    if circular:
        u = _equation(d, s.op(_TIMES, [imag, imag]), minus, _g3(d, p, c, 9, [], []))
        if negative:
            var neg_i = _equation(d, x, s.op(_TIMES, [minus, imag]), _dag_table(d, p, c, "neg", [imag]))
            var rewrite = _congr(d, s, c, _TIMES, [_refl(d, c, imag), neg_i])
            u = _trans(d, rewrite, _congr(d, s, c, _TIMES, [_refl(d, c, minus), u]))
    var plus = _congr(d, s, c, _PLUS, [_refl(d, c, one), u])
    var minus_arg = _congr(d, s, c, _PLUS, [_refl(d, c, one), _congr(d, s, c, _NEG, [u])])
    var log_zero = p.clause(d, c, "G7", 10, 11, [])
    var logtwo = s.op(_LOG, [two])
    var fl = d.and_left(_g7(d, p, c, 3, [two], [ftwo, ntwo]))
    var negative_infinity = s.op(_DINF, [minus])
    var lp = _congr(d, s, c, _LOG, [plus])
    var lm = _congr(d, s, c, _LOG, [minus_arg])
    if plus.right.node() == zero.node():
        lp = _trans(d, lp, _equation(d, lp.right, negative_infinity, log_zero))
    else:
        lm = _trans(d, lm, _equation(d, lm.right, negative_infinity, log_zero))
    var first = lm if circular else lp
    var second = lp if circular else lm
    var numerator = _congr(d, s, c, _PLUS, [first, _congr(d, s, c, _NEG, [second])])
    var finite_term = logtwo
    var finite_proof = fl
    var axis = minus if negative else one
    var faxis = fminus if negative else fone
    var naxis = nminus if negative else none
    if not negative:
        var neg_inf = _equation(d, s.op(_NEG, [negative_infinity]), s.op(_TIMES, [minus, negative_infinity]),
                                _dag_table(d, p, c, "neg", [negative_infinity]))
        var opposite = d.imp_elim(_dag_table(d, p, c, "times_nonzero_directed", [minus, minus]),
                                  _conjunction(d, c, [fminus, nminus, fminus, nminus]))
        neg_inf = _trans(d, neg_inf, _equation(d, neg_inf.right, s.op(_DINF, [one]), opposite))
        numerator = _trans(d, numerator, _congr(d, s, c, _PLUS, [_refl(d, c, logtwo), neg_inf]))
    else:
        finite_term = s.op(_NEG, [logtwo])
        finite_proof = p.g2(d, c, 5, [logtwo], [fl])
    var infinity = s.op(_DINF, [axis])
    var sum_ = d.imp_elim(_dag_table(d, p, c, "plus_finite_directed", [finite_term, axis]),
                          _conjunction(d, c, [finite_proof, faxis, naxis]))
    numerator = _trans(d, numerator, _equation(d, numerator.right, infinity, sum_))
    var coefficient = s.op(_TIMES, [imag, half]) if circular else half
    var fcoefficient = p.g2(d, c, 4, [imag, half], [fi, fh[1]]) if circular else fh[1]
    var ncoefficient = _nonzero_product(d, p, c, imag, half, fi, ni, fh[1], nh, budget) if circular else nh
    var result = _congr(d, s, c, _TIMES, [_refl(d, c, coefficient), numerator])
    var product = d.imp_elim(_dag_table(d, p, c, "times_nonzero_directed", [coefficient, axis]),
                             _conjunction(d, c, [fcoefficient, ncoefficient, faxis, naxis]))
    var direction = s.op(_TIMES, [coefficient, axis])
    result = _trans(d, result, _equation(d, result.right, s.op(_DINF, [direction]), product))
    var target_axis = x
    var target_nonzero = ni if circular else naxis
    if circular and negative:
        var h = p.assume(d, c, s.eq(x, zero))
        var negated = _congr(d, s, h, _NEG, [_equation(d, x, zero, d.hypothesis(h))])
        var restored = _equation(d, s.op(_NEG, [x]), imag, _neg_neg(d, p, h, imag, fi))
        var i0 = _trans(d, _sym(d, restored), negated)
        target_nonzero = _not_intro(d, h, _contradiction_convertible(d, ni, i0.proof))
    var scaled = s.op(_TIMES, [half, target_axis])
    var direction_eq = _refl(d, c, direction)
    if circular and negative:
        var negation = _equation(d, x, s.op(_TIMES, [minus, imag]), _dag_table(d, p, c, "neg", [imag]))
        direction_eq = _sym(d, _congr(d, s, c, _TIMES, [_refl(d, c, half), negation]))
    result = _trans(d, result, _congr(d, s, c, _DINF, [direction_eq]))
    var fscaled = p.g2(d, c, 4, [half, target_axis], [fh[1], fx])
    var nscaled = _nonzero_product(d, p, c, half, target_axis, fh[1], nh, fx, target_nonzero, budget)
    var equivalent = d.imp_elim(p.clause(d, c, "G1", 3, 5, [scaled, target_axis]),
                                _conjunction(d, c, [fscaled, nscaled, fx, target_nonzero]))
    var st = p.fresh(d, "scale", s.scalar)
    var body = s.conj([s.op(_REAL, [st]), s.op(_LT, [zero, st]), s.eq(scaled, s.op(_TIMES, [st, target_axis]))])
    var positive_half = d.convert(d.truth(c), s.op(_LT, [zero, half]))
    var evidence = _conjunction(d, c, [fh[0], positive_half, d.eq_refl(c, scaled)])
    var witness = _exists_intro(d, c, st, body, half, evidence)
    var same = d.imp_elim(_iff_right(d, equivalent), witness)
    result = _trans(d, result, _equation(d, result.right, s.op(_DINF, [target_axis]), same))
    var formula = _elementary_formula(d, profile, s, function, x)
    var nonfinite = _elementary_nonfinite(d, p, profile, x, _elementary_rows()[function])
    var branch = _conditional(d, p, c, _ite(d, profile, s, s.op(_FINITE, [x]), formula, nonfinite), True, fx, budget)
    result = _trans(d, branch, result)
    var name = _elementary_names()[function]
    var goal = s.eq(_named(d, profile, name, [x]), result.right)
    return d.convert(result.proof, goal, [d.import_symbol(profile.name(name))])


def _endpoint_names() -> List[String]:
    return ["arcsec_at_zero", "arccsc_at_zero", "arcsech_at_zero", "arccsch_at_zero", "arctanh_at_one",
            "arctanh_at_negative_one", "arctan_at_imaginary_unit", "arctan_at_negative_imaginary_unit"]
