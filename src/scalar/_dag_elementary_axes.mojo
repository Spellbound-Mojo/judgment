"""Algebraic separation of the four axial infinities and their F-2 values, over a proof-DAG session.

The axial points are ground, so the definitions' nonfinite branches over them bind their direction. The scale in the
G1 equivalence is fixed under the assumption it refutes; `_exists_elim` takes its frames (binders are de Bruijn in the
bank, so the existential's own variable and the fixed one agree). Literals go through `_rational_literal`.
"""
from apn_mojo import Rational
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import (
    conjunct as _conjunct, conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, exists_elim as _exists_elim, iff_left as _iff_left, not_intro as _not_intro,
)
from termbank import Budget
from ._dag_classical import _charge
from ._primitive_tags import _ZERO, _ONE, _NEG, _TIMES, _INV, _FINITE, _REAL, _LT, _DINF, _IMAG
from ._dag_carrier import _dag_opposite_directions, _dag_table
from ._dag_elementary import _elementary_formula, _elementary_nonfinite, _ite, _named
from ._dag_field import _neg_neg
from ._dag_literal_facts import _literal_facts, _not_by_conversion
from ._dag_order import _g3
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _nonzero_product, _trans
from ._dag_x4_recipes import _conditional, _not_symmetric
from ._elementary_tables import _elementary_rows
from ._handles import _elementary_names


def _imag_nonzero(d: _DagSession, p: _DagProofs, c: DagFrame) raises LibError -> DagStep:
    var s = p.s.copy()
    var imag = s.op(_IMAG, [])
    var h = p.assume(d, c, s.eq(imag, s.op(_ZERO, [])))
    var rz = _g3(d, p, h, 1, [], [])
    var ri = d.eq_subst(s.op(_REAL, []), d.eq_sym(d.hypothesis(h)), rz)
    var absurd = _contradiction_convertible(d, _g3(d, p, h, 8, [], []), ri)
    return _not_intro(d, h, absurd)


def _distinct_imaginary_direction(d: _DagSession, mut p: _DagProofs, c: DagFrame, direction: DagExpr, z: DagExpr,
                                  valid: List[DagStep], real_z: DagStep, negative: Bool, other_imaginary: Bool,
                                  mut budget: Budget) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var imag = s.op(_IMAG, [])
    var dd = s.op(_DINF, [direction])
    var dz = s.op(_DINF, [z])
    var h = p.assume(d, c, s.eq(dd, dz))
    var equivalent = d.imp_elim(p.clause(d, h, "G1", 3, 5, [direction, z]), _conjunction(d, h, valid))
    var exists = d.imp_elim(_iff_left(d, equivalent), d.hypothesis(h))
    var scale = p.fix(d, h, s.scalar, "scale")
    var ct = scale[1]
    var body = s.conj([s.op(_REAL, [ct]), s.op(_LT, [zero, ct]), s.eq(direction, s.op(_TIMES, [ct, z]))])
    var branch = p.assume(d, scale[0], body)
    var facts = d.hypothesis(branch)
    var relation = _conjunct(d, facts, 2, 3)
    var absurd: DagStep
    if other_imaginary:
        # Cancel i from (-1)*i = c*i using the finite nonzero inverse law.
        var minus = s.op(_NEG, [s.op(_ONE, [])])
        # The named G6 table clause is selected independently of its position.
        var neg_i = _dag_table(d, p, branch, "neg", [imag])
        var equation = d.eq_trans(d.eq_sym(neg_i), relation)
        var inverse = s.op(_INV, [imag])
        equation = p.congr(d, branch, _TIMES, [equation, d.eq_refl(branch, inverse)])
        var inverse_law = d.and_right(p.g2(d, branch, 14, [imag], [valid[2], valid[3]]))
        var w = p.fix(d, branch, s.scalar, "product")
        var wt = w[1]
        var motive = dag_lambda(wt, s.eq(s.op(_TIMES, [minus, wt]), s.op(_TIMES, [ct, wt])))
        var minus_c = d.eq_subst(motive, inverse_law, equation)
        motive = dag_lambda(wt, s.op(_LT, [zero, wt]))
        var impossible = d.eq_subst(motive, d.eq_sym(minus_c), _conjunct(d, facts, 1, 3))
        absurd = d.convert(impossible, d.false_())
    else:
        var product_real = _g3(d, p, branch, 4, [ct, z], [d.and_left(facts), real_z])
        var ri = d.eq_subst(s.op(_REAL, []), d.eq_sym(relation), product_real)
        if negative:
            ri = _g3(d, p, branch, 5, [direction], [ri])
            var fi = _g3(d, p, branch, 7, [], [])
            ri = d.eq_subst(s.op(_REAL, []), _neg_neg(d, p, branch, imag, fi), ri)
        absurd = _contradiction_convertible(d, _g3(d, p, branch, 8, [], []), ri)
    absurd = _exists_elim(d, exists, scale[0], branch, absurd)
    return _not_intro(d, h, absurd)


def _axis_conditions(d: _DagSession, mut p: _DagProofs, axis: Int,
                     mut budget: Budget) raises LibError -> Tuple[DagExpr, DagStep, List[DagStep]]:
    var s = p.s.copy()
    var c = d.base()
    var one = s.op(_ONE, [])
    var minus = s.op(_NEG, [one])
    var imag = s.op(_IMAG, [])
    var negative_i = s.op(_NEG, [imag])
    var directions: List[DagExpr] = [one, minus, imag, negative_i]
    var unit = _literal_facts(d, p, Rational(1), budget)
    var negative_unit = _literal_facts(d, p, Rational(-1), budget)
    var zero = s.op(_ZERO, [])
    var finite: List[DagStep] = [unit[1], negative_unit[1]]
    var nonzero: List[DagStep] = [_not_by_conversion(d, p, c, s.eq(one, zero)),
                                  _not_by_conversion(d, p, c, s.eq(minus, zero))]
    if axis >= 2:
        var fi = _g3(d, p, c, 7, [], [])
        var ni = _imag_nonzero(d, p, c)
        finite.append(fi)
        nonzero.append(ni)
        if axis == 3:
            finite.append(p.g2(d, c, 5, [imag], [fi]))
            var product_nonzero = _nonzero_product(d, p, c, minus, imag, negative_unit[1], nonzero[1], fi, ni, budget)
            var neg_i = _dag_table(d, p, c, "neg", [imag])
            var a = p.fresh(d, "a", s.scalar)
            var motive = dag_lambda(a, s.not_(s.eq(a, zero)))
            nonzero.append(d.eq_subst(motive, d.eq_sym(neg_i), product_nonzero))
    var direction = directions[axis]
    var classification = d.imp_elim(p.clause(d, c, "G1", 2, 5, [direction]), d.and_intro(finite[axis], nonzero[axis]))
    var inequalities: List[DagStep] = [d.and_left(d.and_right(classification)),
                                       d.and_right(d.and_right(classification))]
    for previous in range(axis):
        _charge(budget)
        if axis == 1:
            inequalities.append(_not_symmetric(d, p, c, s.op(_DINF, [one]), s.op(_DINF, [minus]),
                                               _dag_opposite_directions(d, p, c)))
        else:
            var rz = unit[0] if previous == 0 else negative_unit[0]
            var valid: List[DagStep] = [finite[axis], nonzero[axis], finite[previous], nonzero[previous]]
            inequalities.append(_distinct_imaginary_direction(d, p, c, direction, directions[previous], valid, rz,
                                                              axis == 3, previous == 2, budget))
    return (s.op(_DINF, [direction]), d.and_left(classification), inequalities^)


def _axis_value(d: _DagSession, mut p: _DagProofs, axis: Int, function: Int,
                mut budget: Budget) raises LibError -> DagStep:
    """`<function>(∞·<axis>) = <its F-2 value>`, at the base frame."""
    var s = p.s.copy()
    var profile = p.profile.copy()
    var c = d.base()
    var conditions = _axis_conditions(d, p, axis, budget)
    var x = conditions[0]
    var formula = _elementary_formula(d, profile, s, function, x)
    var nonfinite = _elementary_nonfinite(d, p, profile, x, _elementary_rows()[function])
    var body = _ite(d, profile, s, s.op(_FINITE, [x]), formula, nonfinite)
    var result = _conditional(d, p, c, body, False, conditions[1], budget)
    for inequality in conditions[2]:
        _charge(budget)
        result = _trans(d, result, _conditional(d, p, c, result.right, False, inequality, budget))
    result = _trans(d, result, _conditional(d, p, c, result.right, True, d.eq_refl(c, x), budget))
    var name = _elementary_names()[function]
    var target = s.eq(_named(d, profile, name, [x]), result.right)
    return d.convert(result.proof, target, [d.import_symbol(profile.name(name))])


def _axis_names() -> List[String]:
    var result = List[String]()
    for suffix in ["positive_infinity", "negative_infinity", "positive_imaginary_infinity",
                   "negative_imaginary_infinity"]:
        for name in _elementary_names():
            result.append(String(name, "_at_", suffix))
    return result^
