"""Finite sums and real signed products with the two real infinities, over a proof-DAG session.

The G1 scale witness is fixed on the factor's chain and lifted out, as in `_dag_order_closure`.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import (
    conjunction as _conjunction, disjunction_elim as _disjunction_elim, exists_intro as _exists_intro, iff_right as _iff_right, move_to as _move_to, not_intro as _not_intro,
)
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _FINITE, _REAL, _LT, _DINF, _INDET
from ._dag_carrier import _dag_table
from ._dag_choice import _lift
from ._dag_elementary import _ite
from ._dag_literal_facts import _not_by_conversion
from ._dag_order import _g3, _g4, _prop_transport
from ._dag_order_monotonicity import _finite_axis_sum, _positive_axis_product
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _congr, _equation, _nonzero_product, _refl, _trans
from ._dag_x4_recipes import _conditional


def _negative_axis_product(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr, axis: DagExpr, real: DagStep,
                           negative: DagStep, mut budget: Budget) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var minus = s.op(_NEG, [one])
    var opposite = s.op(_NEG, [axis])
    var nx = s.op(_NEG, [x])
    var fx = _g3(d, p, c, 0, [x], [real])
    var rn = _g3(d, p, c, 5, [x], [real])
    var shifted = d.imp_elim(_g4(d, p, c, 3, [x, zero, nx], [real, _g3(d, p, c, 1, [], []), rn]), negative)
    var cancel = _equation(d, s.op(_PLUS, [x, nx]), zero, p.g2(d, c, 12, [x], [fx]))
    var posn = _prop_transport(d, p, c, _congr(d, s, c, _LT, [cancel, _refl(d, c, nx)]).proof, shifted)
    var hz = p.assume(d, c, s.eq(x, zero))
    var zero_lt = _prop_transport(d, p, hz, _congr(d, s, hz, _LT, [_equation(d, x, zero, d.hypothesis(hz)),
                                                                  _refl(d, hz, zero)]).proof, negative)
    var nz = _not_intro(d, hz, d.convert(zero_lt, d.false_()))
    var fo = p.g2(d, c, 1, [], [])
    var fm = p.g2(d, c, 5, [one], [fo])
    var fa = fo if axis.node() == one.node() else fm
    var fb = fm if axis.node() == one.node() else fo
    var na = _not_by_conversion(d, p, c, s.eq(axis, zero))
    var nb = _not_by_conversion(d, p, c, s.eq(opposite, zero))
    var direction = s.op(_TIMES, [x, axis])
    var fd = p.g2(d, c, 4, [x, axis], [fx, fa])
    var nd = _nonzero_product(d, p, c, x, axis, fx, nz, fa, na, budget)
    var negation = _equation(d, nx, s.op(_TIMES, [minus, x]), _dag_table(d, p, c, "neg", [x]))
    var equation = _congr(d, s, c, _TIMES, [negation, _refl(d, c, opposite)])
    var scale = p.fix(d, c, s.scalar, "scale")
    var st = scale[1]
    var body = s.conj([s.op(_REAL, [st]), s.op(_LT, [zero, st]), s.eq(direction, s.op(_TIMES, [st, opposite]))])
    var evidence = _conjunction(d, c, [rn, posn, d.eq_sym(equation.proof)])
    var witness = _exists_intro(d, scale[0], st, body, nx, evidence)
    var iff = d.imp_elim(p.clause(d, c, "G1", 3, 5, [direction, opposite]), _conjunction(d, c, [fd, nd, fb, nb]))
    var same = d.imp_elim(_iff_right(d, iff), witness)
    var product = d.imp_elim(_dag_table(d, p, c, "times_nonzero_directed", [x, axis]),
                             _conjunction(d, c, [fx, nz, fa, na]))
    return _lift(d, d.eq_trans(product, same), scale[0], zero)


def _infinity_law(d: _DagSession, mut p: _DagProofs, multiplication: Bool, negative: Bool,
                  mut budget: Budget) raises LibError -> DagStep:
    """`x + ±∞ = ±∞` for finite `x`, or `x · ±∞` by the sign of real `x`, closed at the base frame."""
    var s = p.s.copy()
    var profile = p.profile.copy()
    var root = d.base()
    var v = p.fix(d, root, s.scalar, "x")
    var x = v[1]
    var c = p.assume(d, v[0], s.op(_REAL if multiplication else _FINITE, [x]))
    var fact = d.hypothesis(c)
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var axis = s.op(_NEG, [one]) if negative else one
    if not multiplication:
        return d.discharge(_move_to(d, _finite_axis_sum(d, p, c, x, axis, fact), c), [c, v[0]])
    var infinity = s.op(_DINF, [axis])
    var opposite = s.op(_DINF, [s.op(_NEG, [axis])])
    var indet = s.op(_INDET, [])
    var xzero = s.eq(x, zero)
    var xpos = s.op(_LT, [zero, x])
    var rhs = _ite(d, profile, s, xzero, indet, _ite(d, profile, s, xpos, infinity, opposite))
    var cases = _g4(d, p, c, 2, [zero, x], [_g3(d, p, c, 1, [], []), fact])
    var propositions: List[DagExpr] = [xpos, s.eq(zero, x), s.op(_LT, [x, zero])]
    var branches = List[DagStep]()
    for kind in range(3):
        var cc = p.assume(d, c, propositions[kind])
        var evidence = d.hypothesis(cc)
        var product: DagStep
        var reduction = _refl(d, cc, rhs)
        if kind == 1:
            var eq = _equation(d, x, zero, d.eq_sym(evidence))
            var replaced = _congr(d, s, cc, _TIMES, [eq, _refl(d, cc, infinity)])
            var fa = p.g2(d, cc, 1, [], [])
            if negative:
                fa = p.g2(d, cc, 5, [one], [fa])
            var na = _not_by_conversion(d, p, cc, s.eq(axis, zero))
            var table = d.imp_elim(_dag_table(d, p, cc, "times_zero_directed", [axis]), d.and_intro(fa, na))
            product = d.eq_trans(replaced.proof, table)
            reduction = _conditional(d, p, cc, rhs, True, eq.proof, budget)
        else:
            var hz = p.assume(d, cc, xzero)
            var equality = _equation(d, x, zero, d.hypothesis(hz))
            var substituted = _congr(d, s, hz, _LT, [_refl(d, hz, zero), equality]) if kind == 0 else _congr(
                d, s, hz, _LT, [equality, _refl(d, hz, zero)])
            var absurd = d.convert(_prop_transport(d, p, hz, substituted.proof, evidence), d.false_())
            var nonzero = _not_intro(d, hz, absurd)
            reduction = _conditional(d, p, cc, rhs, False, nonzero, budget)
            var test = evidence
            if kind == 2:
                var hp = p.assume(d, cc, xpos)
                var cycle = d.imp_elim(d.imp_elim(p.clause(d, hp, "G5", 5, 6, [zero, x, zero]), d.hypothesis(hp)),
                                       evidence)
                test = _not_intro(d, hp, d.convert(cycle, d.false_()))
            reduction = _trans(d, reduction, _conditional(d, p, cc, reduction.right, kind == 0, test, budget))
            if kind == 0:
                product = _positive_axis_product(d, p, cc, x, axis, fact, evidence, budget)
            else:
                product = _negative_axis_product(d, p, cc, x, axis, fact, evidence, budget)
        branches.append(d.imp_intro(cc, _move_to(d, d.eq_trans(product, d.eq_sym(reduction.proof)), cc)))
    var proof = _disjunction_elim(d, cases, propositions, branches)
    return d.discharge(_move_to(d, proof, c), [c, v[0]])
