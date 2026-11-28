"""Minimal-guard order and positive-infinity derivations over a proof-DAG session.

The G1 scale witness mentions the fixed `x`, so it is fixed on its chain: `_exists_intro` runs under the scale's frame
and the result is lifted out over it (`_dag_choice._lift`). Ground motives bind their variables.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import (
    conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, disjunction_elim as _disjunction_elim, exists_intro as _exists_intro, iff_right as _iff_right, move_to as _move_to, not_intro as _not_intro,
)
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _REAL, _LT, _LE, _DINF
from ._dag_carrier import _dag_table
from ._dag_choice import _lift
from ._dag_literal_facts import _not_by_conversion
from ._dag_order import _g3, _g4, _le_intro, _prop_transport
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _congr, _equation, _refl


def _positive_cases(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr,
                    positive: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var infinity = s.op(_DINF, [one])
    var negative = s.op(_DINF, [s.op(_NEG, [one])])
    var real = s.op(_REAL, [x])
    var eq = s.eq(x, infinity)
    var neq = s.eq(x, negative)
    var target = s.or_(real, eq)
    var ext = d.and_right(d.imp_elim(p.clause(d, c, "G5", 0, 6, [zero, x]), positive))
    var r = p.assume(d, c, real)
    var a = p.assume(d, c, eq)
    var b = p.assume(d, c, neq)
    var shifted = _congr(d, s, b, _LT, [_refl(d, b, zero), _equation(d, x, negative, d.hypothesis(b))])
    var lower = d.and_left(d.imp_elim(p.clause(d, b, "G5", 1, 6, [zero]), _g3(d, p, b, 1, [], [])))
    var cycle = d.imp_elim(d.imp_elim(p.clause(d, b, "G5", 5, 6, [negative, zero, negative]), lower),
                           _prop_transport(d, p, b, shifted.proof, positive))
    var absurd = _contradiction_convertible(d, p.clause(d, b, "G5", 3, 6, [negative]), cycle)
    var branches: List[DagStep] = [d.imp_intro(r, d.or_left(d.hypothesis(r), eq)),
                                   d.imp_intro(a, d.or_right(real, d.hypothesis(a))),
                                   d.imp_intro(b, d.false_elim(absurd, target))]
    return _disjunction_elim(d, ext, [real, eq, neq], branches)


def _positive_nonzero(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr,
                      positive: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var h = p.assume(d, c, s.eq(x, zero))
    var equation = _congr(d, s, h, _LT, [_refl(d, h, zero), _equation(d, x, zero, d.hypothesis(h))])
    var absurd = d.convert(_prop_transport(d, p, h, equation.proof, positive), d.false_())
    return _not_intro(d, h, absurd)


def _positive_infinity_product(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr, real: DagStep,
                               positive: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var finite = _g3(d, p, c, 0, [x], [real])
    var nonzero = _positive_nonzero(d, p, c, x, positive)
    var fo = p.g2(d, c, 1, [], [])
    var no = _not_by_conversion(d, p, c, s.eq(one, zero))
    var valid = _conjunction(d, c, [finite, nonzero, fo, no])
    var equivalence = d.imp_elim(p.clause(d, c, "G1", 3, 5, [x, one]), valid)
    var scale = p.fix(d, c, s.scalar, "scale")
    var st = scale[1]
    var body = s.conj([s.op(_REAL, [st]), s.op(_LT, [zero, st]), s.eq(x, s.op(_TIMES, [st, one]))])
    var evidence = _conjunction(d, c, [real, positive, d.eq_refl(c, x)])
    var witness = _exists_intro(d, scale[0], st, body, x, evidence)
    var same = d.imp_elim(_iff_right(d, equivalence), witness)
    var product = d.imp_elim(_dag_table(d, p, c, "times_nonzero_directed", [x, one]), valid)
    return _lift(d, d.eq_trans(product, same), scale[0], zero)


def _positive_mul(d: _DagSession, mut p: _DagProofs) raises LibError -> DagStep:
    """`∀x y. 0 < x ∧ 0 < y → 0 < x * y`, closed at the base frame."""
    var s = p.s.copy()
    var root = d.base()
    var a = p.fix(d, root, s.scalar, "x")
    var b = p.fix(d, a[0], s.scalar, "y")
    var x = a[1]
    var y = b[1]
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var infinity = s.op(_DINF, [one])
    var c = p.assume(d, b[0], s.conj([s.op(_LT, [zero, x]), s.op(_LT, [zero, y])]))
    var px = d.and_left(d.hypothesis(c))
    var py = d.and_right(d.hypothesis(c))
    var cases_x = _positive_cases(d, p, c, x, px)
    var cases_y = _positive_cases(d, p, c, y, py)
    var positive_infinity = d.and_right(d.imp_elim(p.clause(d, c, "G5", 1, 6, [zero]), _g3(d, p, c, 1, [], [])))
    var outer = List[DagStep]()
    for xreal in [True, False]:
        var hx = p.assume(d, c, s.op(_REAL, [x]) if xreal else s.eq(x, infinity))
        var inner = List[DagStep]()
        for yreal in [True, False]:
            var hy = p.assume(d, hx, s.op(_REAL, [y]) if yreal else s.eq(y, infinity))
            var proof: DagStep
            if xreal and yreal:
                var law = _g4(d, p, hy, 4, [x, y], [d.hypothesis(hx), d.hypothesis(hy)])
                proof = d.imp_elim(d.imp_elim(law, px), py)
            else:
                var ex = _refl(d, hy, x) if xreal else _equation(d, x, infinity, d.hypothesis(hx))
                var ey = _refl(d, hy, y) if yreal else _equation(d, y, infinity, d.hypothesis(hy))
                var product = _congr(d, s, hy, _TIMES, [ex, ey])
                var value: DagStep
                if xreal or yreal:
                    value = _positive_infinity_product(d, p, hy, x if xreal else y,
                                                       d.hypothesis(hx) if xreal else d.hypothesis(hy),
                                                       px if xreal else py)
                else:
                    var fo = p.g2(d, hy, 1, [], [])
                    var no = _not_by_conversion(d, p, hy, s.eq(one, zero))
                    value = d.imp_elim(_dag_table(d, p, hy, "times_directed_directed", [one, one]),
                                       _conjunction(d, hy, [fo, no, fo, no]))
                var equality = d.eq_trans(product.proof, value)
                var v = p.fresh(d, "product", s.scalar)
                var motive = dag_lambda(v, s.op(_LT, [zero, v]))
                proof = d.eq_subst(motive, d.eq_sym(equality), positive_infinity)
            inner.append(d.imp_intro(hy, _move_to(d, proof, hy)))
        outer.append(d.imp_intro(hx, d.or_elim(cases_y, inner[0], inner[1])))
    var proof = d.or_elim(cases_x, outer[0], outer[1])
    return d.discharge(_move_to(d, proof, c), [c, b[0], a[0]])


def _nonnegative_square(d: _DagSession, mut p: _DagProofs) raises LibError -> DagStep:
    """`∀x. real x → 0 ≤ x * x`, closed at the base frame."""
    var s = p.s.copy()
    var root = d.base()
    var v = p.fix(d, root, s.scalar, "x")
    var x = v[1]
    var c = p.assume(d, v[0], s.op(_REAL, [x]))
    var rx = d.hypothesis(c)
    var zero = s.op(_ZERO, [])
    var square = s.op(_TIMES, [x, x])
    var rzero = _g3(d, p, c, 1, [], [])
    var rsquare = _g3(d, p, c, 4, [x, x], [rx, rx])
    var cases = _g4(d, p, c, 2, [zero, x], [rzero, rx])
    var propositions: List[DagExpr] = [s.op(_LT, [zero, x]), s.eq(zero, x), s.op(_LT, [x, zero])]
    var branches = List[DagStep]()
    for kind in range(3):
        var branch = p.assume(d, c, propositions[kind])
        var evidence = d.hypothesis(branch)
        var proof: DagStep
        if kind == 1:
            var eq = _equation(d, x, zero, d.eq_sym(evidence))
            var vanishes = _congr(d, s, branch, _TIMES, [eq, eq])
            var u = p.fresh(d, "square", s.scalar)
            var motive = dag_lambda(u, s.op(_LE, [zero, u]))
            proof = d.eq_subst(motive, d.eq_sym(vanishes.proof), d.convert(d.truth(branch), s.op(_LE, [zero, zero])))
        else:
            var positive: DagStep
            if kind == 0:
                positive = d.imp_elim(d.imp_elim(_g4(d, p, branch, 4, [x, x], [rx, rx]), evidence), evidence)
            else:
                var nx = s.op(_NEG, [x])
                var rn = _g3(d, p, branch, 5, [x], [rx])
                var shifted = d.imp_elim(_g4(d, p, branch, 3, [x, zero, nx], [rx, rzero, rn]), evidence)
                var fx = _g3(d, p, branch, 0, [x], [rx])
                var cancel = p.g2(d, branch, 12, [x], [fx])
                var equation = _congr(d, s, branch, _LT, [_equation(d, s.op(_PLUS, [x, nx]), zero, cancel),
                                                          _refl(d, branch, nx)])
                var posn = _prop_transport(d, p, branch, equation.proof, shifted)
                var product = d.imp_elim(d.imp_elim(_g4(d, p, branch, 4, [nx, nx], [rn, rn]), posn), posn)
                var minus = s.op(_NEG, [s.op(_ONE, [])])
                var negation = _equation(d, nx, s.op(_TIMES, [minus, x]), _dag_table(d, p, branch, "neg", [x]))
                var squares = _congr(d, s, branch, _TIMES, [negation, negation])
                positive = _prop_transport(d, p, branch, _congr(d, s, branch, _LT, [_refl(d, branch, zero),
                                                                                   squares]).proof, product)
            proof = _le_intro(d, p, branch, zero, square, rzero, rsquare, d.or_left(positive, s.eq(zero, square)))
        branches.append(d.imp_intro(branch, _move_to(d, proof, branch)))
    var proof = _disjunction_elim(d, cases, propositions, branches)
    return d.discharge(_move_to(d, proof, c), [c, v[0]])
