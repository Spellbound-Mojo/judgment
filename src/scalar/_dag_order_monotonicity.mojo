"""Extended-real monotonicity with finite real translations and positive factors, over a proof-DAG session.

As in `_dag_order_closure`: the G1 scale witness is fixed on the factor's chain, `_exists_intro` runs under its frame
and the result is lifted out over it.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import (
    conjunct as _conjunct, conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, disjunction_elim as _disjunction_elim, exists_intro as _exists_intro, iff_right as _iff_right, move_to as _move_to,
)
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _REAL, _LT, _DINF
from ._dag_carrier import _dag_table
from ._dag_choice import _lift
from ._dag_literal_facts import _not_by_conversion
from ._dag_order import _g3, _g4, _prop_transport
from ._dag_order_closure import _positive_nonzero
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _congr, _equation, _nonzero_product, _refl, _trans


def _positive_axis_product(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr, axis: DagExpr, real: DagStep,
                           positive: DagStep, mut budget: Budget) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var finite = _g3(d, p, c, 0, [x], [real])
    var nonzero = _positive_nonzero(d, p, c, x, positive)
    var fa = p.g2(d, c, 1, [], [])
    if axis.node() != one.node():
        fa = p.g2(d, c, 5, [one], [fa])
    var na = _not_by_conversion(d, p, c, s.eq(axis, zero))
    var direction = s.op(_TIMES, [x, axis])
    var fd = p.g2(d, c, 4, [x, axis], [finite, fa])
    var nd = _nonzero_product(d, p, c, x, axis, finite, nonzero, fa, na, budget)
    var equivalence = d.imp_elim(p.clause(d, c, "G1", 3, 5, [direction, axis]), _conjunction(d, c, [fd, nd, fa, na]))
    var scale = p.fix(d, c, s.scalar, "scale")
    var st = scale[1]
    var body = s.conj([s.op(_REAL, [st]), s.op(_LT, [zero, st]), s.eq(direction, s.op(_TIMES, [st, axis]))])
    var evidence = _conjunction(d, c, [real, positive, d.eq_refl(c, direction)])
    var witness = _exists_intro(d, scale[0], st, body, x, evidence)
    var same = d.imp_elim(_iff_right(d, equivalence), witness)
    var product = d.imp_elim(_dag_table(d, p, c, "times_nonzero_directed", [x, axis]),
                             _conjunction(d, c, [finite, nonzero, fa, na]))
    return _lift(d, d.eq_trans(product, same), scale[0], zero)


def _finite_axis_sum(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, axis: DagExpr,
                     finite: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var one = s.op(_ONE, [])
    var fa = p.g2(d, c, 1, [], [])
    if axis.node() != one.node():
        fa = p.g2(d, c, 5, [one], [fa])
    var na = _not_by_conversion(d, p, c, s.eq(axis, s.op(_ZERO, [])))
    return d.imp_elim(_dag_table(d, p, c, "plus_finite_directed", [x, axis]), _conjunction(d, c, [finite, fa, na]))


def _real_mul_lt(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr, z: DagExpr, rx: DagStep,
                 ry: DagStep, rz: DagStep, pz: DagStep, xy: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var nx = s.op(_NEG, [x])
    var difference = s.op(_PLUS, [y, nx])
    var rnx = _g3(d, p, c, 5, [x], [rx])
    var rd = _g3(d, p, c, 3, [y, nx], [ry, rnx])
    var fx = _g3(d, p, c, 0, [x], [rx])
    var fy = _g3(d, p, c, 0, [y], [ry])
    var fz = _g3(d, p, c, 0, [z], [rz])
    var fnx = p.g2(d, c, 5, [x], [fx])
    var shifted = d.imp_elim(_g4(d, p, c, 3, [x, y, nx], [rx, ry, rnx]), xy)
    var cancellation = _equation(d, s.op(_PLUS, [x, nx]), zero, p.g2(d, c, 12, [x], [fx]))
    var pd = _prop_transport(d, p, c, _congr(d, s, c, _LT, [cancellation, _refl(d, c, difference)]).proof, shifted)
    var positive_product = d.imp_elim(d.imp_elim(_g4(d, p, c, 4, [z, difference], [rz, rd]), pz), pd)
    var product = s.op(_TIMES, [z, difference])
    var zy = s.op(_TIMES, [z, y])
    var zx = s.op(_TIMES, [z, x])
    var znx = s.op(_TIMES, [z, nx])
    var minus = s.op(_NEG, [s.op(_ONE, [])])
    var a = _congr(d, s, c, _TIMES, [_refl(d, c, z), _equation(d, nx, s.op(_TIMES, [minus, x]),
                                                                _dag_table(d, p, c, "neg", [x]))])
    var b = _equation(d, s.op(_NEG, [zx]), s.op(_TIMES, [minus, zx]), _dag_table(d, p, c, "neg", [zx]))
    var negproduct = _equation(d, znx, b.left, d.eq_trans(a.proof, d.eq_sym(b.proof)))
    var distribution = _equation(d, product, s.op(_PLUS, [zy, znx]), p.g2(d, c, 13, [z, y, nx], [fz, fy, fnx]))
    var difference_eq = _trans(d, distribution, _congr(d, s, c, _PLUS, [_refl(d, c, zy), negproduct]))
    var positive_difference = _prop_transport(d, p, c, _congr(d, s, c, _LT, [_refl(d, c, zero),
                                                                             difference_eq]).proof, positive_product)
    var rzxy = _g3(d, p, c, 4, [z, x], [rz, rx])
    var rzy = _g3(d, p, c, 4, [z, y], [rz, ry])
    var rnzx = _g3(d, p, c, 5, [zx], [rzxy])
    var rdiff = _g3(d, p, c, 3, [zy, b.left], [rzy, rnzx])
    var law = _g4(d, p, c, 3, [zero, difference_eq.right, zx], [_g3(d, p, c, 1, [], []), rdiff, rzxy])
    var shifted_again = d.imp_elim(law, positive_difference)
    var fzx = p.g2(d, c, 4, [z, x], [fz, fx])
    var cancel = _equation(d, s.op(_PLUS, [zx, b.left]), zero, p.g2(d, c, 12, [zx], [fzx]))
    var finish = _congr(d, s, c, _PLUS, [_refl(d, c, zy), cancel])
    return _prop_transport(d, p, c, _congr(d, s, c, _LT, [_refl(d, c, zx), finish]).proof, shifted_again)


def _monotonicity(d: _DagSession, mut p: _DagProofs, multiplication: Bool,
                  mut budget: Budget) raises LibError -> DagStep:
    """`∀x y z. real z ∧ (0 < z) ∧ x < y → x ∘ z < y ∘ z` for ∘ = + (or ·, with 0 < z), closed at the base frame."""
    var s = p.s.copy()
    var root = d.base()
    var vx = p.fix(d, root, s.scalar, "x")
    var vy = p.fix(d, vx[0], s.scalar, "y")
    var vz = p.fix(d, vy[0], s.scalar, "z")
    var x = vx[1]
    var y = vy[1]
    var z = vz[1]
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var axes: List[DagExpr] = [one, s.op(_NEG, [one])]
    var infinity: List[DagExpr] = [s.op(_DINF, [axes[0]]), s.op(_DINF, [axes[1]])]
    var atoms: List[DagExpr] = [s.op(_REAL, [z])]
    if multiplication:
        atoms.append(s.op(_LT, [zero, z]))
    atoms.append(s.op(_LT, [x, y]))
    var c = p.assume(d, vz[0], s.conj(atoms))
    var hypothesis = d.hypothesis(c)
    var rz = _conjunct(d, hypothesis, 0, len(atoms))
    var xy = _conjunct(d, hypothesis, len(atoms) - 1, len(atoms))
    var pz = _conjunct(d, hypothesis, 1, len(atoms))
    var fz = _g3(d, p, c, 0, [z], [rz])
    var ext = d.imp_elim(p.clause(d, c, "G5", 0, 6, [x, y]), xy)
    var ax: List[DagExpr] = [s.op(_REAL, [x]), s.eq(x, infinity[0]), s.eq(x, infinity[1])]
    var ay: List[DagExpr] = [s.op(_REAL, [y]), s.eq(y, infinity[0]), s.eq(y, infinity[1])]
    var op = _TIMES if multiplication else _PLUS
    var target = s.op(_LT, [s.op(op, [x, z]), s.op(op, [y, z])])
    var outer = List[DagStep]()
    for ix in range(3):
        var hx = p.assume(d, c, ax[ix])
        var inner = List[DagStep]()
        for iy in range(3):
            var hy = p.assume(d, hx, ay[iy])
            var cc = hy
            var px = d.hypothesis(hx)
            var py = d.hypothesis(cc)
            var a = x if ix == 0 else infinity[ix - 1]
            var b = y if iy == 0 else infinity[iy - 1]
            var ea = _refl(d, cc, x) if ix == 0 else _equation(d, x, a, px)
            var eb = _refl(d, cc, y) if iy == 0 else _equation(d, y, b, py)
            var representative = _prop_transport(d, p, cc, _congr(d, s, cc, _LT, [ea, eb]).proof, xy)
            var invalid = (ix == 0 and iy == 2) or (ix == 1 and iy == 0)
            var proof: DagStep
            if invalid:
                var finite_real = x if ix == 0 else y
                var bounds = d.imp_elim(p.clause(d, cc, "G5", 1, 6, [finite_real]), px if ix == 0 else py)
                var reverse = d.and_left(bounds) if ix == 0 else d.and_right(bounds)
                var cycle = d.imp_elim(d.imp_elim(p.clause(d, cc, "G5", 5, 6, [a, b, a]), representative), reverse)
                proof = d.false_elim(_contradiction_convertible(d, p.clause(d, cc, "G5", 3, 6, [a]), cycle), target)
            else:
                var va = _congr(d, s, cc, op, [ea, _refl(d, cc, z)])
                var vb = _congr(d, s, cc, op, [eb, _refl(d, cc, z)])
                if ix != 0:
                    var value: DagStep
                    if multiplication:
                        value = _positive_axis_product(d, p, cc, z, axes[ix - 1], rz, pz, budget)
                    else:
                        value = _finite_axis_sum(d, p, cc, z, axes[ix - 1], fz)
                    va = _trans(d, va, _equation(d, va.right, a, value))
                if iy != 0:
                    var value: DagStep
                    if multiplication:
                        value = _positive_axis_product(d, p, cc, z, axes[iy - 1], rz, pz, budget)
                    else:
                        value = _finite_axis_sum(d, p, cc, z, axes[iy - 1], fz)
                    vb = _trans(d, vb, _equation(d, vb.right, b, value))
                var compared: DagStep
                if ix == 0 and iy == 0:
                    if multiplication:
                        compared = _real_mul_lt(d, p, cc, x, y, z, px, py, rz, pz, xy)
                    else:
                        compared = d.imp_elim(_g4(d, p, cc, 3, [x, y, z], [px, py, rz]), xy)
                elif ix == 0 or iy == 0:
                    var realterm = va.right if ix == 0 else vb.right
                    var realproof = _g3(d, p, cc, 4 if multiplication else 3, [x if ix == 0 else y, z],
                                        [px if ix == 0 else py, rz])
                    var bounds = d.imp_elim(p.clause(d, cc, "G5", 1, 6, [realterm]), realproof)
                    compared = d.and_right(bounds) if ix == 0 else d.and_left(bounds)
                else:
                    compared = representative
                proof = _prop_transport(d, p, cc, d.eq_sym(_congr(d, s, cc, _LT, [va, vb]).proof), compared)
            inner.append(d.imp_intro(hy, _move_to(d, proof, hy)))
        outer.append(d.imp_intro(hx, _disjunction_elim(d, _move_to(d, d.and_right(ext), hx), ay, inner)))
    var proof = _disjunction_elim(d, d.and_left(ext), ax, outer)
    return d.discharge(_move_to(d, proof, c), [c, vz[0], vy[0], vx[0]])
