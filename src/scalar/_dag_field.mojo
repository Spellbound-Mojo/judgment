"""Finite field derivations over a proof-DAG session.

`_add_cancel` and what follows it need global ACU.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import contradiction_convertible as _contradiction_convertible, move_to as _move_to, not_intro as _not_intro
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _INV
from ._dag_proofs import _DagProofs
from ._dag_carrier import _dag_one_nonzero


def _finite_product(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr, fx: DagStep,
                    fy: DagStep) raises LibError -> DagStep:
    return p.g2(d, c, 4, [x, y], [fx, fy])


def _left_unit(d: _DagSession, p: _DagProofs, c: DagFrame, op: Int, x: DagExpr, fx: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var multiplicative = op == _TIMES
    var unit = s.op(_ONE if multiplicative else _ZERO, [])
    var fu = p.g2(d, c, 1 if multiplicative else 0, [], [])
    var comm = p.g2(d, c, 10 if multiplicative else 7, [unit, x], [fu, fx])
    var right = p.g2(d, c, 11 if multiplicative else 8, [x], [fx])
    return d.eq_trans(comm, right)


def _zero_product(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, fx: DagStep) raises LibError -> DagStep:
    """x * 0 = 0, from distributivity and additive inverses on finite values."""
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var fzero = p.g2(d, c, 0, [], [])
    var t = s.op(_TIMES, [x, zero])
    var ft = _finite_product(d, p, c, x, zero, fx, fzero)
    var nt = s.op(_NEG, [t])
    var fnt = p.g2(d, c, 5, [t], [ft])
    var expand = p.g2(d, c, 13, [x, zero, zero], [fx, fzero, fzero])
    if s.op(_PLUS, [zero, zero]).node() != zero.node():
        # Before ACU admission the unit step is needed; after it, 0 + 0 is 0 and the step is omitted (as `_field`).
        var zz = p.g2(d, c, 8, [zero], [fzero])
        var introduce = p.congr(d, c, _TIMES, [d.eq_refl(c, x), d.eq_sym(zz)])
        expand = d.eq_trans(introduce, expand)
    var cancel = p.congr(d, c, _PLUS, [expand, d.eq_refl(c, nt)])
    var inverse = p.g2(d, c, 12, [t], [ft])
    var assoc = p.g2(d, c, 6, [t, t, nt], [ft, ft, fnt])
    var inner = p.congr(d, c, _PLUS, [d.eq_refl(c, t), inverse])
    var unit = p.g2(d, c, 8, [t], [ft])
    return d.eq_sym(d.eq_trans(d.eq_trans(d.eq_trans(d.eq_trans(d.eq_sym(inverse), cancel), assoc), inner), unit))


def _nonzero_product(d: _DagSession, p: _DagProofs, c0: DagFrame, x: DagExpr, y: DagExpr, fx: DagStep, nx: DagStep,
                     fy: DagStep, ny: DagStep) raises LibError -> DagStep:
    """A product of finite nonzero values is nonzero (Corollary X-7)."""
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var xy = s.op(_TIMES, [x, y])
    var assumed = p.assume(d, c0, s.eq(xy, zero))
    var c = assumed
    var invx = s.op(_INV, [x])
    var inverse = p.g2(d, c, 14, [x], [fx, nx])
    var fi = d.and_left(inverse)
    var fzero = p.g2(d, c, 0, [], [])
    # (x*y)*inv(x) = x*(y*inv(x)) = x*(inv(x)*y) = (x*inv(x))*y = 1*y = y.
    var chain = p.g2(d, c, 9, [x, y, invx], [fx, fy, fi])
    var swap = p.g2(d, c, 10, [y, invx], [fy, fi])
    chain = d.eq_trans(chain, p.congr(d, c, _TIMES, [d.eq_refl(c, x), swap]))
    chain = d.eq_trans(chain, d.eq_sym(p.g2(d, c, 9, [x, invx, y], [fx, fi, fy])))
    chain = d.eq_trans(chain, p.congr(d, c, _TIMES, [d.and_right(inverse), d.eq_refl(c, y)]))
    chain = d.eq_trans(chain, _left_unit(d, p, c, _TIMES, y, fy))
    var vanishes = p.congr(d, c, _TIMES, [d.hypothesis(assumed), d.eq_refl(c, invx)])
    vanishes = d.eq_trans(vanishes, p.g2(d, c, 10, [zero, invx], [fzero, fi]))
    vanishes = d.eq_trans(vanishes, _zero_product(d, p, c, invx, fi))
    var absurd = _contradiction_convertible(d, ny, d.eq_trans(d.eq_sym(chain), vanishes))
    # Place the contradiction under the assumption even when ny was proved in an ancestor (as `_field`).
    absurd = _move_to(d, absurd, c)
    return _not_intro(d, assumed, absurd)


def _add_cancel(d: _DagSession, p: _DagProofs, c: DagFrame, a: DagExpr, b: DagExpr, x: DagExpr, fx: DagStep,
                equation: DagStep) raises LibError -> DagStep:
    """Cancel a finite common summand after global ACU has been admitted."""
    var s = p.s.copy()
    var inverse = p.g2(d, c, 12, [x], [fx])
    var left = p.congr(d, c, _PLUS, [d.eq_refl(c, a), inverse])
    var right = p.congr(d, c, _PLUS, [d.eq_refl(c, b), inverse])
    var middle = p.congr(d, c, _PLUS, [equation, d.eq_refl(c, s.op(_NEG, [x]))])
    return d.eq_trans(d.eq_trans(d.eq_sym(left), middle), right)


def _neg_unique(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr, fx: DagStep,
                sum_zero: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var inverse = p.g2(d, c, 12, [x], [fx])
    return _add_cancel(d, p, c, y, s.op(_NEG, [x]), x, fx, d.eq_trans(sum_zero, d.eq_sym(inverse)))


def _neg_neg(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, fx: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var nx = s.op(_NEG, [x])
    var finite_n = p.g2(d, c, 5, [x], [fx])
    var inverse = p.g2(d, c, 12, [x], [fx])
    return d.eq_sym(_neg_unique(d, p, c, nx, x, finite_n, inverse))


def _neg_add(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr, fx: DagStep,
             fy: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var sum_ = s.op(_PLUS, [x, y])
    var candidate = s.op(_PLUS, [s.op(_NEG, [x]), s.op(_NEG, [y])])
    var closure = p.g2(d, c, 3, [x, y], [fx, fy])
    var cancels = p.congr(d, c, _PLUS, [p.g2(d, c, 12, [x], [fx]), p.g2(d, c, 12, [y], [fy])])
    return d.eq_sym(_neg_unique(d, p, c, sum_, candidate, closure, cancels))


def _neg_product(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr, fx: DagStep,
                 fy: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var ny = s.op(_NEG, [y])
    var fny = p.g2(d, c, 5, [y], [fy])
    var xy = s.op(_TIMES, [x, y])
    var candidate = s.op(_TIMES, [x, ny])
    var closure = _finite_product(d, p, c, x, y, fx, fy)
    var distribution = p.g2(d, c, 13, [x, y, ny], [fx, fy, fny])
    var inverse = p.g2(d, c, 12, [y], [fy])
    var cancels = d.eq_trans(d.eq_sym(distribution), p.congr(d, c, _TIMES, [d.eq_refl(c, x), inverse]))
    cancels = d.eq_trans(cancels, _zero_product(d, p, c, x, fx))
    return _neg_unique(d, p, c, xy, candidate, closure, cancels)


def _factor_nonzero(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr, fy: DagStep,
                    product_one: DagStep) raises LibError -> DagStep:
    """A factor of a product equal to one cannot vanish; requires global ACU."""
    var s = p.s.copy()
    var h = p.assume(d, c, s.eq(x, s.op(_ZERO, [])))
    var vanishes = p.congr(d, h, _TIMES, [d.hypothesis(h), d.eq_refl(h, y)])
    vanishes = d.eq_trans(vanishes, _zero_product(d, p, h, y, fy))
    var one_zero = d.eq_trans(d.eq_sym(product_one), vanishes)
    var absurd = _contradiction_convertible(d, _dag_one_nonzero(d, p, h), one_zero)
    return _not_intro(d, h, absurd)


def _product_one_inverse(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr, fx: DagStep,
                         fy: DagStep, product_one: DagStep) raises LibError -> DagStep:
    """inv(x) = y from x * y = 1 on finite values; requires global ACU."""
    var s = p.s.copy()
    var nx = _factor_nonzero(d, p, c, x, y, fy, product_one)
    var inverse = d.and_right(p.g2(d, c, 14, [x], [fx, nx]))
    var ix = s.op(_INV, [x])
    var left = p.congr(d, c, _TIMES, [product_one, d.eq_refl(c, ix)])
    var right = p.congr(d, c, _TIMES, [inverse, d.eq_refl(c, y)])
    return d.eq_trans(d.eq_sym(left), right)
