"""Algebraic exponential and integer-power lemmas over a proof-DAG session, from G2, G6a, and G7.

`_induct` takes the β-reduced instance of a λ predicate (as in `_dag_naturals`); excluded middle is the profile's role,
used at the proposition it splits on.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import conjunction as _conjunction
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _INV, _POW, _EXP, _LOG, _LT
from ._dag_carrier import _dag_table
from ._dag_field import _neg_neg, _neg_product, _zero_product
from ._dag_integers import _integer_intro, _integer_split
from ._dag_literals import _pow_succ
from ._dag_naturals import _induct, _integer, _nat, _nat_bounds, _nat_real, _nat_step, _nat_zero
from ._dag_order import _g3, _le_split
from ._dag_proofs import _DagProofs


def _g7(d: _DagSession, p: _DagProofs, c: DagFrame, index: Int, args: List[DagExpr],
        facts: List[DagStep]) raises LibError -> DagStep:
    return d.imp_elim(p.clause(d, c, "G7", index, 11, args), _conjunction(d, c, facts))


def _exp_zero(d: _DagSession, p: _DagProofs, c: DagFrame) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var fz = p.g2(d, c, 0, [], [])
    var e = s.op(_EXP, [zero])
    var range_ = _g7(d, p, c, 1, [zero], [fz])
    var inverse = d.and_right(p.g2(d, c, 14, [e], [d.and_left(range_), d.and_right(range_)]))
    var hom = _g7(d, p, c, 0, [zero, zero], [fz, fz])
    var expanded = p.congr(d, c, _TIMES, [hom, d.eq_refl(c, s.op(_INV, [e]))])
    var cancel = p.congr(d, c, _TIMES, [d.eq_refl(c, e), inverse])
    return d.eq_sym(d.eq_trans(d.eq_trans(d.eq_sym(inverse), expanded), cancel))


def _exp_neg(d: _DagSession, p: _DagProofs, c: DagFrame, u: DagExpr, fu: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var nu = s.op(_NEG, [u])
    var finite_n = p.g2(d, c, 5, [u], [fu])
    var e = s.op(_EXP, [u])
    var en = s.op(_EXP, [nu])
    var hom = _g7(d, p, c, 0, [u, nu], [fu, finite_n])
    var cancel = p.congr(d, c, _EXP, [p.g2(d, c, 12, [u], [fu])])
    var product_one = d.eq_trans(d.eq_trans(d.eq_sym(hom), cancel), _exp_zero(d, p, c))
    var range_ = _g7(d, p, c, 1, [u], [fu])
    var fe = d.and_left(range_)
    # G7 already gives exp(u) ≠ 0: that evidence, not a ground 1 ≠ 0 contradiction.
    var inverse = d.and_right(p.g2(d, c, 14, [e], [fe, d.and_right(range_)]))
    var ie = s.op(_INV, [e])
    var left = p.congr(d, c, _TIMES, [product_one, d.eq_refl(c, ie)])
    var right = p.congr(d, c, _TIMES, [inverse, d.eq_refl(c, en)])
    return d.eq_trans(d.eq_sym(right), left)


def _exp_power_body(d: _DagSession, p: _DagProofs, u: DagExpr, e: DagExpr, m: DagExpr) raises LibError -> DagExpr:
    # _exp_nat's induction body at m: nat0 m ∧ exp(m * u) = e ^ m.
    var s = p.s.copy()
    return s.conj([_nat(d, p, m), s.eq(s.op(_EXP, [s.op(_TIMES, [m, u])]), s.op(_POW, [e, m]))])


def _exp_nat(d: _DagSession, mut p: _DagProofs, c: DagFrame, u: DagExpr, n: DagExpr, fu: DagStep,
             natural: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var one = s.op(_ONE, [])
    var e = s.op(_EXP, [u])
    var range_ = _g7(d, p, c, 1, [u], [fu])
    var fe = d.and_left(range_)
    var ne = d.and_right(range_)
    var base = p.congr(d, c, _EXP, [_zero_product(d, p, c, u, fu)])
    base = d.eq_trans(base, _exp_zero(d, p, c))
    base = d.eq_trans(base, d.eq_sym(d.imp_elim(_dag_table(d, p, c, "pow_nonzero_zero", [e]), range_)))
    base = d.and_intro(_nat_zero(d, p, c), base)
    var m = p.fix(d, c, s.scalar, "n")
    var mt = m[1]
    var mu = s.op(_TIMES, [mt, u])
    var body = _exp_power_body(d, p, u, e, mt)
    var predicate = dag_lambda(mt, body)
    var h = p.assume(d, m[0], body)
    var ih = d.hypothesis(h)
    var nm = d.and_left(ih)
    var rm = _nat_real(d, p, h, mt, nm)
    var fm = _g3(d, p, h, 0, [mt], [rm])
    var fo = p.g2(d, h, 1, [], [])
    var fmu = p.g2(d, h, 4, [mt, u], [fm, fu])
    var distribution = p.g2(d, h, 13, [u, mt, one], [fu, fm, fo])
    var step = p.congr(d, h, _EXP, [distribution])
    step = d.eq_trans(step, _g7(d, p, h, 0, [mu, u], [fmu, fu]))
    step = d.eq_trans(step, p.congr(d, h, _TIMES, [d.and_right(ih), d.eq_refl(h, e)]))
    var im = _integer_intro(d, p, mt, nm, True)
    var nonnegative = d.and_left(_nat_bounds(d, p, h, mt, nm))
    var recurrence = _pow_succ(d, p, h, e, mt, fe, ne, im, rm, nonnegative)
    step = d.eq_trans(step, d.eq_sym(recurrence))
    step = d.and_intro(_nat_step(d, p, h, mt, nm), step)
    step = d.forall_intro(m[0], d.imp_intro(h, step))
    return d.and_right(_induct(d, p, c, n, natural, predicate, base, step, _exp_power_body(d, p, u, e, n)))


def _exp_integer(d: _DagSession, mut p: _DagProofs, c: DagFrame, u: DagExpr, n: DagExpr, fu: DagStep,
                 integer: DagStep, finite_n: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var e = s.op(_EXP, [u])
    var m = s.op(_NEG, [n])
    var nu = s.op(_NEG, [u])
    var a = p.assume(d, c, _nat(d, p, n))
    var left = _exp_nat(d, p, a, u, n, fu, d.hypothesis(a))
    var b = p.assume(d, c, _nat(d, p, m))
    var nm = d.hypothesis(b)
    var rm = _nat_real(d, p, b, m, nm)
    var fm = _g3(d, p, b, 0, [m], [rm])
    var fnu = p.g2(d, b, 5, [u], [fu])
    var fnu_product = p.g2(d, b, 4, [n, u], [finite_n, fu])
    var neg_product = _neg_product(d, p, b, m, u, fm, fu)
    var neg_n_product = _neg_product(d, p, b, u, n, fu, finite_n)
    neg_product = d.eq_trans(neg_product, p.congr(d, b, _NEG, [neg_n_product]))
    neg_product = d.eq_trans(neg_product, _neg_neg(d, p, b, s.op(_TIMES, [n, u]), fnu_product))
    var right = p.congr(d, b, _EXP, [d.eq_sym(neg_product)])
    right = d.eq_trans(right, _exp_nat(d, p, b, nu, m, fnu, nm))
    right = d.eq_trans(right, p.congr(d, b, _POW, [_exp_neg(d, p, b, u, fu), d.eq_refl(b, m)]))
    var range_ = _g7(d, p, b, 1, [u], [fu])
    var positive = p.assume(d, b, s.op(_LT, [zero, m]))
    var recurrence = d.imp_elim(_dag_table(d, p, positive, "pow_finite_neg", [e, m]),
                                _conjunction(d, positive, [d.and_left(range_), d.and_right(range_),
                                                           _integer_intro(d, p, m, nm, True), d.hypothesis(positive)]))
    var double_neg = _neg_neg(d, p, positive, n, finite_n)
    var target = p.congr(d, positive, _POW, [d.eq_refl(positive, e), double_neg])
    var positive_result = d.eq_trans(d.eq_trans(right, d.eq_sym(recurrence)), target)
    var hz = p.assume(d, b, s.eq(zero, m))
    var fz = p.g2(d, hz, 0, [], [])
    var nzero = d.eq_sym(_neg_neg(d, p, hz, n, finite_n))
    nzero = d.eq_trans(nzero, p.congr(d, hz, _NEG, [d.eq_sym(d.hypothesis(hz))]))
    nzero = d.eq_trans(nzero, p.g2(d, hz, 12, [zero], [fz]))
    var ze = p.congr(d, hz, _TIMES, [nzero, d.eq_refl(hz, u)])
    ze = d.eq_trans(ze, _zero_product(d, p, hz, u, fu))
    var zl = d.eq_trans(p.congr(d, hz, _EXP, [ze]), _exp_zero(d, p, hz))
    var zr = p.congr(d, hz, _POW, [d.eq_refl(hz, e), nzero])
    zr = d.eq_trans(zr, d.imp_elim(_dag_table(d, p, hz, "pow_nonzero_zero", [e]), range_))
    var zero_result = d.eq_trans(zl, d.eq_sym(zr))
    var nonnegative = d.and_left(_nat_bounds(d, p, b, m, nm))
    var split = _le_split(d, p, b, zero, m, _g3(d, p, b, 1, [], []), rm, nonnegative)
    right = d.or_elim(split, d.imp_intro(positive, positive_result), d.imp_intro(hz, zero_result))
    return d.or_elim(_integer_split(d, p, n, integer), d.imp_intro(a, left), d.imp_intro(b, right))


def _power_formula(d: _DagSession, mut p: _DagProofs, c: DagFrame, z: DagExpr, w: DagExpr, fz: DagStep, nz: DagStep,
                   fw: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var integer = _integer(d, p, w)
    var a = p.assume(d, c, integer)
    var logz = s.op(_LOG, [z])
    var logarithm = _g7(d, p, a, 3, [z], [fz, nz])
    var fl = d.and_left(logarithm)
    var el = d.and_left(d.and_right(logarithm))
    var integral = _exp_integer(d, p, a, logz, w, fl, d.hypothesis(a), fw)
    integral = d.eq_trans(integral, p.congr(d, a, _POW, [el, d.eq_refl(a, w)]))
    var b = p.assume(d, c, s.not_(integer))
    var nonintegral = d.imp_elim(p.clause(d, b, "G6b", 0, 13, [z, w]),
                                 _conjunction(d, b, [fz, nz, fw, d.hypothesis(b)]))
    var em = d.use(c, d.fact(p.profile.name("excluded_middle")), [integer])
    return d.or_elim(em, d.imp_intro(a, d.eq_sym(integral)), d.imp_intro(b, nonintegral))
