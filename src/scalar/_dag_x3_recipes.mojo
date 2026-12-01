"""Algebraic power laws over a proof-DAG session: kinds 0–10.

`sqrt_sq` (kind 10, `_dag_sqrt_proofs`) builds rational literals (`_rational_literal`), so it needs the kind. The laws
`integer_real` and `integer_add` are used as the profile's integer theorems; an assumption of a conjunction is split into
its conjuncts; generalizing is `discharge` over the frames on the proof's chain (a variable fixed off the chain, such
as `w` and `v` when an assumption hangs below `z` alone, is not generalized there).
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import conjunct as _conjunct, conjunction as _conjunction, move_to as _move_to
from ._primitive_tags import _ZERO, _PLUS, _TIMES, _POW, _FINITE, _EXP, _LOG, _LT
from ._dag_carrier import _dag_table
from ._dag_distributivity import _dag_distribution
from ._dag_field import _nonzero_product, _zero_product
from ._dag_naturals import _integer
from ._dag_order import _g3, _g4
from ._dag_power_algebra import _exp_integer, _g7, _power_formula
from ._dag_proofs import _DagProofs
from ._dag_sqrt_proofs import _sqrt_square
from termbank import Budget


def _x3_names() -> List[String]:
    return ["annihilate_finite", "sub_self_finite", "mul_inv_finite", "pow_zero_finite", "pow_integer", "pow_add",
            "pow_pow_integer", "finite_product_nonzero", "pow_add_integer_finite", "distrib_finite", "sqrt_sq"]


def _closed(d: _DagSession, proof: DagStep, frames: List[DagFrame]) raises LibError -> DagStep:
    # `export(proof, root)`: discharged out of the frames, innermost first, from the innermost's.
    return d.discharge(_move_to(d, proof, frames[0]), frames)


def _pow_add_finite(d: _DagSession, mut p: _DagProofs) raises LibError -> DagStep:
    # Law 5 (`pow_add_finite`): z^(w + v) = z^w * z^v for finite nonzero z and finite w, v.
    var s = p.s.copy()
    var root = d.base()
    var zero = s.op(_ZERO, [])
    var z = p.fix(d, root, s.scalar, "z")
    var w = p.fix(d, z[0], s.scalar, "w")
    var v = p.fix(d, w[0], s.scalar, "v")
    var zt = z[1]
    var wt = w[1]
    var vt = v[1]
    var atoms: List[DagExpr] = [s.op(_FINITE, [zt]), s.not_(s.eq(zt, zero)), s.op(_FINITE, [wt]), s.op(_FINITE, [vt])]
    var h = p.assume(d, v[0], s.conj(atoms))
    var facts = List[DagStep]()
    for i in range(4):
        facts.append(_conjunct(d, d.hypothesis(h), i, 4))
    var c = h
    var logarithm = _g7(d, p, c, 3, [zt], [facts[0], facts[1]])
    var logz = s.op(_LOG, [zt])
    var fl = d.and_left(logarithm)
    var sum_ = s.op(_PLUS, [wt, vt])
    var fs = p.g2(d, c, 3, [wt, vt], [facts[2], facts[3]])
    var proof = _power_formula(d, p, c, zt, sum_, facts[0], facts[1], fs)
    var distribution = p.g2(d, c, 13, [logz, wt, vt], [fl, facts[2], facts[3]])
    proof = d.eq_trans(proof, p.congr(d, c, _EXP, [distribution]))
    var wl = s.op(_TIMES, [wt, logz])
    var vl = s.op(_TIMES, [vt, logz])
    var fwl = p.g2(d, c, 4, [wt, logz], [facts[2], fl])
    var fvl = p.g2(d, c, 4, [vt, logz], [facts[3], fl])
    proof = d.eq_trans(proof, _g7(d, p, c, 0, [wl, vl], [fwl, fvl]))
    var left = _power_formula(d, p, c, zt, wt, facts[0], facts[1], facts[2])
    var right = _power_formula(d, p, c, zt, vt, facts[0], facts[1], facts[3])
    proof = d.eq_trans(proof, d.eq_sym(p.congr(d, c, _TIMES, [left, right])))
    return _closed(d, proof, [h, v[0], w[0], z[0]])


def _dag_x3_proof(d: _DagSession, mut p: _DagProofs, kind: Int) raises LibError -> DagStep:
    """The power law `kind` at the base frame.

    Args:
        d: The session, with the ACU operators and domain theorems.
        p: The adapter over the scalar profile.
        kind: The law, in `_x3_names`' order.

    Returns:
        Its closed step.

    Raises:
        LibError: `NO_MATCH` for `sqrt_sq` without the rational kind; what the steps raise.
    """
    var s = p.s.copy()
    var root = d.base()
    if kind == 10:
        # The session's own work limit bounds this one.
        var budget = Budget(UInt64.MAX)
        return _sqrt_square(d, p, budget)
    if kind == 9:
        return _dag_distribution(d, p)
    if kind == 8:
        return _integer_power_add(d, p)
    if kind == 5:
        return _pow_add_finite(d, p)
    var zero = s.op(_ZERO, [])
    if kind == 7:
        var a = p.fix(d, root, s.scalar, "x")
        var b = p.fix(d, a[0], s.scalar, "y")
        var at = a[1]
        var bt = b[1]
        var h = p.assume(d, b[0], s.conj([s.op(_FINITE, [at]), s.not_(s.eq(at, zero)), s.op(_FINITE, [bt]),
                                          s.not_(s.eq(bt, zero))]))
        var evidence = d.hypothesis(h)
        var proof = _nonzero_product(d, p, h, at, bt, _conjunct(d, evidence, 0, 4), _conjunct(d, evidence, 1, 4),
                                     _conjunct(d, evidence, 2, 4), _conjunct(d, evidence, 3, 4))
        return _closed(d, proof, [h, b[0], a[0]])
    var z = p.fix(d, root, s.scalar, "z")
    var w = p.fix(d, z[0], s.scalar, "w")
    var v = p.fix(d, w[0], s.scalar, "v")
    var zt = z[1]
    var wt = w[1]
    var vt = v[1]
    var atoms: List[DagExpr] = [s.op(_FINITE, [zt])]
    if kind >= 2:
        atoms.append(s.not_(s.eq(zt, zero)))
    if kind == 4:
        atoms.append(_integer(d, p, wt))
    elif kind >= 5:
        atoms.append(s.op(_FINITE, [wt]))
        atoms.append(_integer(d, p, vt))
    var under = z[0] if kind < 4 else w[0] if kind == 4 else v[0]
    var chain = List[DagFrame]()
    if kind >= 5:
        chain.append(v[0])
    if kind >= 4:
        chain.append(w[0])
    chain.append(z[0])
    var h = p.assume(d, under, s.conj(atoms))
    var facts = List[DagStep]()
    for i in range(len(atoms)):
        facts.append(_conjunct(d, d.hypothesis(h), i, len(atoms)))
    var c = h
    var proof: DagStep
    if kind == 0:
        proof = _zero_product(d, p, c, zt, facts[0])
    elif kind == 1:
        proof = p.g2(d, c, 12, [zt], [facts[0]])
    elif kind == 2:
        proof = d.and_right(p.g2(d, c, 14, [zt], [facts[0], facts[1]]))
    elif kind == 3:
        proof = d.imp_elim(_dag_table(d, p, c, "pow_nonzero_zero", [zt]), d.and_intro(facts[0], facts[1]))
    else:
        var logarithm = _g7(d, p, c, 3, [zt], [facts[0], facts[1]])
        var logz = s.op(_LOG, [zt])
        var fl = d.and_left(logarithm)
        var el = d.and_left(d.and_right(logarithm))
        var integer_real = d.fact(p.profile.name("integer_real"))
        if kind == 4:
            var rw = d.imp_elim(d.use(c, integer_real, [wt]), facts[2])
            var fw = _g3(d, p, c, 0, [wt], [rw])
            proof = _exp_integer(d, p, c, logz, wt, fl, facts[2], fw)
            proof = d.eq_trans(proof, p.congr(d, c, _POW, [el, d.eq_refl(c, wt)]))
        else:
            var rv = d.imp_elim(d.use(c, integer_real, [vt]), facts[3])
            var fv = _g3(d, p, c, 0, [vt], [rv])
            var wl = s.op(_TIMES, [wt, logz])
            var fwl = p.g2(d, c, 4, [wt, logz], [facts[2], fl])
            var base = _power_formula(d, p, c, zt, wt, facts[0], facts[1], facts[2])
            proof = p.congr(d, c, _POW, [base, d.eq_refl(c, vt)])
            proof = d.eq_trans(proof, d.eq_sym(_exp_integer(d, p, c, wl, vt, fwl, facts[3], fv)))
            var product = s.op(_TIMES, [wt, vt])
            var fp = p.g2(d, c, 4, [wt, vt], [facts[2], fv])
            proof = d.eq_trans(proof, d.eq_sym(_power_formula(d, p, c, zt, product, facts[0], facts[1], fp)))
    var frames: List[DagFrame] = [h]
    frames.extend(chain^)
    return _closed(d, proof, frames)


def _integer_power_add(d: _DagSession, mut p: _DagProofs) raises LibError -> DagStep:
    """`_integer_power_add`: z^(m+n) = z^m * z^n for finite z and integers m, n, when z ≠ 0 or both are positive."""
    var s = p.s.copy()
    var root = d.base()
    var z = p.fix(d, root, s.scalar, "z")
    var m = p.fix(d, z[0], s.scalar, "m")
    var n = p.fix(d, m[0], s.scalar, "n")
    var zt = z[1]
    var mt = m[1]
    var nt = n[1]
    var zero = s.op(_ZERO, [])
    var nonzero = s.not_(s.eq(zt, zero))
    var positive = s.conj([s.op(_LT, [zero, mt]), s.op(_LT, [zero, nt])])
    var allowed = s.or_(nonzero, positive)
    var h = p.assume(d, n[0], s.conj([s.op(_FINITE, [zt]), _integer(d, p, mt), _integer(d, p, nt), allowed]))
    var evidence = d.hypothesis(h)
    var fz = _conjunct(d, evidence, 0, 4)
    var im = _conjunct(d, evidence, 1, 4)
    var integer_n = _conjunct(d, evidence, 2, 4)
    var cases = _conjunct(d, evidence, 3, 4)
    var integer_real = d.fact(p.profile.name("integer_real"))
    var rm = d.imp_elim(d.use(h, integer_real, [mt]), im)
    var rn = d.imp_elim(d.use(h, integer_real, [nt]), integer_n)
    var fm = _g3(d, p, h, 0, [mt], [rm])
    var finite_n = _g3(d, p, h, 0, [nt], [rn])
    var sum_ = s.op(_PLUS, [mt, nt])
    var sum_integer = d.imp_elim(d.use(h, d.fact(p.profile.name("integer_add")), [mt, nt]), d.and_intro(im, integer_n))
    var a = p.assume(d, h, nonzero)
    var law = _move_to(d, _pow_add_finite(d, p), a)
    for term in [zt, mt, nt]:
        law = d.forall_elim(law, term)
    var nonzero_proof = d.eq_sym(d.imp_elim(law, _conjunction(d, a, [fz, d.hypothesis(a), fm, finite_n])))
    var nonzero_branch = d.imp_intro(a, nonzero_proof)
    var b = p.assume(d, h, positive)
    var bounds = d.hypothesis(b)
    var zzero = s.eq(zt, zero)
    var hz = p.assume(d, b, zzero)
    var hn = p.assume(d, b, nonzero)
    var positive_nonzero = d.imp_elim(nonzero_branch, d.hypothesis(hn))
    var rz = _g3(d, p, hz, 1, [], [])
    var shifted = d.imp_elim(_g4(d, p, hz, 3, [zero, nt, mt], [rz, rn, rm]), d.and_right(bounds))
    var transitive = p.clause(d, hz, "G5", 5, 6, [zero, mt, sum_])
    var sum_positive = d.imp_elim(d.imp_elim(transitive, d.and_left(bounds)), shifted)
    var powers = List[DagStep]()
    var integers: List[DagStep] = [im, integer_n, sum_integer]
    var positives: List[DagStep] = [d.and_left(bounds), d.and_right(bounds), sum_positive]
    var exponents: List[DagExpr] = [mt, nt, sum_]
    for i in range(3):
        var rewrite = p.congr(d, hz, _POW, [d.hypothesis(hz), d.eq_refl(hz, exponents[i])])
        var table = d.imp_elim(_dag_table(d, p, hz, "pow_zero_pos", [exponents[i]]),
                               d.and_intro(integers[i], positives[i]))
        powers.append(d.eq_trans(rewrite, table))
    var product = p.congr(d, hz, _TIMES, [powers[0], powers[1]])
    product = d.eq_trans(product, _zero_product(d, p, hz, zero, p.g2(d, hz, 0, [], [])))
    var positive_zero = d.eq_trans(product, d.eq_sym(powers[2]))
    var em = d.use(b, d.fact(p.profile.name("excluded_middle")), [zzero])
    var positive_proof = d.or_elim(em, d.imp_intro(hz, positive_zero), d.imp_intro(hn, positive_nonzero))
    var proof = d.or_elim(cases, nonzero_branch, d.imp_intro(b, positive_proof))
    return _closed(d, proof, [h, n[0], m[0], z[0]])
