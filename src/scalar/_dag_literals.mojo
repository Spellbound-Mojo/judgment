"""The rational binding's literal laws over a proof-DAG session and their generated targets.
session-side schema.

Generalizing is `discharge` over the frames the recipe opened, innermost first; weakening is `_move_to`.
"""
from judgment_core import LiteralOp
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import conjunction as _conjunction, move_to as _move_to
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _INV, _POW, _REAL, _FINITE, _LT, _LE
from ._dag_carrier import _dag_table
from ._dag_domains import _dag_domain_proof
from ._dag_field import _factor_nonzero, _product_one_inverse
from ._dag_integers import _integer_intro, _integer_real, _positive_integer_nat
from ._dag_naturals import _induct, _integer, _nat, _nat_bounds, _nat_real, _nat_step, _nat_zero
from ._dag_order import _g3, _g4, _le_split
from ._dag_proofs import _DagProofs


def _pow_succ(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, n: DagExpr, fx: DagStep, nx: DagStep,
              integer: DagStep, real_n: DagStep, nonnegative: DagStep) raises LibError -> DagStep:
    """Extend G6a's positive recurrence to the zero exponent (literal law P2)."""
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var positive = p.assume(d, frame, s.op(_LT, [zero, n]))
    var left = d.imp_elim(_dag_table(d, p, positive, "pow_finite_succ", [x, n]),
                          _conjunction(d, positive, [fx, nx, integer, d.hypothesis(positive)]))
    var hzero = p.assume(d, frame, s.eq(zero, n))
    var nzero = d.eq_sym(d.hypothesis(hzero))
    var shift = p.congr(d, hzero, _PLUS, [nzero, d.eq_refl(hzero, one)])
    var lhs = p.congr(d, hzero, _POW, [d.eq_refl(hzero, x), shift])
    var guards = d.and_intro(fx, nx)
    lhs = d.eq_trans(lhs, d.imp_elim(_dag_table(d, p, hzero, "pow_finite_one", [x]), guards))
    var power_zero = p.congr(d, hzero, _POW, [d.eq_refl(hzero, x), nzero])
    power_zero = d.eq_trans(power_zero, d.imp_elim(_dag_table(d, p, hzero, "pow_nonzero_zero", [x]), guards))
    var rhs = p.congr(d, hzero, _TIMES, [d.eq_refl(hzero, x), power_zero])
    var right = d.eq_trans(lhs, d.eq_sym(rhs))
    var rz = _g3(d, p, frame, 1, [], [])
    return d.or_elim(_le_split(d, p, frame, zero, n, rz, real_n, nonnegative), d.imp_intro(positive, left),
                     d.imp_intro(hzero, right))


def _pow_negative(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, n: DagExpr, fx: DagStep,
                  nx: DagStep, integer: DagStep, real_n: DagStep, positive: DagStep) raises LibError -> DagStep:
    """P4: induction proves powers of reciprocal bases are reciprocal powers."""
    var s = p.s.copy()
    var one = s.op(_ONE, [])
    var ix = s.op(_INV, [x])
    var inverse = p.g2(d, frame, 14, [x], [fx, nx])
    var fi = d.and_left(inverse)
    var cancels = d.and_right(inverse)
    var ni = _factor_nonzero(d, p, frame, ix, x, fx, cancels)
    var fo = p.g2(d, frame, 1, [], [])
    var power_zero = d.imp_elim(_dag_table(d, p, frame, "pow_nonzero_zero", [x]), d.and_intro(fx, nx))
    var inverse_zero = d.imp_elim(_dag_table(d, p, frame, "pow_nonzero_zero", [ix]), d.and_intro(fi, ni))
    var finite = s.op(_FINITE, [])
    var fbase = d.eq_subst(finite, d.eq_sym(power_zero), fo)
    var fibase = d.eq_subst(finite, d.eq_sym(inverse_zero), fo)
    var base_product = p.congr(d, frame, _TIMES, [power_zero, inverse_zero])
    var base = _conjunction(d, frame, [_nat_zero(d, p, frame), fbase, fibase, base_product])
    var v = p.fix(d, frame, s.scalar, "n")
    var vt = v[1]
    var xp = s.op(_POW, [x, vt])
    var ip = s.op(_POW, [ix, vt])
    var body = _reciprocal_powers(d, p, x, ix, vt)
    var predicate = dag_lambda(vt, body)
    var h = p.assume(d, v[0], body)
    var ih = d.hypothesis(h)
    var natural = d.and_left(ih)
    var fxp = d.and_left(d.and_right(ih))
    var fip = d.and_left(d.and_right(d.and_right(ih)))
    var product = d.and_right(d.and_right(d.and_right(ih)))
    var iv = _integer_intro(d, p, vt, natural, True)
    var rv = _nat_real(d, p, h, vt, natural)
    var nonnegative = d.and_left(_nat_bounds(d, p, h, vt, natural))
    var recurrence = _pow_succ(d, p, h, x, vt, fx, nx, iv, rv, nonnegative)
    var inverse_recurrence = _pow_succ(d, p, h, ix, vt, fi, ni, iv, rv, nonnegative)
    var fs = d.eq_subst(finite, d.eq_sym(recurrence), p.g2(d, h, 4, [x, xp], [fx, fxp]))
    var fis = d.eq_subst(finite, d.eq_sym(inverse_recurrence), p.g2(d, h, 4, [ix, ip], [fi, fip]))
    var successor_product = p.congr(d, h, _TIMES, [recurrence, inverse_recurrence])
    successor_product = d.eq_trans(successor_product, p.congr(d, h, _TIMES, [cancels, product]))
    var step = _conjunction(d, h, [_nat_step(d, p, h, vt, natural), fs, fis, successor_product])
    step = d.forall_intro(v[0], d.imp_intro(h, step))
    var nn = _positive_integer_nat(d, p, frame, n, integer, real_n, positive)
    var result = d.and_right(_induct(d, p, frame, n, nn, predicate, base, step, _reciprocal_powers(d, p, x, ix, n)))
    var xpn = s.op(_POW, [x, n])
    var ipn = s.op(_POW, [ix, n])
    var inversion = _product_one_inverse(d, p, frame, xpn, ipn, d.and_left(result), d.and_left(d.and_right(result)),
                                         d.and_right(d.and_right(result)))
    var negative = d.imp_elim(_dag_table(d, p, frame, "pow_finite_neg", [x, n]),
                              _conjunction(d, frame, [fx, nx, integer, positive]))
    return d.eq_trans(negative, d.eq_sym(inversion))


def _reciprocal_powers(d: _DagSession, p: _DagProofs, x: DagExpr, ix: DagExpr, t: DagExpr) raises LibError -> DagExpr:
    # P4's induction body at t: nat0 t ∧ finite (x^t) ∧ finite (ix^t) ∧ x^t * ix^t = 1.
    var s = p.s.copy()
    var xp = s.op(_POW, [x, t])
    var ip = s.op(_POW, [ix, t])
    return s.conj([_nat(d, p, t), s.op(_FINITE, [xp]), s.op(_FINITE, [ip]),
                   s.eq(s.op(_TIMES, [xp, ip]), s.op(_ONE, []))])


def _dag_literal_proof(d: _DagSession, mut p: _DagProofs, code: Int) raises LibError -> DagStep:
    """The rational binding's literal law `code` (R1–R7, O1–O7, F1–F2, E1–E4, P1–P4) at the base
    frame, before conversion to its schema target.

    Args:
        d: The session, with the scalar domain definitions.
        p: The adapter over a profile with them.
        code: The law, 0–23 in `LiteralLaw` code order.

    Returns:
        Its closed step.

    Raises:
        LibError: What the steps raise.
    """
    var s = p.s.copy()
    var root = d.base()
    var zero = s.op(_ZERO, [])
    if code == 0 or code == 1:
        return _g3(d, p, root, code + 1, [], [])
    if code == 12:
        return _g4(d, p, root, 5, [], [])
    if code == 16:
        return _integer_intro(d, p, zero, _nat_zero(d, p, root), True)
    if code >= 17 and code <= 19:
        var kinds = [5, 7, 2]
        return _dag_domain_proof(d, p, kinds[code - 17])
    var counts = [0, 0, 2, 2, 1, 1, 3, 1, 3, 2, 3, 2, 0, 2, 1, 1, 0, 1, 1, 1, 1, 2, 1, 2]
    var frame = root
    var frames = List[DagFrame]()
    var terms = List[DagExpr]()
    for i in range(counts[code]):
        var fixed = p.fix(d, frame, s.scalar, String("x", i))
        frame = fixed[0]
        frames.append(frame)
        terms.append(fixed[1])
    var reals = List[DagStep]()
    if code != 22:
        for i in range(1 if code >= 20 else len(terms)):
            var h = p.assume(d, frame, s.op(_REAL, [terms[i]]))
            frame = h
            frames.append(frame)
            reals.append(d.hypothesis(h))
    for i in range(len(reals)):
        reals[i] = _move_to(d, reals[i], frame)
    var proof: DagStep
    if code >= 2 and code <= 4:
        proof = _g3(d, p, frame, code + 1, terms, reals)
    elif code == 5 or code == 6:
        var finite = List[DagStep]()
        for i in range(len(terms)):
            finite.append(_g3(d, p, frame, 0, [terms[i]], [reals[i]]))
        proof = p.g2(d, frame, 12 if code == 5 else 13, terms, finite)
    elif code >= 7 and code <= 13:
        proof = _g4(d, p, frame, code - 7, terms, reals)
    elif code == 14 or code == 15 or code == 20:
        var h = p.assume(d, frame, s.not_(s.eq(terms[0], zero)))
        var nonzero = d.hypothesis(h)
        if code == 14:
            proof = _g3(d, p, h, 6, terms, [reals[0], nonzero])
        else:
            var finite = _g3(d, p, h, 0, terms, reals)
            if code == 15:
                proof = d.and_right(p.g2(d, h, 14, terms, [finite, nonzero]))
            else:
                proof = d.imp_elim(_dag_table(d, p, h, "pow_nonzero_zero", terms), d.and_intro(finite, nonzero))
        frame = h
        frames.append(frame)
    elif code == 22:
        var h = p.assume(d, frame, _integer(d, p, terms[0]))
        var positive = p.assume(d, h, s.op(_LT, [zero, terms[0]]))
        proof = d.imp_elim(_dag_table(d, p, positive, "pow_zero_pos", terms),
                           d.and_intro(d.hypothesis(h, positive), d.hypothesis(positive)))
        frame = positive
        frames.append(h)
        frames.append(positive)
    else:
        var x = terms[0]
        var n = terms[1]
        var h = p.assume(d, frame, _integer(d, p, n))
        var nz = p.assume(d, h, s.not_(s.eq(x, zero)))
        var sign = p.assume(d, nz, s.op(_LE if code == 21 else _LT, [zero, n]))
        var integer = d.hypothesis(h, sign)
        var nonzero = d.hypothesis(nz, sign)
        var finite = _g3(d, p, sign, 0, [x], [_move_to(d, reals[0], sign)])
        var real_n = _integer_real(d, p, sign, n, integer)
        if code == 21:
            proof = _pow_succ(d, p, sign, x, n, finite, nonzero, integer, real_n, d.hypothesis(sign))
        else:
            proof = _pow_negative(d, p, sign, x, n, finite, nonzero, integer, real_n, d.hypothesis(sign))
        frame = sign
        frames.append(h)
        frames.append(nz)
        frames.append(sign)
    var innermost_first = List[DagFrame]()
    for i in range(len(frames) - 1, -1, -1):
        innermost_first.append(frames[i])
    return d.discharge(_move_to(d, proof, frame), innermost_first)


def _literal_bindings(d: _DagSession, p: _DagProofs) raises LibError -> List[Tuple[LiteralOp, DagExpr]]:
    """`_literal_bindings`: each operation of the rational kind and the role it is bound to, in op-code order 0–9."""
    var operations: List[Tuple[LiteralOp, String]] = [
        (LiteralOp.ZERO, "zero"), (LiteralOp.ONE, "one"), (LiteralOp.ADD, "plus"),
        (LiteralOp.MUL, "times"), (LiteralOp.NEG, "neg"), (LiteralOp.INV, "inv"),
        (LiteralOp.POW, "pow"), (LiteralOp.EXPONENT, "integer"), (LiteralOp.LT, "lt"),
        (LiteralOp.LE, "le"),
    ]
    var bindings = List[Tuple[LiteralOp, DagExpr]]()
    for operation in operations:
        bindings.append((operation[0], d.import_symbol(p.profile.name(operation[1]))))
    return bindings^
