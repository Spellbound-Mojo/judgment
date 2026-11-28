"""Induction over the impredicative natural-number type `nat0` in a proof-DAG session.

`_induct` unfolds `nat0 x` to Definition O-2's body at `x`, `∀P. P 0 → (∀y. P y → P (y + 1)) → P x`, authored
β-reduced (the session's `forall_elim` takes an authored universal) with its binders fixed locals (the variables a
body over fixed locals binds). Generalizing is `discharge` over the frames between the step's and the context.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, arrow as dag_arrow, lambda_ as dag_lambda,
)
from judgment_shell import contradiction_convertible as _contradiction_convertible, move_to as _move_to
from ._primitive_tags import _ZERO, _ONE, _PLUS, _NEG, _REAL, _LE
from ._dag_order import _g3, _g4, _le_refl, _le_add, _le_intro, _lt_le_trans
from ._dag_proofs import _DagProofs


def _nat(d: _DagSession, p: _DagProofs, x: DagExpr) raises LibError -> DagExpr:
    return d.import_symbol(p.profile.name("nat0"))(x)


def _integer(d: _DagSession, p: _DagProofs, x: DagExpr) raises LibError -> DagExpr:
    return d.import_symbol(p.profile.name("integer"))(x)


def _nat_body(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr) raises LibError -> DagExpr:
    # Definition O-2's body at x: ∀P. P 0 → (∀y. P y → P (y + 1)) → P x, its binders fixed in a chain under the
    # frame, which must be on x's (a binder's local and the body's locals lie on one chain).
    var s = p.s.copy()
    var fixed = p.fix(d, frame, dag_arrow(s.scalar, d.prop_type()), "P")
    var predicate = fixed[1]
    var y = p.fix(d, fixed[0], s.scalar, "y")[1]
    var step = s.quantify(True, [y], s.imp(predicate(y), predicate(s.op(_PLUS, [y, s.op(_ONE, [])]))))
    var induction = s.imp(predicate(s.op(_ZERO, [])), s.imp(step, predicate(x)))
    return s.quantify(True, [predicate], induction)


def _induct(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, natural: DagStep, predicate: DagExpr,
            base: DagStep, step: DagStep, instance: Optional[DagExpr] = None) raises LibError -> DagStep:
    # `frame`: one on which x, the predicate and the premises all lie. For a λ predicate, `instance` is its body at x:
    # the conclusion `(λn. body) x` is restated β-reduced.
    var nat0 = d.import_symbol(p.profile.name("nat0"))
    var proof = d.convert(natural, _nat_body(d, p, frame, x), [nat0])
    var result = d.imp_elim(d.imp_elim(d.forall_elim(proof, predicate), base), step)
    if instance:
        result = d.convert(result, instance.value())
    return result


def _nat_zero(d: _DagSession, mut p: _DagProofs, frame: DagFrame) raises LibError -> DagStep:
    return _nat_step(d, p, frame, None, None)


def _nat_step(d: _DagSession, mut p: _DagProofs, frame: DagFrame, value: Optional[DagExpr],
              natural: Optional[DagStep]) raises LibError -> DagStep:
    var s = p.s.copy()
    var predicate = p.fix(d, frame, dag_arrow(s.scalar, d.prop_type()), "P")
    var pt = predicate[1]
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var base = p.assume(d, predicate[0], pt(zero))
    var y = p.fix(d, base, s.scalar, "y")
    var yt = y[1]
    var all_ = s.quantify(True, [yt], s.imp(pt(yt), pt(s.op(_PLUS, [yt, one]))))
    var step = p.assume(d, base, all_)
    var proof = d.hypothesis(base, step)
    var result = zero
    if value:
        var induction = _induct(d, p, step, value.value(), natural.value(), pt, proof, d.hypothesis(step))
        proof = d.imp_elim(d.forall_elim(d.hypothesis(step), value.value()), induction)
        result = s.op(_PLUS, [value.value(), one])
    proof = d.imp_intro(step, _move_to(d, proof, step))
    proof = d.forall_intro(predicate[0], d.imp_intro(base, proof))
    return d.convert(proof, _nat(d, p, result), [d.import_symbol(p.profile.name("nat0"))])


def _nat_real(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr,
              natural: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var y = p.fix(d, frame, s.scalar, "n")
    var yt = y[1]
    var h = p.assume(d, y[0], s.op(_REAL, [yt]))
    var one = s.op(_ONE, [])
    var real_one = p.clause(d, h, "G3", 2, 11, [])
    var step = p.clause(d, h, "G3", 3, 11, [yt, one])
    step = d.imp_elim(step, d.and_intro(d.hypothesis(h), real_one))
    step = d.discharge(step, [h, y[0]])
    var base = p.clause(d, frame, "G3", 1, 11, [])
    return _induct(d, p, frame, x, natural, s.op(_REAL, []), base, step)


def _nat_bounds(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr,
                natural: DagStep) raises LibError -> DagStep:
    """Both nonnegativity and the gap between zero and one, by induction."""
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var rz = _g3(d, p, frame, 1, [], [])
    var ro = _g3(d, p, frame, 2, [], [])
    var base = d.and_intro(rz, d.and_intro(_le_refl(d, p, frame, zero, rz),
                                           d.or_left(d.eq_refl(frame, zero), s.op(_LE, [one, zero]))))
    var n = p.fix(d, frame, s.scalar, "n")
    var nt = n[1]
    var body = s.conj([s.op(_REAL, [nt]), s.op(_LE, [zero, nt]), s.or_(s.eq(nt, zero), s.op(_LE, [one, nt]))])
    var predicate = dag_lambda(nt, body)
    var h = p.assume(d, n[0], body)
    var ih = d.hypothesis(h)
    var rn = d.and_left(ih)
    var nonnegative = d.and_left(d.and_right(ih))
    var successor = s.op(_PLUS, [nt, one])
    var rs = _g3(d, p, h, 3, [nt, one], [rn, ro])
    var ge_one = _le_add(d, p, h, zero, nt, one, rz, rn, ro, nonnegative)
    var positive = _lt_le_trans(d, p, h, zero, one, successor, ro, rs, _g4(d, p, h, 5, [], []), ge_one)
    var ge_zero = _le_intro(d, p, h, zero, successor, rz, rs, d.or_left(positive, s.eq(zero, successor)))
    var step = d.and_intro(rs, d.and_intro(ge_zero, d.or_right(s.eq(successor, zero), ge_one)))
    step = d.forall_intro(n[0], d.imp_intro(h, step))
    var instance = s.conj([s.op(_REAL, [x]), s.op(_LE, [zero, x]), s.or_(s.eq(x, zero), s.op(_LE, [one, x]))])
    return d.and_right(_induct(d, p, frame, x, natural, predicate, base, step, instance))


def _nat_pred(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, natural: DagStep,
              nonzero: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var minus_one = s.op(_NEG, [one])
    var n = p.fix(d, frame, s.scalar, "n")
    var nt = n[1]
    var predecessor = s.op(_PLUS, [nt, minus_one])
    var body = s.conj([_nat(d, p, nt), s.or_(s.eq(nt, zero), _nat(d, p, predecessor))])
    var predicate = dag_lambda(nt, body)
    var base = d.and_intro(_nat_zero(d, p, frame), d.or_left(d.eq_refl(frame, zero), _nat(d, p, minus_one)))
    var h = p.assume(d, n[0], body)
    var natural_n = d.and_left(d.hypothesis(h))
    var successor = s.op(_PLUS, [nt, one])
    var natural_s = _nat_step(d, p, h, nt, natural_n)
    var fo = p.g2(d, h, 1, [], [])
    var cancellation = p.g2(d, h, 12, [one], [fo])
    cancellation = p.congr(d, h, _PLUS, [d.eq_refl(h, nt), cancellation])
    var natural_pred = d.eq_subst(d.import_symbol(p.profile.name("nat0")), d.eq_sym(cancellation), natural_n)
    var step = d.and_intro(natural_s, d.or_right(s.eq(successor, zero), natural_pred))
    step = d.forall_intro(n[0], d.imp_intro(h, step))
    var instance = s.conj([_nat(d, p, x), s.or_(s.eq(x, zero), _nat(d, p, s.op(_PLUS, [x, minus_one])))])
    var cases = d.and_right(_induct(d, p, frame, x, natural, predicate, base, step, instance))
    var target = _nat(d, p, s.op(_PLUS, [x, minus_one]))
    var hz = p.assume(d, frame, s.eq(x, zero))
    var left = d.false_elim(_contradiction_convertible(d, nonzero, d.hypothesis(hz)), target)
    var hn = p.assume(d, frame, target)
    return d.or_elim(cases, d.imp_intro(hz, left), d.imp_intro(hn, d.hypothesis(hn)))

