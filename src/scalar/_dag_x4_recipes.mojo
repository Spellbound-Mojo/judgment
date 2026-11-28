"""Closed elementary definition and G7 consequence proofs over a proof-DAG session: kinds 0–81.

A conditional's operands are read with `dag_view`. Over the fixed `x` of kinds 0–23 the nonfinite branch's direction
is fixed under `x`'s frame; over a ground point (kinds 24–73) it is a bound variable, and no `x` is fixed.
Generalizing is `discharge` over the frames on the proof's chain (a variable fixed off the chain, such as `y` when an
assumption hangs below `x` alone, is not generalized there).
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import contradiction_convertible as _contradiction_convertible, move_to as _move_to, not_intro as _not_intro
from judgment_shell import TermView as DagTermView, view as dag_view
from termbank import Budget
from ._dag_classical import _charge
from ._primitive_tags import _ZERO, _FINITE, _INDET, _CINF
from ._dag_elementary import _elementary_formula, _elementary_nonfinite, _ite, _named
from ._dag_elementary_algebra import _hyperbolic_identity
from ._dag_power_algebra import _exp_zero, _g7
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _Equation, _equation, _trans
from ._elementary_tables import _elementary_rows
from ._handles import _elementary_names


def _x4_names() -> List[String]:
    var result = List[String]()
    for suffix in ["_finite_formula", "_at_indeterminate", "_at_complex_infinity"]:
        for name in _elementary_names():
            result.append(String(name, suffix))
    result.extend(["arccot_at_zero", "arccoth_at_zero", "exp_log", "exp_add", "exp_finite_nonzero", "log_finite",
                   "log_principal_strip", "exp_at_zero", "cosh_sq_sub_sinh_sq", "sin_sq_add_cos_sq"])
    return result^


def _ite_arguments(d: _DagSession, conditional: DagExpr, mut budget: Budget) raises LibError -> List[DagExpr]:
    # The condition and the two branches.
    var v = dag_view(d, conditional, budget)
    if v.kind() != DagTermView.APPLY or len(v.apply()[1]) != 3:
        raise LibError(LibErrorKind.SHAPE, "the term is not a conditional")
    return v.apply()[1].copy()


def _conditional(d: _DagSession, p: _DagProofs, c: DagFrame, conditional: DagExpr, positive: Bool, evidence: DagStep,
                 mut budget: Budget) raises LibError -> _Equation:
    var s = p.s.copy()
    var args = _ite_arguments(d, conditional, budget)
    var condition = args[0]
    var yes = args[1]
    var no = args[2]
    _charge(budget)
    var law = d.fact(p.profile.name("ite_true" if positive else "ite_false"))
    var proof = d.imp_elim(d.use(c, law, [condition, yes, no], [s.scalar]), evidence)
    return _equation(d, conditional, yes if positive else no, proof)


def _not_symmetric(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr,
                   neq: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var h = p.assume(d, c, s.eq(y, x))
    var falsehood = _contradiction_convertible(d, neq, d.eq_sym(d.hypothesis(h)))
    return _not_intro(d, h, falsehood)


def _dag_x4_proof(d: _DagSession, mut p: _DagProofs, kind: Int, mut budget: Budget) raises LibError -> DagStep:
    """The law of `_x4_names`' position `kind`, closed at the base frame."""
    _charge(budget)
    var s = p.s.copy()
    var profile = p.profile.copy()
    var root = d.base()
    if kind >= 80:
        return _hyperbolic_identity(d, p, budget, kind == 81)
    if kind == 79:
        return _exp_zero(d, p, root)
    if kind >= 74:
        var x = p.fix(d, root, s.scalar, "x")
        var xt = x[1]
        var y = p.fix(d, x[0], s.scalar, "y")
        var yt = y[1]
        var guard = s.op(_FINITE, [xt])
        if kind == 75:
            guard = s.conj([guard, s.op(_FINITE, [yt])])
        elif kind != 76:
            guard = s.conj([guard, s.not_(s.eq(xt, s.op(_ZERO, [])))])
        var h = p.assume(d, y[0] if kind == 75 else x[0], guard)
        var evidence = d.hypothesis(h)
        var proof: DagStep
        if kind == 76:
            proof = _g7(d, p, h, 1, [xt], [evidence])
        elif kind == 75:
            proof = _g7(d, p, h, 0, [xt, yt], [d.and_left(evidence), d.and_right(evidence)])
        else:
            proof = _g7(d, p, h, 3, [xt], [d.and_left(evidence), d.and_right(evidence)])
            if kind == 74:
                proof = d.and_left(d.and_right(proof))
            elif kind == 77:
                proof = d.and_left(proof)
            else:
                proof = d.and_right(d.and_right(proof))
        var frames: List[DagFrame] = [h, y[0], x[0]] if kind == 75 else [h, x[0]]
        return d.discharge(_move_to(d, proof, h), frames)
    var names = _elementary_names()
    var function = kind % 24 if kind < 72 else 15 if kind == 72 else 21
    var x: Optional[Tuple[DagFrame, DagExpr]] = None
    var xt: DagExpr
    var context = root
    if kind < 24:
        x = p.fix(d, root, s.scalar, "x")
        xt = x.value()[1]
        context = x.value()[0]
    else:
        xt = s.op(_INDET if kind < 48 else _CINF if kind < 72 else _ZERO, [])
    var formula = _elementary_formula(d, profile, s, function, xt)
    var direction_frame: Optional[DagFrame] = None
    if kind < 24:
        direction_frame = context
    var nonfinite = _elementary_nonfinite(d, p, profile, xt, _elementary_rows()[function], direction_frame)
    var body = _ite(d, profile, s, s.op(_FINITE, [xt]), formula, nonfinite)
    var result: _Equation
    var h: Optional[DagFrame] = None
    if kind < 24:
        h = p.assume(d, context, s.op(_FINITE, [xt]))
        result = _conditional(d, p, h.value(), body, True, d.hypothesis(h.value()), budget)
    elif kind < 72:
        var exceptions = p.clause(d, context, "G1", 1, 5, [])
        var not_finite = d.and_left(exceptions) if kind < 48 else d.and_left(d.and_right(exceptions))
        result = _conditional(d, p, context, body, False, not_finite, budget)
        if kind < 48:
            result = _trans(d, result, _conditional(d, p, context, result.right, True, d.eq_refl(context, xt), budget))
        else:
            var unequal = d.and_right(d.and_right(exceptions))
            unequal = _not_symmetric(d, p, context, s.op(_INDET, []), xt, unequal)
            result = _trans(d, result, _conditional(d, p, context, result.right, False, unequal, budget))
            result = _trans(d, result, _conditional(d, p, context, result.right, True, d.eq_refl(context, xt), budget))
    else:
        var finite_zero = p.clause(d, context, "G2", 0, 15, [])
        result = _conditional(d, p, context, body, True, finite_zero, budget)
        result = _trans(d, result, _conditional(d, p, context, result.right, True, d.eq_refl(context, xt), budget))
    var definition = d.import_symbol(profile.name(names[function]))
    var target = s.eq(_named(d, profile, names[function], [xt]), result.right)
    var proof = d.convert(result.proof, target, [definition])
    if kind < 24:
        return d.discharge(_move_to(d, proof, h.value()), [h.value(), x.value()[0]])
    return proof
