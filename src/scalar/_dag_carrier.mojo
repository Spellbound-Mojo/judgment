"""The carrier's closed derivations over a proof-DAG session.

The V12 acceptance examples (1/0, 0/0, 0·∞, finite cancellation, ∞ − ∞, and cancellation failing at ∞) and the
lemmas they share. The conditional's branch law is judgment_shell's `conditional_branch_fast` at the carrier.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import conditional_branch_fast as _conditional_branch, conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, not_intro as _not_intro
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _FINITE, _INDET, _DINF, _LT
from ._generated_dag_tables import _dag_g6a_names
from ._dag_proofs import _DagProofs


def _dag_table(d: _DagSession, p: _DagProofs, frame: DagFrame, name: String,
               terms: List[DagExpr]) raises LibError -> DagStep:
    """The G6a clause of that name, at the terms."""
    var names = _dag_g6a_names()
    for i in range(len(names)):
        if names[i] == name:
            return p.clause(d, frame, "G6a", i, len(names), terms)
    raise LibError(LibErrorKind.NO_MATCH, String("unknown G6a clause: ", name))


def _dag_one_nonzero(d: _DagSession, p: _DagProofs, frame: DagFrame) raises LibError -> DagStep:
    """Prove ¬(1 = 0)."""
    var s = p.s.copy()
    var assumed = p.assume(d, frame, s.eq(s.op(_ONE, []), s.op(_ZERO, [])))
    var unequal = p.clause(d, assumed, "G2", 2, 15, [])
    var absurd = _contradiction_convertible(d, unequal, d.eq_sym(d.hypothesis(assumed)))
    return _not_intro(d, assumed, absurd)


def _dag_negative_one_nonzero(d: _DagSession, p: _DagProofs, frame: DagFrame) raises LibError -> DagStep:
    """Prove ¬(−1 = 0)."""
    var s = p.s.copy()
    var one = s.op(_ONE, [])
    var assumed = p.assume(d, frame, s.eq(s.op(_NEG, [one]), s.op(_ZERO, [])))
    var c = assumed
    var fone = p.clause(d, c, "G2", 1, 15, [])
    var inverse = d.imp_elim(p.clause(d, c, "G2", 12, 15, [one]), fone)
    var unit = d.imp_elim(p.clause(d, c, "G2", 8, 15, [one]), fone)
    var substitution = d.congruence(d.eq_refl(c, s.op(_PLUS, [])), [d.eq_refl(c, one), d.hypothesis(c)])
    var zero_one = d.eq_trans(d.eq_trans(d.eq_sym(inverse), substitution), unit)
    var unequal = p.clause(d, c, "G2", 2, 15, [])
    return _not_intro(d, assumed, _contradiction_convertible(d, unequal, zero_one))


def _dag_opposite_directions(d: _DagSession, mut p: _DagProofs, frame: DagFrame) raises LibError -> DagStep:
    """Prove ¬(dinf(1) = dinf(−1))."""
    var s = p.s.copy()
    var positive = s.op(_DINF, [s.op(_ONE, [])])
    var negative = s.op(_DINF, [s.op(_NEG, [s.op(_ONE, [])])])
    var assumed = p.assume(d, frame, s.eq(positive, negative))
    var ordered = p.clause(d, assumed, "G5", 2, 6, [])
    var z = p.fresh(d, "z", s.scalar)
    var motive = dag_lambda(z, s.op(_LT, [z, positive]))
    var self_lt = d.eq_subst(motive, d.eq_sym(d.hypothesis(assumed)), ordered)
    var irrefl = p.clause(d, assumed, "G5", 3, 6, [positive])
    return _not_intro(d, assumed, _contradiction_convertible(d, irrefl, self_lt))


def _dag_carrier_proof(d: _DagSession, mut p: _DagProofs, kind: Int) raises LibError -> DagStep:
    """Kinds 0–5 prove 1/0, 0/0, 0·∞, finite cancellation, ∞ − ∞, and that cancellation fails at ∞.

    Args:
        d: The session, with the scalar foundation.
        p: The adapter over the scalar profile.
        kind: The example.

    Returns:
        Its step at the base frame.

    Raises:
        LibError: `SHAPE` for an unknown kind; what the steps raise.
    """
    var s = p.s.copy()
    var root = d.base()
    if kind == 3:
        return p.clause(d, root, "G2", 12, 15, [])
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var positive = s.op(_DINF, [one])
    var fone = p.clause(d, root, "G2", 1, 15, [])
    var none = _dag_one_nonzero(d, p, root)
    if kind == 2:
        return d.imp_elim(_dag_table(d, p, root, "times_zero_directed", [one]), d.and_intro(fone, none))
    if kind == 0 or kind == 1:
        var numerator = one if kind == 0 else zero
        var inverse = _dag_table(d, p, root, "inv_zero", [])
        var step = d.congruence(d.eq_refl(root, s.op(_TIMES, [])), [d.eq_refl(root, numerator), inverse])
        var result: DagStep
        if kind == 0:
            result = d.imp_elim(_dag_table(d, p, root, "times_nonzero_cinf", [one]), d.and_intro(fone, none))
        else:
            result = _dag_table(d, p, root, "times_zero_cinf", [])
        return d.eq_trans(step, result)
    if kind != 4 and kind != 5:
        raise LibError(LibErrorKind.SHAPE, "unknown carrier recipe")
    var neg_one = s.op(_NEG, [one])
    var fneg = d.imp_elim(p.clause(d, root, "G2", 5, 15, [one]), fone)
    var nneg = _dag_negative_one_nonzero(d, p, root)
    var neg_inf = _dag_table(d, p, root, "neg", [positive])
    var multiply = _dag_table(d, p, root, "times_nonzero_directed", [neg_one, one])
    multiply = d.imp_elim(multiply, _conjunction(d, root, [fneg, nneg, fone, none]))
    var unit = d.imp_elim(p.clause(d, root, "G2", 11, 15, [neg_one]), fneg)
    var direction = d.congruence(d.eq_refl(root, s.op(_DINF, [])), [unit])
    neg_inf = d.eq_trans(d.eq_trans(neg_inf, multiply), direction)
    var difference = d.congruence(d.eq_refl(root, s.op(_PLUS, [])), [d.eq_refl(root, positive), neg_inf])
    var sum_ = _dag_table(d, p, root, "plus_directed_directed", [one, neg_one])
    sum_ = d.imp_elim(sum_, _conjunction(d, root, [fone, none, fneg, nneg]))
    var condition = s.eq(positive, s.op(_DINF, [neg_one]))
    var ite = d.import_symbol(p.profile.name("ite"), [s.scalar])
    var choice = d.fact(p.profile.name("choice"))
    var conditional = _conditional_branch(d, root, ite, choice, s.scalar, False)
    for term in [condition, positive, s.op(_INDET, [])]:
        conditional = d.forall_elim(conditional, term)
    conditional = d.imp_elim(conditional, _dag_opposite_directions(d, p, root))
    var result = d.eq_trans(d.eq_trans(difference, sum_), conditional)
    if kind == 4:
        return result
    var expression = s.op(_PLUS, [positive, s.op(_NEG, [positive])])
    var assumed = p.assume(d, root, s.eq(expression, zero))
    var indet_zero = d.eq_trans(d.eq_sym(result), d.hypothesis(assumed))
    var fzero = p.clause(d, assumed, "G2", 0, 15, [])
    var finite_indet = d.eq_subst(s.op(_FINITE, []), d.eq_sym(indet_zero), fzero)
    var exceptional = p.clause(d, assumed, "G1", 1, 5, [])
    var absurd = _contradiction_convertible(d, d.and_left(exceptional), finite_indet)
    return _not_intro(d, assumed, absurd)
