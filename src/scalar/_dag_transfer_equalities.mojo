"""Equality endpoints retained across literal conversion to `True`, over a proof-DAG session: combinators on
judgment_shell's `_dag_equalities`.

Power and root laws are profile roles (`annihilate_finite`, `finite_product_nonzero`).
"""
from termbank import Budget
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import (
    Equality as DagEquality, apply_equalities, equality as dag_equality, reflexivity, substitute, symmetric, transitive,
)
from ._dag_classical import _charge
from ._primitive_tags import _ZERO, _PLUS, _TIMES
from ._dag_proofs import _DagProofs
from ._dag_x1 import _DagSyntax


comptime _Equation = DagEquality


def _equation(d: _DagSession, left: DagExpr, right: DagExpr, proof: DagStep) raises LibError -> _Equation:
    return dag_equality(d, left, right, proof)


def _refl(d: _DagSession, c: DagFrame, x: DagExpr) raises LibError -> _Equation:
    return reflexivity(d, c, x)


def _sym(d: _DagSession, q: _Equation) raises LibError -> _Equation:
    return symmetric(d, q)


def _trans(d: _DagSession, a: _Equation, b: _Equation) raises LibError -> _Equation:
    return transitive(d, a, b)


def _congr(d: _DagSession, s: _DagSyntax, c: DagFrame, op: Int,
           equations: List[_Equation]) raises LibError -> _Equation:
    if len(equations) > 2:
        raise LibError(LibErrorKind.LIMIT, "transfer congruence arity exceeds two")
    # This adapter has fixed arity; variable-size traversals share caller budgets.
    var budget = Budget(UInt64.MAX)
    return apply_equalities(d, c, reflexivity(d, c, s.op(op, [])), equations, budget)


def _distribution(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr, z: DagExpr, fx: DagStep,
                  fy: DagStep, fz: DagStep, mut budget: Budget) raises LibError -> _Equation:
    _charge(budget)
    var s = p.s.copy()
    var left = s.op(_TIMES, [x, s.op(_PLUS, [y, z])])
    var right = s.op(_PLUS, [s.op(_TIMES, [x, y]), s.op(_TIMES, [x, z])])
    return _equation(d, left, right, p.g2(d, c, 13, [x, y, z], [fx, fy, fz]))


def _zero_product(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, fx: DagStep,
                  mut budget: Budget) raises LibError -> _Equation:
    _charge(budget)
    var s = p.s.copy()
    var proof = d.imp_elim(d.use(c, d.fact(p.profile.name("annihilate_finite")), [x]), fx)
    var zero = s.op(_ZERO, [])
    return _equation(d, s.op(_TIMES, [x, zero]), zero, proof)


def _nonzero_product(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr, fx: DagStep, nx: DagStep,
                     fy: DagStep, ny: DagStep, mut budget: Budget) raises LibError -> DagStep:
    _charge(budget)
    var law = d.use(c, d.fact(p.profile.name("finite_product_nonzero")), [x, y])
    return d.imp_elim(law, d.and_intro(fx, d.and_intro(nx, d.and_intro(fy, ny))))


def _subst(d: _DagSession, motive: DagExpr, equation: _Equation, fact: DagStep) raises LibError -> DagStep:
    return substitute(d, motive, equation, fact)
