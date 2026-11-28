"""Derived real-order rules over a proof-DAG session.

A biconditional's directions are judgment_shell's `iff_left` and `iff_right`; `_prop_transport` is substitution
under `λP. P`, P fixed at the equation's frame, since the session's `eq_mp` is the sequent rule, which takes no frames.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, iff_left as _iff_left, iff_right as _iff_right
from ._primitive_tags import _PLUS, _LT
from ._dag_proofs import _DagProofs


def _g3(d: _DagSession, p: _DagProofs, frame: DagFrame, index: Int, terms: List[DagExpr],
        facts: List[DagStep]) raises LibError -> DagStep:
    var proof = p.clause(d, frame, "G3", index, 11, terms)
    return d.imp_elim(proof, _conjunction(d, frame, facts)) if len(facts) else proof


def _g4(d: _DagSession, p: _DagProofs, frame: DagFrame, index: Int, terms: List[DagExpr],
        facts: List[DagStep]) raises LibError -> DagStep:
    var proof = p.clause(d, frame, "G4", index, 8, terms)
    return d.imp_elim(proof, _conjunction(d, frame, facts)) if len(facts) else proof


def _prop_transport(d: _DagSession, mut p: _DagProofs, frame: DagFrame, equation: DagStep,
                    proof: DagStep) raises LibError -> DagStep:
    """ψ from φ = ψ and φ, by substitution under λP. P (P fixed at `frame`, on both premises' chain)."""
    var q = p.fix(d, frame, d.prop_type(), "P")[1]
    return d.eq_subst(dag_lambda(q, q), equation, proof)


def _le_intro(d: _DagSession, p: _DagProofs, frame: DagFrame, x: DagExpr, y: DagExpr, rx: DagStep, ry: DagStep,
              disjunction: DagStep) raises LibError -> DagStep:
    return d.imp_elim(_iff_right(d, _g4(d, p, frame, 6, [x, y], [rx, ry])), disjunction)


def _le_split(d: _DagSession, p: _DagProofs, frame: DagFrame, x: DagExpr, y: DagExpr, rx: DagStep, ry: DagStep,
              le: DagStep) raises LibError -> DagStep:
    return d.imp_elim(_iff_left(d, _g4(d, p, frame, 6, [x, y], [rx, ry])), le)


def _le_refl(d: _DagSession, p: _DagProofs, frame: DagFrame, x: DagExpr, rx: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    return _le_intro(d, p, frame, x, x, rx, rx, d.or_right(s.op(_LT, [x, x]), d.eq_refl(frame, x)))


def _le_add(d: _DagSession, p: _DagProofs, frame: DagFrame, x: DagExpr, y: DagExpr, z: DagExpr, rx: DagStep,
            ry: DagStep, rz: DagStep, le: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var xz = s.op(_PLUS, [x, z])
    var yz = s.op(_PLUS, [y, z])
    var rxz = _g3(d, p, frame, 3, [x, z], [rx, rz])
    var ryz = _g3(d, p, frame, 3, [y, z], [ry, rz])
    var hlt = p.assume(d, frame, s.op(_LT, [x, y]))
    var lt = d.imp_elim(_g4(d, p, hlt, 3, [x, y, z], [rx, ry, rz]), d.hypothesis(hlt))
    var left = _le_intro(d, p, hlt, xz, yz, rxz, ryz, d.or_left(lt, s.eq(xz, yz)))
    var heq = p.assume(d, frame, s.eq(x, y))
    var eq = p.congr(d, heq, _PLUS, [d.hypothesis(heq), d.eq_refl(heq, z)])
    var right = _le_intro(d, p, heq, xz, yz, rxz, ryz, d.or_right(s.op(_LT, [xz, yz]), eq))
    return d.or_elim(_le_split(d, p, frame, x, y, rx, ry, le), d.imp_intro(hlt, left), d.imp_intro(heq, right))


def _lt_le_absurd(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, y: DagExpr, rx: DagStep, ry: DagStep,
                  lt: DagStep, reverse: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var irrefl = p.clause(d, frame, "G5", 3, 6, [x])
    var hlt = p.assume(d, frame, s.op(_LT, [y, x]))
    var trans = p.clause(d, hlt, "G5", 5, 6, [x, y, x])
    var cycle = d.imp_elim(d.imp_elim(trans, lt), d.hypothesis(hlt))
    var left = _contradiction_convertible(d, irrefl, cycle)
    var heq = p.assume(d, frame, s.eq(y, x))
    var equality = p.congr(d, heq, _LT, [d.eq_refl(heq, x), d.hypothesis(heq)])
    var right = _contradiction_convertible(d, irrefl, _prop_transport(d, p, heq, equality, lt))
    return d.or_elim(_le_split(d, p, frame, y, x, ry, rx, reverse), d.imp_intro(hlt, left),
                     d.imp_intro(heq, right))


def _lt_le_trans(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, y: DagExpr, z: DagExpr, ry: DagStep,
                 rz: DagStep, lt: DagStep, le: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var hlt = p.assume(d, frame, s.op(_LT, [y, z]))
    var trans = p.clause(d, hlt, "G5", 5, 6, [x, y, z])
    var left = d.imp_elim(d.imp_elim(trans, lt), d.hypothesis(hlt))
    var heq = p.assume(d, frame, s.eq(y, z))
    var equality = p.congr(d, heq, _LT, [d.eq_refl(heq, x), d.hypothesis(heq)])
    var right = _prop_transport(d, p, heq, equality, lt)
    return d.or_elim(_le_split(d, p, frame, y, z, ry, rz, le), d.imp_intro(hlt, left), d.imp_intro(heq, right))
