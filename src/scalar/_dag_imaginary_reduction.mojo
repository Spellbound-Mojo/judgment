"""Reduce pairs of imaginary-unit factors using the checked G3 equation, over a proof-DAG session.

A factor's product spine is read with `_dag_recognize` over the profile's primitive operations. An authored term is
canonical for the signature it was authored in, so a factor needs no separate canonicity check; factors are compared
by their workspace nodes, as in `_dag_acu`.
"""
from std.collections import Dict
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from termbank import Budget
from ._dag_classical import _charge
from ._primitive_tags import _ONE, _PLUS, _TIMES, _NEG, _IMAG
from ._dag_catalog import _dag_operation_heads, _dag_recognize
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _Equation, _congr, _equation, _refl, _subst, _sym, _trans
from ._dag_transfer_fraction import _Fraction, _nz_motive
from ._dag_transfer_poly import _Monomial, _Polynomial, _capacity, _normal, _sum
from ._handles import _primitive_names
from ._op_codes import _OpCode, _Operation


def _primitive_heads(d: _DagSession, p: _DagProofs, mut budget: Budget) raises LibError -> Dict[UInt32, _Operation]:
    # The operation table of the X1.1 primitives: each constant's declaration, by its catalog name.
    var operations = Dict[UInt32, String]()
    var names = _primitive_names()
    for i in range(len(names)):
        var r = _dag_recognize(d, p.s.constants[i], Dict[UInt32, _Operation](), None, budget)
        if not r.declaration:
            raise LibError(LibErrorKind.SHAPE, String("the primitive ", names[i], " is not a constant"))
        operations[r.declaration.value()] = names[i]
    return _dag_operation_heads(d, operations, budget)


def _imag_poly(d: _DagSession, p: _DagProofs, c: DagFrame, value: _Polynomial,
               finite_atoms: List[Tuple[DagExpr, DagStep]],
               mut budget: Budget) raises LibError -> Tuple[_Polynomial, _Equation]:
    _charge(budget, len(value.rows))
    var s = p.s.copy()
    var rows = value.rows.copy()
    var equation = _refl(d, c, value.term)
    var one = s.op(_ONE, [])
    var imag = s.op(_IMAG, [])
    var minus = s.op(_NEG, [one])
    var fo = p.g2(d, c, 1, [], [])
    var fm = p.g2(d, c, 5, [one], [fo])
    var square = _equation(d, s.op(_TIMES, [imag, imag]), minus, p.clause(d, c, "G3", 9, 11, []))
    _charge(budget)
    var heads = _primitive_heads(d, p, budget)
    for i in range(len(rows)):
        _charge(budget)
        var parts: List[DagExpr] = [rows[i].factor]
        var operation = _dag_recognize(d, rows[i].factor, heads, None, budget)
        if operation.code == _OpCode.TIMES:
            _capacity(len(operation.arguments), budget)
            parts = operation.arguments.copy()
        var imag_count = 0
        for part in parts:
            _charge(budget)
            if part.node() == imag.node():
                imag_count += 1
        while imag_count >= 2:
            _charge(budget)
            var rest = one
            var fr = fo
            var remaining = List[DagExpr]()
            var removed = 0
            for part in parts:
                _charge(budget)
                if part.node() == imag.node() and removed < 2:
                    removed += 1
                    continue
                var finite: Optional[DagStep] = None
                if part.node() == one.node():
                    finite = fo
                for atom in finite_atoms:
                    _charge(budget)
                    if atom[0].node() == part.node():
                        finite = atom[1]
                        break
                if not finite:
                    raise LibError(LibErrorKind.SHAPE, "unrecognized finite factor in imaginary reduction")
                fr = p.g2(d, c, 4, [rest, part], [fr, finite.value()])
                rest = s.op(_TIMES, [rest, part])
                remaining.append(part)
            var factor = _congr(d, s, c, _TIMES, [square, _refl(d, c, rest)])
            var step = _congr(d, s, c, _TIMES, [_refl(d, c, rows[i].coefficient), factor])
            var others = List[_Monomial]()
            for j in range(len(rows)):
                _charge(budget)
                if j != i:
                    others.append(rows[j])
            var other_sum = _sum(d, p, c, others, budget)
            equation = _trans(d, equation, _congr(d, s, c, _PLUS, [step, _refl(d, c, other_sum.term)]))
            var coefficient = s.op(_TIMES, [rows[i].coefficient, minus])
            var fc = p.g2(d, c, 4, [rows[i].coefficient, minus], [rows[i].coefficient_finite, fm])
            rows[i] = _Monomial(coefficient, rest, fc, fr)
            parts = remaining^
            imag_count -= 2
    var normal = _normal(d, p, c, rows^, budget)
    return (normal[0].copy(), _trans(d, equation, normal[1]))


def _imag_fraction(d: _DagSession, mut p: _DagProofs, c: DagFrame, value: _Fraction,
                   finite_atoms: List[Tuple[DagExpr, DagStep]], mut budget: Budget) raises LibError -> _Fraction:
    var s = p.s.copy()
    var numerator = _imag_poly(d, p, c, value.numerator, finite_atoms, budget)
    var denominator = _imag_poly(d, p, c, value.denominator, finite_atoms, budget)
    var nz = _subst(d, _nz_motive(d, p), denominator[1], value.denominator_nonzero)
    var equation = _congr(d, s, c, _TIMES, [_refl(d, c, value.term), _sym(d, denominator[1])])
    equation = _trans(d, _trans(d, equation, value.equation), numerator[1])
    return _Fraction(value.term, value.finite, numerator[0].copy(), denominator[0].copy(), nz, equation)
