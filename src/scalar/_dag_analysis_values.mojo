"""Exact terms selected by the generated analytic reference corpus."""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession
from termbank import Budget
from ._dag_classical import _charge
from ._dag_analysis_terms import _DagAnalysisTerms
from ._analysis_value_rows import _analysis_value_rows


def _value_component(d: _DagSession, s: _DagAnalysisTerms, bases: List[DagExpr],
        index: Int, numerator: Int, denominator: Int) raises LibError -> DagExpr:
    var zero = s.op(d, "zero", [])
    var one = s.op(d, "one", [])
    if numerator == 0:
        return zero
    var value = bases[index]
    if abs(numerator) > 1:
        var coefficient = one
        for _ in range(1, abs(numerator)):
            coefficient = s.op(d, "plus", [coefficient, one])
        value = s.op(d, "times", [coefficient, value])
    if denominator > 1:
        var divisor = one
        for _ in range(1, denominator):
            divisor = s.op(d, "plus", [divisor, one])
        value = s.op(d, "times", [value, s.op(d, "inv", [divisor])])
    if numerator < 0:
        value = s.op(d, "neg", [value])
    return value


def _value_complex(d: _DagSession, s: _DagAnalysisTerms, bases: List[DagExpr],
        codes: List[Int], start: Int) raises LibError -> DagExpr:
    var re = _value_component(d, s, bases, codes[start], codes[start + 1], codes[start + 2])
    if codes[start + 4] == 0:
        return re
    var im = _value_component(d, s, bases, codes[start + 3], codes[start + 4], codes[start + 5])
    var imaginary = s.op(d, "times", [s.op(d, "imag", []), im])
    if codes[start + 1] == 0:
        return imaginary
    return s.op(d, "plus", [re, imaginary])


def _dag_analysis_value_targets(d: _DagSession, s: _DagAnalysisTerms,
        mut budget: Budget) raises LibError -> List[Tuple[String, DagExpr]]:
    var one = s.op(d, "one", [])
    var two = s.op(d, "plus", [one, one])
    var three = s.op(d, "plus", [two, one])
    var bases: List[DagExpr] = [one, s.op(d, "pi", []), s.op(d, "sqrt", [two]),
        s.op(d, "log", [two]), s.op(d, "log", [three]),
        s.op(d, "log", [s.op(d, "plus", [two, s.op(d, "sqrt", [three])])])]
    var result = List[Tuple[String, DagExpr]]()
    for row in _analysis_value_rows():
        _charge(budget)
        var input_ = _value_complex(d, s, bases, row[2], 0)
        var output = _value_complex(d, s, bases, row[2], 6)
        var left = s.op(d, "sqrt", [s.op(d, "pow", [input_, two])]) if row[1] == "sqrt_square" else s.op(d, row[1], [input_])
        result.append((row[0], (left == output)))
    return result^
