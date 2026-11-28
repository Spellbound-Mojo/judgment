"""Exact real-domain analytic statements, including every required guard."""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession
from judgment_shell import fresh_name as _fresh
from termbank import Budget
from ._dag_classical import _charge
from ._dag_analysis_terms import _DagAnalysisTerms, _analysis_conjoin, _analysis_law


def _dag_real_analysis_targets(d: _DagSession, s: _DagAnalysisTerms,
        mut budget: Budget) raises LibError -> List[Tuple[String, DagExpr]]:
    var a = d.fix(d.base(), _fresh(d, "scalar.analysis.x"), s.scalar)
    var b = d.fix(a[0], _fresh(d, "scalar.analysis.y"), s.scalar)
    var x = a[1]
    var y = b[1]
    var zero = s.op(d, "zero", [])
    var one = s.op(d, "one", [])
    var minus_one = s.op(d, "neg", [one])
    var half_pi = s.op(d, "times", [s.op(d, "pi", []), s.op(d, "inv", [s.op(d, "plus", [one, one])])])
    var rx = s.op(d, "real", [x])
    var ry = s.op(d, "real", [y])
    var result = List[Tuple[String, DagExpr]]()
    # One charge per law, then its terms in the order the statement uses them.
    for operation in ["sin", "cos", "exp", "arctan", "sinh", "cosh", "tanh"]:
        _charge(budget)
        _analysis_law(d, result, String(operation, "_real"), [a[1]], [rx], s.op(d, "real", [s.op(d, operation, [x])]), budget)
    for operation in ["sin", "cos"]:
        _charge(budget)
        _analysis_law(d, result, String("abs_", operation, "_le_one"), [a[1]], [rx], s.op(d, "le", [s.abs(d, s.op(d, operation, [x])), one]), budget)
    _charge(budget)
    _analysis_law(d, result, "exp_pos", [a[1]], [rx], s.op(d, "lt", [zero, s.op(d, "exp", [x])]), budget)
    _charge(budget)
    var guards: List[DagExpr] = [rx, ry, s.op(d, "lt", [x, y])]
    _analysis_law(d, result, "exp_strict_mono", [a[1], b[1]], guards, _increasing(d, s, "exp", x, y), budget)
    _charge(budget)
    guards = [rx, s.op(d, "lt", [zero, x])]
    _analysis_law(d, result, "log_real_pos", [a[1]], guards, s.op(d, "real", [s.op(d, "log", [x])]), budget)
    _charge(budget)
    guards = [rx, ry, s.op(d, "lt", [x, y]), s.op(d, "lt", [zero, x])]
    _analysis_law(d, result, "log_strict_mono", [a[1], b[1]], guards, _increasing(d, s, "log", x, y), budget)
    _charge(budget)
    var value = s.op(d, "arctan", [x])
    var conclusion = _analysis_conjoin(d, [s.op(d, "lt", [s.op(d, "neg", [half_pi]), value]), s.op(d, "lt", [value, half_pi])], budget)
    _analysis_law(d, result, "arctan_bounds", [a[1]], [rx], conclusion, budget)
    for operation in ["arctan", "sinh", "tanh"]:
        _charge(budget)
        guards = [rx, ry, s.op(d, "lt", [x, y])]
        _analysis_law(d, result, String(operation, "_strict_mono"), [a[1], b[1]], guards, _increasing(d, s, operation, x, y), budget)
    _charge(budget)
    guards = [rx, s.op(d, "le", [minus_one, x]), s.op(d, "le", [x, one])]
    _analysis_law(d, result, "arcsin_real", [a[1]], guards, s.op(d, "real", [s.op(d, "arcsin", [x])]), budget)
    _charge(budget)
    guards = [rx, s.op(d, "le", [minus_one, x]), s.op(d, "le", [x, one])]
    value = s.op(d, "arcsin", [x])
    conclusion = _analysis_conjoin(d, [s.op(d, "le", [s.op(d, "neg", [half_pi]), value]), s.op(d, "le", [value, half_pi])], budget)
    _analysis_law(d, result, "arcsin_bounds", [a[1]], guards, conclusion, budget)
    _charge(budget)
    guards = [rx, ry, s.op(d, "lt", [x, y]), s.op(d, "le", [minus_one, x]), s.op(d, "le", [y, one])]
    _analysis_law(d, result, "arcsin_strict_mono", [a[1], b[1]], guards, _increasing(d, s, "arcsin", x, y), budget)
    var three = s.op(d, "plus", [s.op(d, "plus", [one, one]), one])
    var four = s.op(d, "plus", [three, one])
    var pi = s.op(d, "pi", [])
    result.append(("pi_bounds", _analysis_conjoin(d, [s.op(d, "lt", [three, pi]), s.op(d, "lt", [pi, four])], budget)))
    return result^


def _increasing(d: _DagSession, s: _DagAnalysisTerms, operation: String, x: DagExpr, y: DagExpr) raises LibError -> DagExpr:
    return s.op(d, "lt", [s.op(d, operation, [x]), s.op(d, operation, [y])])
