"""Guarded root, absolute-value and logarithm targets for native transfer."""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession
from judgment_shell import fresh_name as _fresh
from termbank import Budget
from ._dag_classical import _charge
from ._dag_analysis_terms import _DagAnalysisTerms, _analysis_law


def _dag_root_log_targets(d: _DagSession, s: _DagAnalysisTerms,
        mut budget: Budget) raises LibError -> List[Tuple[String, DagExpr]]:
    var root = d.base()
    var a = d.fix(root, _fresh(d, "scalar.analysis.x"), s.scalar)
    var b = d.fix(a[0], _fresh(d, "scalar.analysis.y"), s.scalar)
    var c = d.fix(b[0], _fresh(d, "scalar.analysis.w"), s.scalar)
    var x = a[1]
    var y = b[1]
    var w = c[1]
    var zero = s.op(d, "zero", [])
    var one = s.op(d, "one", [])
    var two = s.op(d, "plus", [one, one])
    var pi = s.op(d, "pi", [])
    var fx = s.op(d, "finite", [x])
    var fy = s.op(d, "finite", [y])
    var rx = s.op(d, "real", [x])
    var ry = s.op(d, "real", [y])
    var px = s.op(d, "lt", [zero, x])
    var py = s.op(d, "lt", [zero, y])
    var result = List[Tuple[String, DagExpr]]()
    # One charge per law, then its terms in the order the statement uses them.
    _charge(budget)
    var guards: List[DagExpr] = [rx, ry, px, py, s.op(d, "finite", [w])]
    var conclusion = (s.op(d, "pow", [s.op(d, "times", [x, y]), w]) == s.op(d, "times", [s.op(d, "pow", [x, w]), s.op(d, "pow", [y, w])]))
    _analysis_law(d, result, "pow_mul_positive", [a[1], b[1], c[1]], guards, conclusion, budget)
    _charge(budget)
    var re = s.op(d, "re", [x])
    var im = s.op(d, "im", [x])
    var principal = (s.op(d, "lt", [zero, re]) | ((re == zero) & s.op(d, "le", [zero, im])))
    var right = s.choose(d, principal, x, s.op(d, "neg", [x]))
    conclusion = (s.op(d, "sqrt", [s.op(d, "pow", [x, two])]) == right)
    _analysis_law(d, result, "sqrt_of_sq", [a[1]], [fx], conclusion, budget)
    _charge(budget)
    guards = [rx, s.op(d, "le", [zero, x])]
    conclusion = (s.op(d, "sqrt", [s.op(d, "pow", [x, two])]) == x)
    _analysis_law(d, result, "sqrt_of_sq_nonneg", [a[1]], guards, conclusion, budget)
    _charge(budget)
    right = s.abs(d, x)
    conclusion = (s.op(d, "sqrt", [s.op(d, "pow", [x, two])]) == right)
    _analysis_law(d, result, "sqrt_abs", [a[1]], [rx], conclusion, budget)
    _charge(budget)
    _analysis_law(d, result, "abs_real", [a[1]], [fx], s.op(d, "real", [s.abs(d, x)]), budget)
    _charge(budget)
    _analysis_law(d, result, "abs_nonnegative", [a[1]], [fx], s.op(d, "le", [zero, s.abs(d, x)]), budget)
    _charge(budget)
    _analysis_law(d, result, "abs_neg", [a[1]], [fx], (s.abs(d, s.op(d, "neg", [x])) == s.abs(d, x)), budget)
    for operation in ["times", "plus"]:
        _charge(budget)
        var left = s.abs(d, s.op(d, operation, [x, y]))
        right = s.op(d, operation, [s.abs(d, x), s.abs(d, y)])
        if operation == "times":
            _analysis_law(d, result, "abs_mult", [a[1], b[1]], [fx, fy], (left == right), budget)
        else:
            _analysis_law(d, result, "abs_triangle", [a[1], b[1]], [fx, fy], s.op(d, "le", [left, right]), budget)
    _charge(budget)
    _ = s.op(d, "log", [x])  # The former shared log branch built log(x) first.
    im = s.op(d, "im", [x])
    guards = [fx, s.op(d, "lt", [s.op(d, "neg", [pi]), im]), s.op(d, "le", [im, pi])]
    conclusion = (s.op(d, "log", [s.op(d, "exp", [x])]) == x)
    _analysis_law(d, result, "log_exp_unwound", [a[1]], guards, conclusion, budget)
    _charge(budget)
    var sum_ = s.op(d, "plus", [s.op(d, "log", [x]), s.op(d, "log", [y])])
    im = s.op(d, "im", [sum_])
    guards = [fx, fy, (~(x == zero)), (~(y == zero)),
        s.op(d, "lt", [s.op(d, "neg", [pi]), im]), s.op(d, "le", [im, pi])]
    conclusion = (s.op(d, "log", [s.op(d, "times", [x, y])]) == sum_)
    _analysis_law(d, result, "log_mul_unwound", [a[1], b[1]], guards, conclusion, budget)
    _charge(budget)
    guards = [fx, ((~(s.op(d, "im", [x]) == zero)) | s.op(d, "lt", [zero, s.op(d, "re", [x])]))]
    conclusion = (s.op(d, "log", [s.op(d, "inv", [x])]) == s.op(d, "neg", [s.op(d, "log", [x])]))
    _analysis_law(d, result, "log_inv_offcut", [a[1]], guards, conclusion, budget)
    _charge(budget)
    sum_ = s.op(d, "plus", [s.op(d, "log", [x]), s.op(d, "log", [y])])
    conclusion = (s.op(d, "log", [s.op(d, "times", [x, y])]) == sum_)
    _analysis_law(d, result, "log_mul_positive", [a[1], b[1]], [rx, ry, px, py], conclusion, budget)
    return result^

