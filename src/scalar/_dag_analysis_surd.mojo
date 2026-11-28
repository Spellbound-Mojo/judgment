"""Real-root power and order laws, with positive and odd degrees explicit."""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession
from judgment_shell import fresh_name as _fresh
from termbank import Budget
from ._dag_classical import _charge
from ._dag_analysis_terms import _DagAnalysisTerms, _analysis_conjoin, _analysis_exists, _analysis_law


def _dag_surd_analysis_targets(d: _DagSession, s: _DagAnalysisTerms,
        mut budget: Budget) raises LibError -> List[Tuple[String, DagExpr]]:
    var a = d.fix(d.base(), _fresh(d, "scalar.analysis.x"), s.scalar)
    var b = d.fix(a[0], _fresh(d, "scalar.analysis.y"), s.scalar)
    var c = d.fix(b[0], _fresh(d, "scalar.analysis.n"), s.scalar)
    var fourth = d.fix(c[0], _fresh(d, "scalar.analysis.m"), s.scalar)
    var x = a[1]
    var y = b[1]
    var n = c[1]
    var m = fourth[1]
    var zero = s.op(d, "zero", [])
    var one = s.op(d, "one", [])
    var two = s.op(d, "plus", [one, one])
    var odd = _analysis_exists([fourth[1]], _analysis_conjoin(d, [s.op(d, "integer", [m]),
        (n == s.op(d, "plus", [s.op(d, "times", [two, m]), one]))], budget), budget)
    var domain = (s.op(d, "le", [zero, x]) | odd)
    var result = List[Tuple[String, DagExpr]]()
    # One charge per law, then its terms in the order the statement uses them.
    _charge(budget)
    var guards: List[DagExpr] = [s.op(d, "real", [x]), s.op(d, "integer", [n]), s.op(d, "lt", [zero, n]), domain]
    var root_x = s.op(d, "surd", [x, n])
    _analysis_law(d, result, "surd_pow", [a[1], c[1]], guards, (s.op(d, "pow", [root_x, n]) == x), budget)
    _charge(budget)
    guards = [s.op(d, "real", [x]), s.op(d, "integer", [n]), s.op(d, "lt", [zero, n]), domain]
    root_x = s.op(d, "surd", [x, n])
    guards.extend([s.op(d, "real", [y]), s.op(d, "lt", [x, y])])
    _analysis_law(d, result, "surd_mono", [a[1], b[1], c[1]], guards, s.op(d, "lt", [root_x, s.op(d, "surd", [y, n])]), budget)
    return result^
