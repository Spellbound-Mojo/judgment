"""Principal inverse identities with singularities and boundary rays explicit."""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession, implies as dag_implies
from judgment_shell import fresh_name as _fresh
from termbank import Budget
from ._dag_classical import _charge
from ._dag_analysis_terms import _DagAnalysisTerms, _analysis_conjoin, _analysis_forall


def _dag_inverse_analysis_targets(d: _DagSession, s: _DagAnalysisTerms,
        mut budget: Budget) raises LibError -> List[Tuple[String, DagExpr]]:
    var a = d.fix(d.base(), _fresh(d, "scalar.analysis.x"), s.scalar)
    var x = a[1]
    var zero = s.op(d, "zero", [])
    var one = s.op(d, "one", [])
    var imag = s.op(d, "imag", [])
    var half_pi = s.op(d, "times", [s.op(d, "pi", []), s.op(d, "inv", [s.op(d, "plus", [one, one])])])
    var minus_half = s.op(d, "neg", [half_pi])
    var result = List[Tuple[String, DagExpr]]()
    # One charge per law, then its terms in the order the statement uses them.
    for operation in ["sin", "cos", "tan"]:
        _composition(d, s, result, a[1], x, one, imag, operation, budget)
    for direct in ["sin", "tan"]:
        _charge(budget)
        var guards: List[DagExpr] = [s.op(d, "finite", [x])]
        var re = s.op(d, "re", [x])
        var im = s.op(d, "im", [x])
        var interior = _analysis_conjoin(d, [s.op(d, "lt", [minus_half, re]), s.op(d, "lt", [re, half_pi])], budget)
        var lower_ray = s.op(d, "lt", [im, zero]) if direct == "tan" else s.op(d, "le", [zero, im])
        var upper_ray = s.op(d, "lt", [zero, im]) if direct == "tan" else s.op(d, "le", [im, zero])
        var lower = _analysis_conjoin(d, [(re == minus_half), lower_ray], budget)
        var upper = _analysis_conjoin(d, [(re == half_pi), upper_ray], budget)
        guards.append((interior | (lower | upper)))
        var left = s.op(d, String("arc", direct), [s.op(d, direct, [x])])
        _inverse_law(d, result, String("arc", direct, "_", direct, "_range"), a[1], guards, left, x, budget)
    for operation in ["sinh", "cosh", "tanh"]:
        _composition(d, s, result, a[1], x, one, imag, operation, budget)
    return result^


def _composition(d: _DagSession, s: _DagAnalysisTerms, mut result: List[Tuple[String, DagExpr]], variable: DagExpr, x: DagExpr, one: DagExpr, imag: DagExpr, operation: String, mut budget: Budget) raises LibError:
    """Append `<operation>_arc<operation>`, excluding the poles of tan and tanh."""
    _charge(budget)
    var guards: List[DagExpr] = [s.op(d, "finite", [x])]
    if operation == "tan":
        guards.extend([(~(x == imag)), (~(x == s.op(d, "neg", [imag])))])
    elif operation == "tanh":
        guards.extend([(~(x == one)), (~(x == s.op(d, "neg", [one])))])
    var left = s.op(d, operation, [s.op(d, String("arc", operation), [x])])
    _inverse_law(d, result, String(operation, "_arc", operation), variable, guards, left, x, budget)


def _inverse_law(d: _DagSession, mut result: List[Tuple[String, DagExpr]], name: String, variable: DagExpr, guards: List[DagExpr], left: DagExpr, x: DagExpr, mut budget: Budget) raises LibError:
    """Append `name: forall x. conjoin(guards) ==> left = x`, building the guards first."""
    result.append((name, _analysis_forall([variable], dag_implies(_analysis_conjoin(d, guards, budget), (left == x)), budget)))
