"""The 105 analysis targets: 45 guarded analytic laws followed by 60 generated value equations.

The expressions live in the caller's session scope. The caller owns any transaction needed to discard partial
construction on refusal. This module does not admit proofs, look up native schemas or create declarations.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, TypeExpr as DagType, Session as _DagSession, implies as dag_implies
from judgment_shell import fresh_name as _fresh
from termbank import Budget
from ._dag_classical import _charge
from ._dag_analysis_terms import _DagAnalysisTerms, _analysis_conjoin, _analysis_forall
from ._dag_analysis_laws import _dag_root_log_targets
from ._dag_analysis_real import _dag_real_analysis_targets
from ._dag_analysis_inverse import _dag_inverse_analysis_targets
from ._dag_analysis_surd import _dag_surd_analysis_targets
from ._dag_analysis_values import _dag_analysis_value_targets


def _dag_analysis_targets(d: _DagSession, scalar: DagType,
                           mut budget: Budget) raises LibError -> List[Tuple[String, DagExpr]]:
    """Construct the complete ordered target list over the model's checked carrier type and declared operations."""
    _charge(budget)
    var s = _DagAnalysisTerms(scalar)
    var x = d.fix(d.base(), _fresh(d, "scalar.analysis.x"), scalar)
    var y = d.fix(x[0], _fresh(d, "scalar.analysis.y"), scalar)
    var a = x[1]
    var b = y[1]
    var guard = _analysis_conjoin(d, [s.op(d, "finite", [a]), s.op(d, "finite", [b])], budget)
    var left = s.op(d, "exp", [s.op(d, "plus", [a, b])])
    var right = s.op(d, "times", [s.op(d, "exp", [a]), s.op(d, "exp", [b])])
    var result: List[Tuple[String, DagExpr]] = [
        (String("exp_add"), _analysis_forall([a, b], dag_implies(guard, left == right), budget)),
    ]
    result.extend(_dag_root_log_targets(d, s, budget))
    result.extend(_dag_real_analysis_targets(d, s, budget))
    result.extend(_dag_inverse_analysis_targets(d, s, budget))
    result.extend(_dag_surd_analysis_targets(d, s, budget))
    result.extend(_dag_analysis_value_targets(d, s, budget))
    return result^
