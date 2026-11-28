"""Private checked admission of 45 analytic laws and 60 values from captured native proofs (G9).

The complete target set, native sources and transport environment precede all output declarations. Every checked
step is prepared first, so a proof cannot cite its own or an earlier result of this batch. Results are retained
facts and plain group names only; theorem index/public facade assembly remains separate.
"""
from std.collections import Dict
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Fact as DagFact, Session as _DagSession
from termbank import Budget
from ._dag_analysis_targets import _dag_analysis_targets
from ._dag_classical import _DagProfile, _charge
from ._dag_model_carrier import _DagModelCarrier
from ._dag_native_proofs import (
    _DagNativeProofs, _dag_native_commit, _dag_native_declarations, _dag_native_environment, _dag_native_names,
    _dag_native_profile, _dag_native_sources, _dag_native_steps,
)


def _dag_admit_analysis_proofs(d: _DagSession, model: _DagModelCarrier, profile: _DagProfile,
                               roots: Dict[String, String], mut budget: Budget) raises LibError -> _DagNativeProofs:
    """Admit all exact targets atomically, retaining the output fact handles in the caller's scope."""
    _charge(budget)
    var tx = d.transaction()
    var names: List[String]
    var proved: List[DagFact]
    var analysis = List[String]()
    var values = List[String]()
    try:
        _dag_native_profile(d, profile, budget)
        var targets = _dag_analysis_targets(d, model.subset.kind(), budget)
        names = _dag_native_names(targets, budget)
        var sources = _dag_native_sources(d, names, roots, "scalar_x85_", budget)
        var environment = _dag_native_environment(d, model, profile, sources, List[DagExpr](), budget)
        var steps = _dag_native_steps(d, model, targets, sources, environment, "analysis", budget)
        proved = _dag_native_declarations(d, targets, steps, "scalar.model.analysis.", "analysis", budget)
        for name in names:
            if "_at_" in name:
                values.append(name)
            else:
                analysis.append(name)
    except e:
        tx.discard()
        raise e^
    return _dag_native_commit(tx, names, proved, [(String("analysis"), analysis^),
                                                (String("analysis-values"), values^)])
