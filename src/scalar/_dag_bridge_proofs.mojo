"""Private checked bridge admission for 26 facts in 14 groups.

The owning transaction begins before profile/target/alias work. Every checked proof step is prepared before output
proof declarations; failures discard the complete extension and spent work is not refunded (G9).
"""
from std.collections import Dict
from judgment_shell import LibError
from judgment_shell import Fact as DagFact, Session as _DagSession
from termbank import Budget
from ._dag_bridge_targets import (
    _DagBridgeTerms, _dag_bridge_embedding, _dag_bridge_target_names, _dag_bridge_targets,
)
from ._dag_classical import _DagProfile, _charge
from ._dag_model_carrier import _DagModelCarrier
from ._dag_natives import _DagNatives
from ._dag_native_proofs import (
    _DagNativeProofs, _dag_native_commit, _dag_native_declarations, _dag_native_environment, _dag_native_names,
    _dag_native_profile, _dag_native_sources, _dag_native_steps,
)


def _dag_bridge_roots(d: _DagSession, roots: Dict[String, String],
                      mut budget: Budget) raises LibError -> List[DagFact]:
    return _dag_native_sources(d, _dag_bridge_target_names(), roots, "scalar_x83_", budget)


def _dag_admit_bridge_proofs(d: _DagSession, model: _DagModelCarrier, profile: _DagProfile,
                             natives: _DagNatives, roots: Dict[String, String],
                             mut budget: Budget) raises LibError -> _DagNativeProofs:
    """Return ordered facts retained in the caller's scope; its later commit must retain/rebind them as usual."""
    _charge(budget)
    var tx = d.transaction()
    var names: List[String]
    var proved: List[DagFact]
    var bridges = List[String]()
    var counterexamples = List[String]()
    try:
        _dag_native_profile(d, profile, budget)
        var sources = _dag_bridge_roots(d, roots, budget)
        var terms = _DagBridgeTerms(d, model, natives)
        var embedding = _dag_bridge_embedding(d, terms, budget)
        var targets = _dag_bridge_targets(d, terms, budget)
        names = _dag_native_names(targets, budget)
        var environment = _dag_native_environment(d, model, profile, sources, [embedding.symbol()], budget)
        var steps = _dag_native_steps(d, model, targets, sources, environment, "bridge", budget)
        proved = _dag_native_declarations(d, targets, steps, "scalar.model.bridge.", "bridge", budget)
        for name in names:
            if name.endswith("_counterexample"):
                counterexamples.append(name)
            else:
                bridges.append(name)
    except e:
        tx.discard()
        raise e^
    return _dag_native_commit(tx, names, proved, [(String("bridges"), bridges^),
                                                (String("bridge-counterexamples"), counterexamples^)])
