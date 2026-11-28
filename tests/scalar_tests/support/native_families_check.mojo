"""Mandatory checked native x83+x85 qualification from ONE full pinned Library.snapshot.

Missing the library (JUDGMENT_MATHLIB or the default directory) is a failure. No statement-only loader, trust flag or skip is used.
Each family preserves its own exact root/target/count/group/provenance/refusal oracles; ordinary target/control
fixtures remain independent of Store. This tests retained facts/groups, not ScalarLibrary/public facade parity.
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from judgment_shell import (
    DependencyClass, Expr, Fact, LibErrorKind, Session, Snapshot, declarations as dag_declarations,
)
from scalar_tests.support.judgment_mathlib import judgment_mathlib_entities, root_name
from scalar._dag_bridge_proofs import _dag_admit_bridge_proofs, _dag_bridge_roots
from scalar._dag_bridge_targets import _DagBridgeTerms, _dag_bridge_target_names, _dag_bridge_targets
from scalar._dag_classical import _DagProfile
from scalar._dag_model_carrier import _DagModelCarrier, _carrier
from scalar._dag_model_definitions import _model_definitions_into
from scalar._dag_model_proofs import _dag_model_helpers, _dag_native_aliases, _dag_type_premise
from scalar._dag_natives import _DagNatives
from scalar_tests.support.bridge_inputs import bridge_signatures, bridge_type_names
from scalar_tests.support.bridge_state import BridgeState
from termbank import Budget

from scalar._dag_analysis_targets import _dag_analysis_targets
from scalar._dag_analysis_proofs import _dag_admit_analysis_proofs
from scalar._dag_native_proofs import _DagNativeProofs, _dag_native_names, _dag_native_sources


def _checked_natives(d: Session) raises -> _DagNatives:
    var wanted = List[Tuple[String, String]]()
    for name in bridge_type_names():
        wanted.append((String("type"), name))
    wanted.append((String("type"), String("Product_Type.prod")))
    wanted.append((String("constant"), String("classical.epsilon")))
    for signature in bridge_signatures():
        wanted.append((String("constant"), signature[0]))
    var natives = _DagNatives()
    for entity in judgment_mathlib_entities(d, wanted):
        natives.add(entity[0], entity[1], entity[2])
    return natives^


def _absent(d: Session, name: String) raises:
    var refused = False
    try:
        _ = d.fact(name)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.NO_MATCH)
    assert_true(refused, String("no partial declaration ", name))



def _bridges(d: Session, model: _DagModelCarrier, profile: _DagProfile, natives: _DagNatives,
             mut budget: Budget) raises -> _DagNativeProofs:
    var roots = Dict[String, String]()
    for name in _dag_bridge_target_names():
        var alias = String("scalar_x83_", name)
        roots[alias] = root_name(alias)
    var sources = _dag_bridge_roots(d, roots, budget)
    assert_equal(len(sources), 40)
    for source in sources:
        assert_true(d.snapshot_declares(source.declaration()), "every native proof comes from the checked snapshot")
        assert_true(not source.imported(), "no statement-only theorem import")
        assert_true(not source.trusted_class_layer(), "no trusted class-layer import")
    var before = len(dag_declarations(d, budget))
    var state = BridgeState(d)
    # The second target fails after a real first checked step; all embedding/alias rows must disappear.
    var wrong = roots.copy()
    wrong["scalar_x83_times"] = roots["scalar_x83_plus"]
    var refused = False
    try:
        _ = _dag_admit_bridge_proofs(d, model, profile, natives, wrong, budget)
    except e:
        refused = True
        assert_true(e.message.startswith("bridge times:"), "the unrelated source fails at the second target")
        assert_equal(e.kind, LibErrorKind.KERNEL)
    assert_true(refused)
    state.unchanged(d)
    assert_equal(len(dag_declarations(d, budget)), before)
    _absent(d, "scalar.model.embed_ereal")
    _absent(d, "scalar.model.bridge.plus")
    for target in _dag_bridge_target_names():
        _absent(d, String("scalar.model.bridge.", target))
    for allowance in [UInt64(0), UInt64(12)]:
        var limited = Budget(allowance)
        state = BridgeState(d)
        refused = False
        try:
            _ = _dag_admit_bridge_proofs(d, model, profile, natives, roots, limited)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.LIMIT)
        assert_true(refused)
        state.unchanged(d)
        assert_equal(len(dag_declarations(d, budget)), before)

    # Install the helpers first to exercise coexistence with a prior model/bridge transport. The admission must
    # validate and reuse these exact declarations, rather than collide or manufacture replacement evidence.
    var helpers = _dag_model_helpers(d, sources, budget)
    var prior = _dag_native_aliases(d, helpers, List[Expr](), d.fact("classical.funext"),
                                   _dag_type_premise(d, model.subset.kind()), budget)
    var result = _dag_admit_bridge_proofs(d, model, profile, natives, roots, budget)
    assert_equal(len(result.by_name), 40)
    assert_equal(len(result.groups), 2)
    assert_equal(result.groups[0][0], "bridges")
    assert_equal(len(result.groups[0][1]), 26)
    assert_equal(result.groups[1][0], "bridge-counterexamples")
    assert_equal(len(result.groups[1][1]), 14)
    for i in range(len(helpers)):
        assert_equal(d.fact(String("scalar.model.transport.",
                                  helpers[i].name[byte=helpers[i].name.find(".constant.") + 10:])).declaration(),
                     prior.equations[i][1].declaration(), "existing alias evidence is reused")
    var targets = _dag_bridge_targets(d, _DagBridgeTerms(d, model, natives), budget)
    var bridge_at = 0
    var counterexample_at = 0
    for i in range(len(targets)):
        var name = targets[i][0]
        var fact = result.by_name[i][1]
        assert_equal(result.by_name[i][0], name)
        var proof = d.cite(fact)
        assert_equal(proof.statement().node(), targets[i][1].node(), String("exact target ", name))
        var found_source = False
        for dependency in fact.dependencies():
            assert_true(dependency.cls != DependencyClass.IMPORTED_STATEMENT)
            if dependency.declaration == sources[i].declaration():
                found_source = True
        assert_true(found_source, String("checked native provenance of ", name))
        for axiom in fact.axioms():
            assert_true(not axiom.startswith("scalar."), "admission adds no Scalar assumption")
        if name.endswith("_counterexample"):
            assert_equal(result.groups[1][1][counterexample_at], name)
            counterexample_at += 1
            _ = d.and_left(proof)
            _ = d.and_right(proof)
        else:
            assert_equal(result.groups[0][1][bridge_at], name)
            bridge_at += 1
    return result^


def _analysis(d: Session, model: _DagModelCarrier, profile: _DagProfile,
              mut budget: Budget) raises -> _DagNativeProofs:
    var targets = _dag_analysis_targets(d, model.subset.kind(), budget)
    var names = _dag_native_names(targets, budget)
    assert_equal(len(names), 105)
    var roots = Dict[String, String]()
    for name in names:
        var alias = String("scalar_x85_", name)
        roots[alias] = root_name(alias)
    var sources = _dag_native_sources(d, names, roots, "scalar_x85_", budget)
    assert_equal(len(sources), 105)
    for source in sources:
        assert_true(d.snapshot_declares(source.declaration()), "each x85 source is a checked snapshot theorem")
        assert_true(not source.imported())
        assert_true(not source.trusted_class_layer())
    var before = len(dag_declarations(d, budget))
    var state = BridgeState(d)
    # exp_add succeeds as a checked step; the next, differently guarded target must reject that unrelated root.
    var wrong = roots.copy()
    wrong["scalar_x85_pow_mul_positive"] = roots["scalar_x85_exp_add"]
    var refused = False
    try:
        _ = _dag_admit_analysis_proofs(d, model, profile, wrong, budget)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.KERNEL)
        assert_true(e.message.startswith("analysis pow_mul_positive:"))
    assert_true(refused)
    state.unchanged(d)
    assert_equal(len(dag_declarations(d, budget)), before)
    for name in names:
        _absent(d, String("scalar.model.analysis.", name))
    for allowance in [UInt64(0), UInt64(12)]:
        state = BridgeState(d)
        var limited = Budget(allowance)
        refused = False
        try:
            _ = _dag_admit_analysis_proofs(d, model, profile, roots, limited)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.LIMIT)
        assert_true(refused)
        state.unchanged(d)
    var result = _dag_admit_analysis_proofs(d, model, profile, roots, budget)
    assert_equal(len(result.by_name), 105)
    assert_equal(len(result.groups), 2)
    assert_equal(result.groups[0][0], "analysis")
    assert_equal(len(result.groups[0][1]), 45)
    assert_equal(result.groups[1][0], "analysis-values")
    assert_equal(len(result.groups[1][1]), 60)
    var law_at = 0
    var value_at = 0
    for i in range(len(targets)):
        var name = targets[i][0]
        var fact = result.by_name[i][1]
        assert_equal(result.by_name[i][0], name)
        assert_equal(d.cite(fact).statement().node(), targets[i][1].node(), String("exact x85 target ", name))
        var found_source = False
        for dependency in fact.dependencies():
            assert_true(dependency.cls != DependencyClass.IMPORTED_STATEMENT)
            if dependency.declaration == sources[i].declaration():
                found_source = True
        assert_true(found_source, String("checked native x85 provenance of ", name))
        for axiom in fact.axioms():
            assert_true(not axiom.startswith("scalar."), "no new Scalar assumption")
        if "_at_" in name:
            assert_equal(result.groups[1][1][value_at], name)
            value_at += 1
        else:
            assert_equal(result.groups[0][1][law_at], name)
            law_at += 1
    return result^


def check(base: Snapshot) raises:
    var budget = Budget(UInt64.MAX)
    var d = Session.open(base, work=UInt64.MAX)
    var natives = _checked_natives(d)
    var scope = d.transaction()
    var model = _carrier(d, natives, budget)
    var profile = _DagProfile()
    _model_definitions_into(d, natives, model, profile)
    var bridges = _bridges(d, model, profile, natives, budget)
    print("checked x83 family: 26 bridges and 14 counterexamples")
    var analysis = _analysis(d, model, profile, budget)
    print("checked x85 family: 45 analytic laws and 60 value equations")
    var facts = List[Fact]()
    var names = List[String]()
    for pair in bridges.by_name:
        facts.append(pair[1])
        names.append(String("scalar.model.bridge.", pair[0]))
    for pair in analysis.by_name:
        facts.append(pair[1])
        names.append(String("scalar.model.analysis.", pair[0]))
    assert_equal(len(facts), 145)
    var output_ids = Dict[UInt32, Bool]()
    for fact in facts:
        output_ids[fact.declaration()] = True
    for fact in facts:
        for dependency in fact.dependencies():
            assert_true(dependency.declaration == fact.declaration() or dependency.declaration not in output_ids,
                        "no proof uses another output of either native batch as evidence")
    var kept = scope.commit(facts=facts)
    var kept_facts = kept.facts()
    assert_equal(len(kept_facts), 145)
    for i in range(len(kept_facts)):
        assert_equal(d.fact(names[i]).declaration(), kept_facts[i].declaration(), "caller commit retains each result")
        _ = d.cite(kept_facts[i])
    print("checked native families: one snapshot, exact 40/105 targets, source provenance and atomic retention")
