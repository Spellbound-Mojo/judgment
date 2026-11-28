"""The first H-2 source and eleven checked x82 obligations; no statement-only admission.

The caller owns the model setup transaction. Finite role/target lists bound the walks, with shared-budget charges
before each copied entry; source proof construction also consumes its session allowance.
"""
from std.collections import Dict
from judgment_shell import Expr, Fact, LibError, LibErrorKind, Session
from scalar_tests.support.judgment_mathlib import judgment_mathlib_entities
from scalar._dag_classical import _DagProfile, _abandon, _charge
from scalar._dag_domains import _dag_domain_proof, _domain_definitions_into
from scalar._dag_model_carrier import _DagModelCarrier
from scalar._dag_model_obligations import _model_targets
from scalar._dag_native_proofs import (
    _dag_native_commit, _dag_native_declarations, _dag_native_environment, _dag_native_profile,
    _dag_native_sources, _dag_native_steps,
)
from scalar._dag_natives import _DagNatives
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar_tests.support.bridge_inputs import bridge_signatures, bridge_type_names
from termbank import Budget


def h2_obligations() -> List[String]:
    return ["G1", "G2", "G3", "G4", "G5", "G6a", "G7", "G6b", "re_choice", "im_choice", "pi_choice"]


def h2_natives(d: Session, mut budget: Budget) raises LibError -> _DagNatives:
    var wanted = List[Tuple[String, String]]()
    for name in bridge_type_names():
        _charge(budget, UInt64(name.byte_length()) + 1)
        wanted.append((String("type"), name))
    wanted.append((String("type"), String("Product_Type.prod")))
    wanted.append((String("constant"), String("classical.epsilon")))
    for signature in bridge_signatures():
        _charge(budget, UInt64(signature[0].byte_length()) + 1)
        wanted.append((String("constant"), signature[0]))
    var natives = _DagNatives()
    for entity in judgment_mathlib_entities(d, wanted):
        _charge(budget)
        natives.add(entity[0], entity[1], entity[2])
    return natives^


def _foundation(d: Session, mut budget: Budget) raises LibError -> _DagProfile:
    # These are existing declarations in B, never replacement axioms.
    var result = _DagProfile()
    var alpha = d.type_var("h2.foundation.a")
    result.record("epsilon", "classical.epsilon", d.import_symbol("classical.epsilon", [alpha]))
    for role in [String("excluded_middle"), String("funext"), String("choice")]:
        _charge(budget)
        var name = String("classical.", role)
        var fact = d.snapshot_fact(name)
        result.record(role, name, fact)
    result.record("ind", "classical.ind", d.import_type("classical.ind"))
    result.record("successor", "classical.successor", d.import_symbol("classical.successor"))
    result.record("infinity", "classical.infinity", d.snapshot_fact("classical.infinity"))
    return result^


def h2_source(d: Session, mut budget: Budget) raises LibError -> _DagProfile:
    """X1 plus the six domain definitions and the unchanged positive_infinity recipe, before ACU/literals."""
    var tx = d.transaction()
    try:
        var profile = _dag_build_x1(d, _foundation(d, budget))
        var definitions = _DagProofs(d, profile, "h2.source.domains")
        _domain_definitions_into(d, definitions, profile)
        var proofs = _DagProofs(d, profile, "h2.source.positive")
        var name = String("scalar.positive_infinity")
        profile.record("positive_infinity", name, d.prove_step(name, _dag_domain_proof(d, proofs, 11)))
        profile.commit(tx, 0)
        return profile^
    except e:
        raise _abandon(tx, e^)


def h2_model_obligations(d: Session, model: _DagModelCarrier, profile: _DagProfile, roots: Dict[String, String],
                         mut budget: Budget) raises LibError -> List[Tuple[String, Fact]]:
    """Prove precisely the eleven X1 obligations from PROVEN snapshot providers, retaining every checked source."""
    var tx = d.transaction()
    var names = h2_obligations()
    var facts: List[Fact]
    try:
        _dag_native_profile(d, profile, budget)
        var all_targets = _model_targets(d, profile)
        var targets = List[Tuple[String, Expr]]()
        if len(all_targets) != 35:
            raise LibError(LibErrorKind.SHAPE, "the model's target inventory changed")
        for i in range(len(names)):
            _charge(budget)
            if all_targets[i][0] != names[i]:
                raise LibError(LibErrorKind.SHAPE, "the eleven X1 obligations changed order")
            targets.append(all_targets[i])
        var sources = _dag_native_sources(d, names, roots, "scalar_x82_", budget)
        for source in sources:
            _charge(budget)
            if not d.snapshot_declares(source.declaration()) or source.imported():
                raise LibError(LibErrorKind.SHAPE, "H-2 requires a fully checked snapshot provider")
        var environment = _dag_native_environment(d, model, profile, sources, [], budget)
        var steps = _dag_native_steps(d, model, targets, sources, environment, "H2 model", budget)
        facts = _dag_native_declarations(d, targets, steps, "scalar.model.proved.", "H2 model", budget)
        for i in range(len(facts)):
            var found = False
            for dependency in facts[i].dependencies():
                _charge(budget)
                found = found or dependency.declaration == sources[i].declaration()
            if not found:
                raise LibError(LibErrorKind.SHAPE, "the model obligation lost its checked x82 provider")
            for axiom in facts[i].axioms():
                _charge(budget)
                if axiom.startswith("scalar."):
                    raise LibError(LibErrorKind.SHAPE, "a model obligation assumes a Scalar axiom")
    except e:
        raise _abandon(tx, e^)
    return _dag_native_commit(tx, names, facts, []).by_name.copy()
