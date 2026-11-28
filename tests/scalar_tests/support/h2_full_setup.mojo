"""The complete H-2 model obligation admission, from checked snapshot providers.

This prepares genuine model evidence for the later native gate. Ordinary toy fixtures never call it or substitute
their laws for these 35 targets. The caller retains the carrier/model setup; this operation retains only its facts.
"""
from std.collections import Dict
from judgment_shell import (
    Declaration, Fact, LibError, LibErrorKind, Session, Snapshot, same_session as dag_same_session,
)
from scalar._dag_classical import _DagProfile, _abandon, _charge
from scalar._dag_model_carrier import _DagModelCarrier
from scalar._dag_model_obligations import _model_targets
from scalar._dag_native_proofs import (
    _dag_native_commit, _dag_native_declarations, _dag_native_environment,
    _dag_native_sources, _dag_native_steps,
)
from scalar._handles import _elementary_names
from scalar_tests.support.h2_full_images import (
    H2FullAliases, H2FullImages, h2_full_aliases, h2_full_images, h2_model_profile,
)
from scalar_tests.support.h2_full_stages import (
    h2_complete_acu, h2_complete_rationals, h2_source_acu_laws, h2_source_rational_laws,
)
from scalar_tests.support.h2_positive_setup import h2_obligations
from termbank import Budget


def h2_full_obligations() -> List[String]:
    var names = h2_obligations()
    for name in _elementary_names():
        names.append(String(name, "_choice"))
    return names^


def h2_full_model_obligations(d: Session, model: _DagModelCarrier, profile: _DagProfile,
                              roots: Dict[String, String],
                              mut budget: Budget) raises LibError -> List[Tuple[String, Fact]]:
    """Prove the exact ordered 35 model targets, retaining their checked x82 providers and no Scalar axioms."""
    var tx = d.transaction()
    var names = h2_full_obligations()
    var facts: List[Fact]
    try:
        if not h2_model_profile(d, profile, budget).same_as(model.subset.kind()):
            raise LibError(LibErrorKind.SHAPE, "the H2 profile has another model carrier")
        var targets = _model_targets(d, profile)
        if len(targets) != 35 or len(targets) != len(names):
            raise LibError(LibErrorKind.SHAPE, "H2 model target inventory changed")
        for i in range(len(names)):
            _charge(budget, UInt64(names[i].byte_length()) + 1)
            if targets[i][0] != names[i]:
                raise LibError(LibErrorKind.SHAPE, "H2 model target order changed")
        var providers = _dag_native_sources(d, names, roots, "scalar_x82_", budget)
        for provider in providers:
            _charge(budget)
            if not d.snapshot_declares(provider.declaration()) or provider.imported():
                raise LibError(LibErrorKind.SHAPE, "H2 requires fully checked snapshot providers")
        var environment = _dag_native_environment(d, model, profile, providers, [], budget)
        var steps = _dag_native_steps(d, model, targets, providers, environment, "H2 model", budget)
        facts = _dag_native_declarations(d, targets, steps, "scalar.model.proved.", "H2 model", budget)
        for i in range(len(facts)):
            var found = False
            for dependency in facts[i].dependencies():
                _charge(budget)
                found = found or dependency.declaration == providers[i].declaration()
            if not found:
                raise LibError(LibErrorKind.SHAPE, "H2 model proof lost its checked provider")
            for axiom in facts[i].axioms():
                _charge(budget, UInt64(axiom.byte_length()) + 1)
                if axiom.startswith("scalar."):
                    raise LibError(LibErrorKind.SHAPE, "H2 model proof assumes a Scalar axiom")
    except e:
        raise _abandon(tx, e^)
    return _dag_native_commit(tx, names, facts, []).by_name.copy()


@fieldwise_init
struct H2Bootstrap(Copyable, Movable):
    var profile: _DagProfile
    var aliases: H2FullAliases
    var images: H2FullImages
    var kind: Declaration


def h2_full_bootstrap(source: Session, target: Session, base: Snapshot, model: _DagProfile,
                       mut budget: Budget) raises LibError -> H2Bootstrap:
    """Stage genuine Scalar through its rational kind, given the already checked 35 target model obligations.

    Both endpoints must have no open transaction; finish and retain the model setup first. Both public snapshots
    precede mutation, and failure rolls back their full tables, preserving spent work and live input handles.
    Roots/X4/382 publication belong to the subsequent slice. Native-helper admission is not repeated here.
    """
    if dag_same_session(source, target):
        raise LibError(LibErrorKind.SHAPE, "H2 needs distinct source and target sessions")
    var source_snapshot = source.snapshot()
    var target_snapshot = target.snapshot()
    try:
        var aliases = h2_full_aliases(target, model, budget)
        var profile = h2_source_acu_laws(source, budget)
        var images = h2_full_images(source, target, base, profile, model, aliases,
                                    "scalar.model.bootstrap_image.x1.", budget)
        _ = h2_complete_acu(source, target, base, profile, aliases, images, budget)
        profile = h2_source_rational_laws(source, profile^)
        images = h2_full_images(source, target, base, profile, model, aliases,
                                "scalar.model.bootstrap_image.domains.", budget)
        var completed = h2_complete_rationals(source, target, base, profile^, aliases, images, budget)
        _charge(budget, UInt64(len(completed[0].entries)) * 3)
        for entry in completed[0].entries:
            _charge(budget, UInt64(entry.name.byte_length()) * 3 + 1)
        return H2Bootstrap(completed[0].copy(), aliases^, images^, completed[1])
    except e:
        source.rollback(source_snapshot)
        target.rollback(target_snapshot)
        raise e^
