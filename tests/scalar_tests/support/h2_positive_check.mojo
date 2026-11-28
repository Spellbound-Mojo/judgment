"""Mandatory checked-native H-2 first slice: positive_infinity, not the 382-theorem qualification.

The caller supplies one fully checked library snapshot. The source and model target open over that
same retained base. The integration runner supplies the checked snapshot; absent data is a failure.
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from judgment_shell import DependencyClass, Fact, LibErrorKind, Session, Snapshot
from scalar_tests.support.judgment_mathlib import root_name
from scalar._dag_classical import _DagProfile, _abandon
from scalar._dag_model_carrier import _carrier
from scalar._dag_model_definitions import _model_definitions_into
from scalar_tests.support.bridge_state import BridgeState
from scalar_tests.support.h2_positive_images import H2Images, h2_definition_equation, h2_images, h2_positive, h2_retain_images
from scalar_tests.support.h2_positive_setup import h2_model_obligations, h2_natives, h2_obligations, h2_source
from termbank import Budget


def _absent(d: Session, name: String) raises:
    var refused = False
    try:
        _ = d.fact(name)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.NO_MATCH)
    assert_true(refused, String("no partial theorem ", name))


def _checked(d: Session, result: Fact, images: H2Images) raises:
    assert_equal(result.statement_node(), images.actual_goal.node(), "the independently built actual-operation target")
    assert_true(not result.imported())
    assert_true(not result.trusted_class_layer())
    assert_equal(len(d.cite(result).hypotheses()), 0)
    # prove_step also requires the base lexical frame; no local/assumption can be exported here.
    var g3 = d.fact(root_name("scalar_x82_G3")).declaration()
    var g5 = d.fact(root_name("scalar_x82_G5")).declaration()
    var found_g3 = False
    var found_g5 = False
    for dependency in result.dependencies():
        assert_true(dependency.cls != DependencyClass.IMPORTED_STATEMENT)
        found_g3 = found_g3 or dependency.declaration == g3
        found_g5 = found_g5 or dependency.declaration == g5
    assert_true(found_g3 and found_g5, "G3 and G5 rest on their fully rechecked x82 providers")
    for axiom in result.axioms():
        assert_true(not axiom.startswith("scalar."), "the source axioms were discharged")


def _refusals(source: Session, target: Session, base: Snapshot, source_profile: _DagProfile, theorem: Fact,
              images: H2Images, name: String) raises:
    var wrong = target.prove_step("h2.unrelated", target.truth(target.base()))
    var resolution_budget = Budget(UInt64.MAX)
    var positive = h2_definition_equation(source, source_profile, "positive", source.import_symbol("scalar.positive"),
                                          resolution_budget).declaration()
    var unused = source.fact("scalar.G7").declaration()
    for mode in range(2):
        var altered = images.copy()
        altered.proofs.clear()
        var changed = False
        for pair in images.proofs:
            if mode == 0 and pair[0].declaration() == unused:
                changed = True
                continue
            if mode == 1 and pair[0].declaration() == positive:
                altered.proofs.append((pair[0], wrong))
                changed = True
            else:
                altered.proofs.append(pair)
        assert_true(changed)
        var before_source = BridgeState(source)
        var before_target = BridgeState(target)
        var budget = Budget(UInt64.MAX)
        var refused = False
        try:
            _ = h2_positive(source, target, base, theorem, altered, name, budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.NO_MATCH if mode == 0 else LibErrorKind.KERNEL)
        assert_true(refused, "all visible axioms and the checked definition equation are required")
        before_source.unchanged(source)
        before_target.unchanged(target)
        _absent(target, name)
        _absent(target, name + ".aliases")


def _measurement_body(source: Session, target: Session, base: Snapshot, theorem: Fact,
                      images: H2Images, name: String, mut budget: Budget) raises -> UInt64:
    var result = h2_positive(source, target, base, theorem, images, name, budget)
    var cost = UInt64.MAX - budget.remaining
    _checked(target, result, images)
    return cost


def _measure(source: Session, target: Session, base: Snapshot, theorem: Fact,
             images: H2Images, name: String) raises -> UInt64:
    var before_source = BridgeState(source)
    var before_target = BridgeState(target)
    var trial = target.transaction()
    var budget = Budget(UInt64.MAX)
    var cost: UInt64
    try:
        cost = _measurement_body(source, target, base, theorem, images, name, budget)
    except e:
        trial.discard()
        raise e
    trial.discard()
    before_source.unchanged(source)
    before_target.unchanged(target)
    assert_true(cost > 1)
    return cost


def _limits(source: Session, target: Session, base: Snapshot, theorem: Fact,
            images: H2Images, name: String, cost: UInt64) raises:
    for mode in range(3):
        var before_source = BridgeState(source)
        var before_target = BridgeState(target)
        var grant = target.work_remaining()
        var budget = Budget(UInt64.MAX if mode == 2 else (UInt64(0) if mode == 0 else cost - 1))
        if mode == 2:
            target.spend(grant - 1)
        var refused = False
        try:
            _ = h2_positive(source, target, base, theorem, images, name, budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.LIMIT)
            if mode == 1:
                assert_true(e.message.startswith("restoring H2 positive_infinity:"),
                            "the measured late refusal occurs after checked Store replay")
        if mode == 2:
            target.add_work(grant - target.work_remaining())
        assert_true(refused)
        before_source.unchanged(source)
        before_target.unchanged(target)
        _absent(target, name)
        _absent(target, name + ".aliases")


def _setup_body(source: Session, target: Session, base: Snapshot, source_profile: _DagProfile,
                mut budget: Budget) raises -> H2Images:
    var natives = h2_natives(target, budget)
    var model = _carrier(target, natives, budget)
    var profile = _DagProfile()
    _model_definitions_into(target, natives, model, profile)
    var wanted = h2_obligations()
    var roots = Dict[String, String]()
    for name in wanted:
        var alias = String("scalar_x82_", name)
        roots[alias] = root_name(alias)
    var obligations = h2_model_obligations(target, model, profile, roots, budget)
    assert_equal(len(obligations), 11, "only the eleven X1 obligations are admitted")
    for i in range(len(wanted)):
        assert_equal(obligations[i][0], wanted[i])
        var provider = target.fact(root_name(String("scalar_x82_", wanted[i])))
        assert_true(target.snapshot_declares(provider.declaration()))
        assert_true(not provider.imported())
        assert_true(not provider.trusted_class_layer())
    var images = h2_images(source, target, base, source_profile, profile, budget)
    assert_equal(len(images.constants), 31, "seventeen primitive and fourteen defined X1/domain operations")
    assert_equal(len(images.proofs), 22, "all eight axioms and fourteen definition equations")
    assert_equal(len(images.types), 1)
    assert_equal(len(images.backward), 71)
    return images^


def _publication_body(source: Session, target: Session, base: Snapshot, theorem: Fact,
                      images: H2Images, name: String, mut budget: Budget) raises -> Fact:
    var result = h2_positive(source, target, base, theorem, images, name, budget)
    _checked(target, result, images)
    assert_equal(source.fact("scalar.positive_infinity").declaration(), theorem.declaration())
    return result


def _exercise(source: Session, target: Session, base: Snapshot, source_profile: _DagProfile, theorem: Fact,
              images: H2Images, final_name: String) raises -> Fact:
    _refusals(source, target, base, source_profile, theorem, images, final_name)
    var cost = _measure(source, target, base, theorem, images, final_name)
    _limits(source, target, base, theorem, images, final_name, cost)
    # Final publication still crosses an outer retention boundary, independently of the measurement trial.
    var publication = target.transaction()
    var retry = Budget(UInt64.MAX)
    var result: Fact
    try:
        result = _publication_body(source, target, base, theorem, images, final_name, retry)
    except e:
        publication.discard()
        raise e
    try:
        return publication.commit(facts=[result]).facts()[0]
    except e:
        if e.kind == LibErrorKind.LIMIT:
            publication.discard()
        raise e


def check(base: Snapshot) raises:
    var budget = Budget(UInt64.MAX)
    var source = Session.open(base, work=UInt64.MAX)
    var target = Session.open(base, work=UInt64.MAX)
    var source_profile = h2_source(source, budget)
    var theorem = source.fact(source_profile.name("positive_infinity"))
    var setup = target.transaction()
    # Published under its original name, as h2_full publishes each theorem (`scalar.<role>`).
    var final_name = String("scalar.positive_infinity")
    var images: H2Images
    try:
        images = _setup_body(source, target, base, source_profile, budget)
    except e:
        setup.discard()
        raise e
    try:
        images = h2_retain_images(setup, images^, budget)
    except e:
        raise _abandon(setup, e^)
    var retained = _exercise(source, target, base, source_profile, theorem, images, final_name)
    assert_equal(target.fact(final_name).declaration(), retained.declaration())
    assert_true(not retained.imported())
    print("checked H2 positive_infinity: one full snapshot; eleven x82 obligations; complete X1/domain images")
    print("checked H2 positive_infinity: actual operations, checked native provenance, refusal and same-name retry")
