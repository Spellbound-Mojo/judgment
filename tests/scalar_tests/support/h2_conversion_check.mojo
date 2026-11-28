"""Mandatory checked-native first conversion case: genuine Scalar INV(2), plain 1/2, actual model certificate.

One fully checked native B is shared. The genuine unit law is replayed before source Scalar registrations;
target never registers Scalar aliases. This is not general post-registration replay or the full 382 gate.
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from apn_mojo import Rational
from judgment_core import LiteralValue
from judgment_shell import (
    Declaration, DependencyClass, Expr, Fact, LibErrorKind, Session, Snapshot, TermView,
    forall as dag_forall, interpretation_members as dag_interpretation_members,
    literal_identity as dag_literal_identity, read_equality, shared_base as dag_shared_base, view as dag_view,
)
from scalar_tests.support.judgment_mathlib import root_name
from scalar._dag_classical import _DagProfile
from scalar._dag_x2 import _literal_law_names
from scalar_tests.support.bridge_state import BridgeState
from scalar_tests.support.h2_conversion_case import (
    h2_case_model, h2_case_plain_target, h2_case_replay_unit, h2_case_return, h2_case_source_fold,
    h2_case_source_kind, h2_case_source_laws,
)
from scalar_tests.support.h2_full_images import H2FullAliases, H2FullImages, h2_full_aliases, h2_full_images
from scalar_tests.support.h2_full_stages import h2_source_acu_laws
from scalar_tests.support.h2_positive_setup import h2_obligations
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_AXIOM, DECL_LITERAL_KIND, DECL_PROVEN


def _absent(d: Session, name: String) raises:
    var refused = False
    try:
        _ = d.fact(name)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.NO_MATCH)
    assert_true(refused, "a refused conversion trial publishes no prefix")


def _provenance(fact: Fact) raises:
    assert_true(not fact.imported())
    assert_true(not fact.trusted_class_layer())
    for dependency in fact.dependencies():
        assert_true(dependency.cls != DependencyClass.IMPORTED_STATEMENT)
    for axiom in fact.axioms():
        assert_true(not axiom.startswith("scalar."), "target evidence discharges the source Scalar axioms")


def _target_catalog(source: Session, target: Session, base: Snapshot) raises:
    var budget = Budget(UInt64.MAX)
    var limit = dag_shared_base(source, target, base, budget)
    var axioms = 0
    var acu = 0
    var literals = 0
    for declaration in dag_interpretation_members(target, limit, False, budget):
        axioms += Int(declaration.kind == DECL_AXIOM)
        acu += Int(declaration.kind == DECL_ACU_OPERATOR)
        literals += Int(declaration.kind == DECL_LITERAL_KIND)
    assert_equal(axioms, 0, "no new target axiom, including a renamed equality axiom")
    assert_equal(acu, 0, "no target Scalar ACU registration")
    assert_equal(literals, 0, "no target Scalar literal registration")


def _early_refusals(source: Session, target: Session, base: Snapshot, profile: _DagProfile,
                     model: _DagProfile, theorem: Fact, images: H2FullImages,
                     aliases: H2FullAliases, name: String) raises:
    var unused = source.fact(profile.name("G7")).declaration()
    var wrong_unit = source.fact(profile.name("plus_unit"))
    var source_inv = source.import_symbol(profile.name("inv")).node()
    for mode in range(5):
        var altered = images.copy()
        var selected_profile = profile.copy()
        var candidate = theorem
        var changed = False
        if mode == 0:
            altered.proofs.clear()
            for pair in images.proofs:
                if pair[0].declaration() == unused:
                    changed = True
                else:
                    altered.proofs.append(pair)
        elif mode == 1:
            for i in range(len(altered.constants)):
                if altered.constants[i][0].node() == source_inv:
                    altered.constants[i] = (altered.constants[i][0], aliases.at("neg"))
                    changed = True
        elif mode == 2:
            candidate = wrong_unit
            changed = True
        elif mode == 3:
            # Still-live target model handles must not supply a source profile, even with familiar role names.
            selected_profile = model.copy()
            changed = True
        else:
            selected_profile.entries[selected_profile.roles["times"]].expr = (
                profile.entries[profile.roles["plus"]].expr)
            changed = True
        assert_true(changed)
        var before_source = BridgeState(source)
        var before_target = BridgeState(target)
        var budget = Budget(UInt64.MAX)
        var refused = False
        try:
            _ = h2_case_replay_unit(source, target, base, selected_profile, candidate, altered, name, budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.NO_MATCH if mode == 0 else (
                         LibErrorKind.KERNEL if mode == 1 else (
                         LibErrorKind.WRONG_KERNEL if mode == 3 else LibErrorKind.SHAPE)))
            if mode == 2:
                assert_true(e.message.startswith("conversion case requires the exact source left-unit law"))
            elif mode == 4:
                assert_true(e.message.startswith("conversion source symbol name resolves to another captured handle"))
        assert_true(refused)
        before_source.unchanged(source)
        before_target.unchanged(target)
        _absent(target, name)
    # The caller next retries this exact name with all original images, before advancing source registrations.


def _checked(target: Session, fact: Fact, aliases: H2FullAliases, unit: Fact) raises:
    var one = aliases.actual("one")
    var two = aliases.actual("plus")(one, one)
    var inverse = aliases.actual("inv")(two)
    var half = aliases.actual("times")(one, inverse)
    var expected = inverse == half
    assert_equal(fact.statement_node(), expected.node(), "independent C-6 actual-operation formula")
    var step = target.cite(fact)
    var equation = read_equality(step)
    assert_equal(equation.left.node(), inverse.node())
    assert_equal(equation.right.node(), half.node())
    assert_equal(len(step.hypotheses()), 0)
    target._require_step_scope(step, target.base())
    var found_unit = False
    for dependency in fact.dependencies():
        found_unit = found_unit or dependency.declaration == unit.declaration()
    assert_true(found_unit, "the actual certificate retains its early checked source-unit replay")
    _provenance(fact)


def _late_refusals(source: Session, target: Session, base: Snapshot, profile: _DagProfile,
                    kind: Declaration, stale_kind: Declaration, operation: Expr, two: Expr,
                    half: Expr, aliases: H2FullAliases, unit: Fact, name: String) raises:
    var wrong_operation = source.import_symbol(profile.name("neg"))
    var foreign_equation = source.fact(profile.name("times_unit"))
    var one_index = aliases.roles["one"]
    var temporary = target.transaction()
    var stale_equation = target.prove_step("h2.conversion.temporary", target.cite(aliases.backward[one_index][1]))
    var stale_id = stale_equation.declaration()
    temporary.discard()
    var replacement = target.prove_step("h2.conversion.temporary", target.cite(aliases.backward[one_index][1]))
    assert_equal(replacement.declaration(), stale_id, "same row reuse does not revive a discarded equation")
    for mode in range(6):
        var selected_kind = stale_kind if mode == 0 else kind
        var selected_operation = wrong_operation if mode == 1 else operation
        var selected_two = half if mode == 2 else two
        var equations = aliases.backward.copy()
        if mode == 3:
            equations[one_index] = (aliases.at("one"), aliases.backward[aliases.roles["zero"]][1])
        elif mode == 4:
            equations[one_index] = (aliases.at("one"), foreign_equation)
        elif mode == 5:
            equations[one_index] = (aliases.at("one"), stale_equation)
        var before_source = BridgeState(source)
        var before_target = BridgeState(target)
        var budget = Budget(UInt64.MAX)
        var refused = False
        try:
            _ = h2_case_return(source, target, base, profile, selected_kind, selected_operation, selected_two,
                                half, aliases, unit, equations, name, budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.KERNEL if mode == 0 or mode == 5 else (
                         LibErrorKind.WRONG_KERNEL if mode == 4 else LibErrorKind.SHAPE))
        assert_true(refused)
        before_source.unchanged(source)
        before_target.unchanged(target)
        _absent(target, name)

    # A live kind belongs to its source even when the receiving session shares native B. This reaches the
    # authenticated kind port before consulting the mismatching profile or operands; no fake kind is needed.
    var before_target = BridgeState(target)
    var budget = Budget(UInt64.MAX)
    var foreign_refused = False
    try:
        h2_case_source_fold(target, profile, kind, operation, two, half, budget)
    except e:
        foreign_refused = True
        assert_equal(e.kind, LibErrorKind.WRONG_KERNEL)
    assert_true(foreign_refused)
    before_target.unchanged(target)


def _measurement_body(source: Session, target: Session, base: Snapshot, profile: _DagProfile,
                        kind: Declaration, operation: Expr, two: Expr, half: Expr,
                        aliases: H2FullAliases, unit: Fact, name: String, mut budget: Budget) raises -> UInt64:
    var fact = h2_case_return(source, target, base, profile, kind, operation, two, half,
                              aliases, unit, aliases.backward, name, budget)
    var cost = UInt64.MAX - budget.remaining
    _checked(target, fact, aliases, unit)
    return cost


def _measure(source: Session, target: Session, base: Snapshot, profile: _DagProfile,
               kind: Declaration, operation: Expr, two: Expr, half: Expr,
               aliases: H2FullAliases, unit: Fact, name: String) raises -> UInt64:
    var source_snapshot = source.snapshot()
    var target_snapshot = target.snapshot()
    var before_source = BridgeState(source)
    var before_target = BridgeState(target)
    var budget = Budget(UInt64.MAX)
    var cost: UInt64
    try:
        cost = _measurement_body(source, target, base, profile, kind, operation, two, half,
                                   aliases, unit, name, budget)
    except e:
        source.rollback(source_snapshot)
        target.rollback(target_snapshot)
        raise e
    source.rollback(source_snapshot)
    target.rollback(target_snapshot)
    before_source.unchanged(source)
    before_target.unchanged(target)
    assert_true(cost > 2)
    return cost


def _limits(source: Session, target: Session, base: Snapshot, profile: _DagProfile,
              kind: Declaration, operation: Expr, two: Expr, half: Expr,
              aliases: H2FullAliases, unit: Fact, name: String, cost: UInt64) raises:
    for mode in range(4):
        var before_source = BridgeState(source)
        var before_target = BridgeState(target)
        var grant = target.work_remaining()
        var amount = UInt64(0) if mode == 0 else cost // 2 if mode == 1 else cost - 1
        var budget = Budget(UInt64.MAX if mode == 3 else amount)
        if mode == 3:
            target.spend(grant)
        var refused = False
        try:
            _ = h2_case_return(source, target, base, profile, kind, operation, two, half,
                                aliases, unit, aliases.backward, name, budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.LIMIT)
            if mode == 2:
                assert_true(e.message.startswith("retaining H2 conversion certificate:"),
                            "cost minus one reaches the final caller charge, after actual return")
        if mode == 3:
            target.add_work(grant - target.work_remaining())
        assert_true(refused)
        before_source.unchanged(source)
        before_target.unchanged(target)
        _absent(target, name)
    # The session-zero case is opening refusal, not a claim of adoption-LIMIT coverage.


def check(base: Snapshot) raises:
    var budget = Budget(UInt64.MAX)
    var source = Session.open(base, work=UInt64.MAX)
    var target = Session.open(base, work=UInt64.MAX)
    var roots = Dict[String, String]()
    for role in h2_obligations():
        var alias = String("scalar_x82_", role)
        roots[alias] = root_name(alias)
    var model = h2_case_model(target, roots, budget)
    for role in h2_obligations():
        var provider = target.fact(root_name(String("scalar_x82_", role)))
        var obligation = target.fact(String("scalar.model.proved.", role))
        assert_true(target.snapshot_declares(provider.declaration()))
        _provenance(provider)
        _provenance(obligation)
        var found = False
        for dependency in obligation.dependencies():
            found = found or dependency.declaration == provider.declaration()
        assert_true(found)
    print("H2 conversion: genuine model and eleven checked x82 obligations retained")

    var profile = h2_source_acu_laws(source, budget)
    var aliases = h2_full_aliases(target, model, budget)
    var images = h2_full_images(source, target, base, profile, model, aliases, "h2.conversion.image.", budget)
    assert_equal(len(images.constants), 25)
    assert_equal(len(images.proofs), 16)
    assert_equal(len(images.types), 1)
    assert_equal(len(aliases.aliases), 71)
    assert_equal(len(aliases.backward), 71)
    var theorem = source.fact(profile.name("times_unit"))
    var unit_name = String("h2.conversion.unit")
    _early_refusals(source, target, base, profile, model, theorem, images, aliases, unit_name)
    var unit = h2_case_replay_unit(source, target, base, profile, theorem, images, unit_name, budget)
    var x = target.bound_var("h2.conversion.check.x", aliases.carrier)
    var expected_unit = dag_forall(x, aliases.at("times")(aliases.at("one"), x) == x)
    assert_equal(unit.statement_node(), expected_unit.node())
    assert_equal(len(target.cite(unit).hypotheses()), 0)
    _provenance(unit)
    _target_catalog(source, target, base)
    print("H2 conversion: genuine times_unit replayed before source registrations; complete X1 images checked")

    profile = h2_case_source_laws(source, profile^, budget)
    var names = _literal_law_names()
    assert_equal(len(names), 24)
    var law_ids = List[UInt32]()
    for name in names:
        law_ids.append(source.fact(profile.name(name)).declaration())
    var before_kind = source.snapshot()
    var stale_kind = h2_case_source_kind(source, profile, budget)
    var kind_id = dag_literal_identity(source, stale_kind, budget)
    source.rollback(before_kind)
    var kind = h2_case_source_kind(source, profile, budget)
    assert_equal(dag_literal_identity(source, kind, budget), kind_id, "kind row reuse preserves generation refusal")
    var two = source.literal(kind, LiteralValue(Rational(2, 1)))
    var half = source.literal(kind, LiteralValue(Rational(1, 2)))
    var inv = source.import_symbol(profile.name("inv"))
    h2_case_source_fold(source, profile, kind, inv, two, half, budget)
    var folded = inv(two)
    var inspected = dag_view(source, folded, budget)
    assert_equal(inspected.kind(), TermView.LITERAL)
    assert_true(inspected.literal()[0].same_as(kind))
    assert_true(inspected.literal()[1].value().rational() == Rational(1, 2))
    assert_equal(folded.node(), half.node(), "actual registered INV(2), not only a True equality")
    for i in range(len(names)):
        assert_equal(source.fact(profile.name(names[i])).declaration(), law_ids[i])
    var limit = dag_shared_base(source, target, base, budget)
    var source_acu = 0
    var source_kinds = 0
    var literal_proofs = 0
    for declaration in dag_interpretation_members(source, limit, False, budget):
        source_acu += Int(declaration.kind == DECL_ACU_OPERATOR)
        source_kinds += Int(declaration.kind == DECL_LITERAL_KIND)
        if declaration.name.startswith("scalar.literal_"):
            assert_equal(declaration.kind, DECL_PROVEN)
            literal_proofs += 1
    assert_equal(source_acu, 2)
    assert_equal(source_kinds, 1)
    assert_equal(literal_proofs, 24)
    print("H2 conversion: source-only ACU/24 checked laws/kind; exact INV(2) = lit(1/2)")

    var name = String("scalar.model.conversion.inv_two")
    _late_refusals(source, target, base, profile, kind, stale_kind, inv, two, half, aliases, unit, name)
    var cost = _measure(source, target, base, profile, kind, inv, two, half, aliases, unit, name)
    _limits(source, target, base, profile, kind, inv, two, half, aliases, unit, name, cost)
    var retry = Budget(UInt64.MAX)
    var result = h2_case_return(source, target, base, profile, kind, inv, two, half,
                                aliases, unit, aliases.backward, name, retry)
    assert_equal(result.declaration(), target.fact(name).declaration(), "returned Fact survives its owning commit")
    _checked(target, result, aliases, unit)
    _target_catalog(source, target, base)
    h2_case_plain_target(source, target, base, budget)
    assert_equal(dag_literal_identity(source, kind, budget), kind_id)
    print("H2 conversion: independent binary 1/2 certificate returned to actual model operations")
    print("H2 conversion: no new target axioms/registrations; provenance, owner/stale/LIMIT rollback and retry")
    print("H2 qualification is one staged conversion instance, not general elimination or the 382-theorem gate")
