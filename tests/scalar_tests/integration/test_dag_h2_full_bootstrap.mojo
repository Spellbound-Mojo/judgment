"""Unconditional Store controls for H-2's complete image catalog and staged checked registrations.

The catalog uses deliberately simple local definitions with the real role names, solely to test all routing and
retention cases. The registration test uses an openly declared toy law basis and checked citations/replay; it does
not call the genuine Scalar recipes or the 35-model wrapper and cannot qualify their mathematical/native gates.
"""
from std.collections import Dict
from std.testing import TestSuite, assert_equal, assert_true
from apn_mojo import Rational
from judgment_core import LiteralValue
from judgment_shell import (
    Expr, Fact, LibError, LibErrorKind, Session, Snapshot, TermView, arrow as dag_arrow,
    exists as dag_exists, exists_intro as _exists_intro, forall as dag_forall,
    interpretation_members as dag_interpretation_members, lambda_ as dag_lambda,
    literal_binding as dag_literal_binding, shared_base as dag_shared_base, view as dag_view,
)
from judgment_store import reuse as dag_reuse
from scalar._dag_classical import _DagProfile
from scalar._dag_x2 import _acu_law_names, _literal_law_names, _schema_target
from scalar._handles import _primitive_names
from scalar_tests.support.bridge_state import BridgeState
from scalar_tests.support.h2_full_images import (
    H2FullAliases, H2FullImages, h2_correspondence_role, h2_definition_roles, h2_full_aliases, h2_full_images,
    h2_operation_roles,
)
from scalar_tests.support.h2_full_setup import h2_full_obligations
from scalar_tests.support.h2_full_stages import h2_register_acu, h2_register_rationals, h2_replay_laws
from scalar_tests.support.h2_positive_setup import h2_obligations
from store.judgment_store.dag_interpret_fixture import _core
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_LITERAL_KIND


def _catalog(d: Session, model: Bool, bad_axiom: Bool = False) raises -> _DagProfile:
    # These Prop-valued test definitions intentionally are not Scalar's mathematical operations.
    var result = _DagProfile()
    var name = String("scalar.model.Scalar" if model else "scalar.Scalar")
    result.record("carrier", name, d.declare_type(name))
    for role in _primitive_names():
        name = String("scalar.", role)
        result.record(role, name, d.symbol(name, d.prop_type()))
    var alpha = d.type_var("scalar.model.ite.a" if model else "scalar.ite.a")
    var x = d.bound_var("catalog.x", alpha)
    for role in h2_definition_roles():
        name = String("scalar.", role)
        var body = dag_lambda(x, x) if role == "ite" else d.true_()
        var defined = d.define(name, body, transparent=False)
        result.record(role, name, defined.equation())
        if model and h2_correspondence_role(role):
            _ = d.prove_step(String("scalar.model.proved.", role, "_choice"), d.cite(defined.equation()))
    var axioms: List[String] = ["G1", "G2", "G3", "G4", "G5", "G6a", "G7", "G6b"]
    for role in axioms:
        if model:
            if bad_axiom and role == "G7":
                _ = d.axiom(String("scalar.model.proved.", role), d.true_())
            else:
                _ = d.prove_step(String("scalar.model.proved.", role), d.truth(d.base()))
        else:
            name = String("scalar.", role)
            result.record(role, name, d.axiom(name, d.true_()))
    return result^


def _absent(d: Session, name: String) raises:
    var absent = False
    try:
        _ = d.fact(name)
    except e:
        absent = e.kind == LibErrorKind.NO_MATCH
    assert_true(absent, String("no partial named fact: ", name))


def _check_generic_ite(d: Session, profile: _DagProfile, formal_name: String, mut budget: Budget) raises:
    var equation = profile.entries[profile.roles["ite"]].fact.value()
    assert_equal(len(equation.type_params()), 1, "an inferred generic equation reports its statement type parameter")
    var formal = d.type_var(formal_name)
    var constant = dag_view(d, d.import_symbol("scalar.ite", [formal]), budget)
    assert_equal(constant.kind(), TermView.CONSTANT)
    assert_equal(constant._constant_id(), equation.declaration(), "generic lookup keeps the captured declaration")
    assert_equal(len(constant.constant()[1]), 1, "the inferred ite scheme still has one type argument")
    assert_equal(constant.constant()[1][0].node(), formal.node())


def test_complete_catalog() raises:
    var definitions = h2_definition_roles()
    var operations = h2_operation_roles()
    # Independent ordered oracle, copied from the old model_cases.mojo check_model expected_names.
    var expected: List[String] = [
        "zero", "one", "plus", "times", "neg", "inv", "pow", "finite", "real", "lt", "le", "indet", "cinf",
        "dinf", "imag", "exp", "log", "nat0", "integer", "ite", "re", "im", "conj", "abs2", "pi", "natural",
        "rational", "positive", "negative", "nonnegative", "ext", "sqrt", "surd", "sin", "cos", "sinh", "cosh",
        "tan", "cot", "sec", "csc", "tanh", "coth", "sech", "csch", "arcsin", "arccos", "arctan", "arccot",
        "arcsec", "arccsc", "arcsinh", "arccosh", "arctanh", "arccoth", "arcsech", "arccsch", "offcut_log",
        "offcut_sqrt", "offcut_arcsin", "offcut_arccos", "offcut_arctan", "offcut_arccot", "offcut_arcsec",
        "offcut_arccsc", "offcut_arcsinh", "offcut_arccosh", "offcut_arctanh", "offcut_arccoth", "offcut_arcsech",
        "offcut_arccsch",
    ]
    assert_equal(len(definitions), 54)
    assert_equal(len(operations), 71)
    assert_equal(operations, expected)
    for i in range(len(definitions)):
        assert_equal(definitions[i], expected[17 + i])
    for i in range(len(expected)):
        assert_equal(h2_correspondence_role(expected[i]), i == 20 or i == 21 or i == 24 or (i >= 33 and i < 57))
    var correspondence = 0
    var seen = Dict[String, Bool]()
    for role in operations:
        assert_true(role not in seen)
        seen[role] = True
        correspondence += Int(h2_correspondence_role(role))
    assert_equal(correspondence, 27)
    var obligations = h2_full_obligations()
    assert_equal(len(obligations), 35)
    var first = h2_obligations()
    var expected_first: List[String] = ["G1", "G2", "G3", "G4", "G5", "G6a", "G7", "G6b",
                                        "re_choice", "im_choice", "pi_choice"]
    assert_equal(first, expected_first)
    for i in range(len(first)):
        assert_equal(obligations[i], first[i])
    for i in range(24):
        assert_equal(obligations[11 + i], String(expected[33 + i], "_choice"))

    var base = _core()
    var source = Session.open(base, work=UInt64.MAX)
    var profile = _catalog(source, False)
    var model_setup = Session.open(base, work=UInt64.MAX)
    var template = _catalog(model_setup, True)
    var model_snapshot = model_setup.seal()
    var target = Session.open(model_snapshot, work=UInt64.MAX)
    var model = _DagProfile.reopen(target, template)
    var budget = Budget(UInt64.MAX)
    _check_generic_ite(source, profile, "scalar.ite.a", budget)
    _check_generic_ite(target, model, "scalar.model.ite.a", budget)
    var other_type = target.declare_type("catalog.other")
    for mode in range(5):
        var changed = model.copy()
        if mode == 0:
            changed.roles["zero"] = -1
        elif mode == 1:
            changed.entries[changed.roles["zero"]].name = "scalar.one"
        elif mode == 2:
            changed.entries[changed.roles["carrier"]].type_ = other_type
        elif mode == 3:
            changed.entries[changed.roles["zero"]].expr = model.entries[model.roles["one"]].expr
        else:
            changed.entries[changed.roles["nat0"]].fact = model.entries[model.roles["integer"]].fact
        var before = BridgeState(target)
        var refused = False
        try:
            _ = h2_full_aliases(target, changed, budget)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "role/name/checked-handle disagreement is refused before alias publication")
        before.unchanged(target)
        _absent(target, "scalar.model.to_image.zero")
    var aliases = h2_full_aliases(target, model, budget)
    assert_equal(len(aliases.aliases), 71)
    assert_equal(len(aliases.forward), 71)
    assert_equal(len(aliases.backward), 71)
    # All generic alias/equation handles survive their own commit.
    var identity = aliases.at("ite")
    var one = target.true_()
    var generic = target.import_symbol("scalar.model.image.ite", [target.prop_type()])
    var actual = target.import_symbol("scalar.ite", [target.prop_type()])
    var equation = aliases.backward[aliases.roles["ite"]][1]
    var step = target.congruence(target.cite(equation, [target.prop_type()]), [target.refl(one)])
    assert_equal(target.convert(step, generic(one) == actual(one)).statement().node(),
                 (generic(one) == actual(one)).node())
    _ = identity.node()
    var zero_node = aliases.at("zero").node()
    var source_equation = profile.entries[profile.roles["nat0"]].fact.value()
    var source_declaration = source_equation.declaration()

    for block_source in [True, False]:
        var scope = source.transaction() if block_source else target.transaction()
        var source_before = BridgeState(source)
        var target_before = BridgeState(target)
        var refused = False
        try:
            _ = h2_full_images(source, target, base, profile, model, aliases, "catalog.image.", budget)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "paired snapshots require both endpoints at top level")
        source_before.unchanged(source)
        target_before.unchanged(target)
        scope.discard()

    var cold = target.snapshot_fact("scalar.model.proved.G1")
    assert_true(Int(cold.declaration()) not in target._state[].tables.fact_rows, "the preexisting fact starts unauthored")
    var before_source = BridgeState(source)
    var before_target = BridgeState(target)
    var source_trial = source.snapshot()
    var target_trial = target.snapshot()
    var measured = Budget(UInt64.MAX)
    var trial_images = h2_full_images(source, target, base, profile, model, aliases, "catalog.image.", measured)
    assert_equal(len(trial_images.constants), 71)
    assert_equal(len(trial_images.proofs), 62)
    assert_equal(len(trial_images.types), 1)
    assert_true(Int(cold.declaration()) in target._state[].tables.fact_rows, "image construction warms the old fact cache")
    var cost = UInt64.MAX - measured.remaining
    target.rollback(target_trial)
    source.rollback(source_trial)
    before_source.unchanged(source)
    before_target.unchanged(target)
    assert_true(cost > 1)
    for grant in [UInt64(0), cost - 1]:
        var short = Budget(grant)
        var refused = False
        try:
            _ = h2_full_images(source, target, base, profile, model, aliases, "catalog.image.", short)
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        assert_true(refused)
        before_source.unchanged(source)
        before_target.unchanged(target)
        assert_true(Int(cold.declaration()) not in target._state[].tables.fact_rows, "full rollback restores the cold cache")
        assert_equal(aliases.at("zero").node(), zero_node, "input alias remains live for retry")
        assert_equal(source_equation.declaration(), source_declaration, "captured source equation remains live")
        _absent(target, "catalog.image.nat0")
    var images = h2_full_images(source, target, base, profile, model, aliases, "catalog.image.", budget)
    assert_equal(len(images.constants), 71)
    assert_equal(len(images.proofs), 62)
    var theorem = source.prove_step("catalog.origin", source.truth(source.base()))
    var wrong = target.prove_step("catalog.wrong", target.truth(target.base()))
    var omitted = source.fact("scalar.G7").declaration()
    var replaced = profile.entries[profile.roles["offcut_arccsch"]].fact.value().declaration()
    assert_equal(images.proofs[53][0].declaration(), replaced,
                 "offcut_arccsch is the final definition image, at index 53")
    for mode in range(2):
        var altered = images.copy()
        altered.proofs.clear()
        var changed = False
        for pair in images.proofs:
            if mode == 0 and pair[0].declaration() == omitted:
                changed = True
                continue
            if mode == 1 and pair[0].declaration() == replaced:
                changed = True
                altered.proofs.append((pair[0], wrong))
            else:
                altered.proofs.append(pair)
        assert_true(changed)
        var source_before = BridgeState(source)
        var target_before = BridgeState(target)
        var refused = False
        try:
            _ = dag_reuse(source, target, base, theorem, "catalog.result", altered.constants, altered.proofs,
                          budget, altered.types)
        except e:
            refused = e.kind == (LibErrorKind.NO_MATCH if mode == 0 else LibErrorKind.KERNEL)
            if mode == 1:
                assert_true(e.message.startswith("interpretation proof image 53: conversion: "),
                            String("the corrupted offcut_arccsch image must fail conversion: ", e.message))
        assert_true(refused, "unused visible obligations are mandatory and checked")
        source_before.unchanged(source)
        target_before.unchanged(target)
        _absent(target, "catalog.result")
    var result = dag_reuse(source, target, base, theorem, "catalog.result", images.constants, images.proofs,
                           budget, images.types)
    assert_equal(result.statement_node(), target.true_().node())
    assert_equal(len(result.axioms()), 0, "validating unused toy images does not invent proof dependencies")

    var bad_target = Session.open(base, work=UInt64.MAX)
    var bad_model = _catalog(bad_target, True, bad_axiom=True)
    _check_generic_ite(bad_target, bad_model, "scalar.model.ite.a", budget)
    var bad_aliases = h2_full_aliases(bad_target, bad_model, budget)
    var bad_before = BridgeState(bad_target)
    var source_before = BridgeState(source)
    var refused = False
    try:
        _ = h2_full_images(source, bad_target, base, profile, bad_model, bad_aliases, "catalog.bad.", budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE and "Scalar axiom" in e.message
    assert_true(refused, "a local axiom under a model-proof name is not model evidence")
    bad_before.unchanged(bad_target)
    source_before.unchanged(source)
    _absent(bad_target, "catalog.bad.nat0")


def _operations(d: Session) raises -> H2FullAliases:
    var roles = Dict[String, Int]()
    var expressions = List[Expr]()
    var names: List[String] = ["zero", "one", "plus", "times", "neg", "inv", "pow", "integer", "lt", "le", "real"]
    for name in names:
        roles[name] = len(expressions)
        expressions.append(d.import_symbol("add" if name == "plus" else "mul" if name == "times" else name))
    return H2FullAliases(d.import_type("int"), roles^, expressions.copy(), expressions^, [], [])


def _acu_axioms(d: Session, t: Expr, op: Expr, unit: Expr, prefix: String) raises:
    var ty = d.import_type("int")
    var x = d.bound_var(prefix + ".x", ty)
    var y = d.bound_var(prefix + ".y", ty)
    var z = d.bound_var(prefix + ".z", ty)
    _ = d.axiom(prefix + ".assoc", dag_forall(x, dag_forall(y, dag_forall(z, op(op(x, y), z) == op(x, op(y, z))))))
    _ = d.axiom(prefix + ".comm", dag_forall(x, dag_forall(y, op(x, y) == op(y, x))))
    _ = d.axiom(prefix + ".unit", dag_forall(x, op(unit, x) == x))


def _law_basis() raises -> Snapshot:
    var d = Session.open(_core(), work=UInt64.MAX)
    var t = d.declare_type("int")
    var unary = dag_arrow(t, t)
    var binary = dag_arrow(t, unary)
    var rel = dag_arrow(t, dag_arrow(t, d.prop_type()))
    var zero = d.symbol("zero", t)
    var one = d.symbol("one", t)
    var add = d.symbol("add", binary)
    var mul = d.symbol("mul", binary)
    _ = d.symbol("neg", unary)
    _ = d.symbol("lt", rel)
    _ = d.symbol("le", rel)
    _ = d.symbol("inv", unary)
    _ = d.symbol("pow", binary)
    _ = d.symbol("integer", dag_arrow(t, d.prop_type()))
    _ = d.symbol("real", dag_arrow(t, d.prop_type()))
    _acu_axioms(d, zero, add, zero, "basis.add")
    _acu_axioms(d, one, mul, one, "basis.mul")
    var operations = _operations(d)
    var bindings = List[Expr]()
    for i in range(10):
        bindings.append(operations.aliases[i])
    var names = _literal_law_names()
    for i in range(len(names)):
        var statement = _schema_target(d, i, t, operations.at("real"), bindings)
        _ = d.axiom(String("basis.", names[i]), statement)
    return d.seal()


def _source_laws(d: Session, rational: Bool) raises -> List[Fact]:
    var names = _literal_law_names() if rational else _acu_law_names()
    var acu: List[String] = ["basis.add.assoc", "basis.add.comm", "basis.add.unit",
                             "basis.mul.assoc", "basis.mul.comm", "basis.mul.unit"]
    var laws = List[Fact]()
    for i in range(len(names)):
        var basis = String("basis.", names[i]) if rational else acu[i]
        laws.append(d.prove_step(String("scalar.", names[i]), d.cite(d.fact(basis))))
    return laws^


def _counts(d: Session, base: Snapshot, mut budget: Budget) raises -> Tuple[Int, Int]:
    var limit = dag_shared_base(d, d, base, budget)
    var acu = 0
    var literal = 0
    for item in dag_interpretation_members(d, limit, False, budget):
        acu += Int(item.kind == DECL_ACU_OPERATOR)
        literal += Int(item.kind == DECL_LITERAL_KIND)
    return (acu, literal)


def _register(d: Session, operations: H2FullAliases, laws: List[Fact], mut budget: Budget) raises LibError:
    _ = h2_register_acu(d, operations.at("plus"), operations.at("zero"), operations.at("times"),
                        operations.at("one"), laws, budget)


def _missing_registration(source: Session, target: Session, base: Snapshot, earlier: Fact,
                            word: String, mut budget: Budget) raises:
    var source_before = BridgeState(source)
    var target_before = BridgeState(target)
    var refused = False
    try:
        _ = dag_reuse(source, target, base, earlier, "toy.retry", [], [], budget)
    except e:
        refused = e.kind == LibErrorKind.NO_MATCH and word in e.message
    assert_true(refused, "even an earlier theorem validates the entire current source signature")
    source_before.unchanged(source)
    target_before.unchanged(target)
    _absent(target, "toy.retry")


def test_staged_registrations() raises:
    var base = _law_basis()
    var source = Session.open(base, work=UInt64.MAX)
    var target = Session.open(base, work=UInt64.MAX)
    var source_ops = _operations(source)
    var target_ops = _operations(target)
    var images = H2FullImages([], [], [])
    var budget = Budget(UInt64.MAX)
    var earlier = source.prove_step("toy.earlier", source.truth(source.base()))
    var source_acu = _source_laws(source, False)
    assert_equal(_counts(source, base, budget), (0, 0))
    assert_equal(_counts(target, base, budget), (0, 0))
    var missing = source_acu.copy()
    _ = missing.pop()
    var before = BridgeState(target)
    var refused = False
    try:
        _ = h2_replay_laws(source, target, base, target_ops, images, missing, False, "toy.acu.", budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    before.unchanged(target)
    var source_before_short = BridgeState(source)
    var short = Budget(0)
    refused = False
    try:
        _ = h2_replay_laws(source, target, base, target_ops, images, source_acu, False, "toy.acu.", short)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    source_before_short.unchanged(source)
    before.unchanged(target)
    _absent(target, "toy.acu.plus_assoc")
    var target_acu = h2_replay_laws(source, target, base, target_ops, images, source_acu, False, "toy.acu.", budget)
    assert_equal(len(target_acu), 6)
    assert_equal(_counts(source, base, budget), (0, 0))
    assert_equal(_counts(target, base, budget), (0, 0))
    var premature = source.transaction()
    _register(source, source_ops, source_acu, budget)
    _missing_registration(source, target, base, earlier, "ACU", budget)
    premature.discard()
    # An invalid last law refuses the second registration and rolls back the first as well.
    var bad = target_acu.copy()
    bad[5] = target_acu[0]
    before = BridgeState(target)
    refused = False
    try:
        _register(target, target_ops, bad, budget)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    before.unchanged(target)
    var saved_work = target.work_remaining()
    target.spend(saved_work - 1)
    refused = False
    try:
        _register(target, target_ops, target_acu, budget)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    target.add_work(saved_work - target.work_remaining())
    assert_true(refused)
    before.unchanged(target)
    _register(target, target_ops, target_acu, budget)
    _register(source, source_ops, source_acu, budget)
    assert_equal(_counts(source, base, budget), (2, 0))
    assert_equal(_counts(target, base, budget), (2, 0))
    _ = dag_reuse(source, target, base, earlier, "toy.retry", [], [], budget)

    var source_literals = _source_laws(source, True)
    var target_literals = h2_replay_laws(source, target, base, target_ops, images, source_literals, True,
                                         "toy.literal.", budget)
    assert_equal(len(target_literals), 24)
    assert_equal(_counts(source, base, budget), (2, 0))
    assert_equal(_counts(target, base, budget), (2, 0))
    # The next missing-correspondence refusal has its own still-unpublished destination.
    var second = source.prove_step("toy.second", source.truth(source.base()))
    var trial_target = target.transaction()
    var trial_source = source.transaction()
    _ = h2_register_rationals(source, source_ops, source_literals, "toy.source.rationals", budget)
    var target_before = BridgeState(target)
    var source_before = BridgeState(source)
    refused = False
    try:
        _ = dag_reuse(source, target, base, second, "toy.kind_retry", [], [], budget)
    except e:
        refused = e.kind == LibErrorKind.NO_MATCH and "literal" in e.message
    assert_true(refused)
    source_before.unchanged(source)
    target_before.unchanged(target)
    _absent(target, "toy.kind_retry")
    trial_source.discard()
    trial_target.discard()
    var target_kind = h2_register_rationals(target, target_ops, target_literals, "toy.target.rationals", budget)
    var source_kind = h2_register_rationals(source, source_ops, source_literals, "toy.source.rationals", budget)
    assert_equal(_counts(source, base, budget), (2, 1))
    assert_equal(_counts(target, base, budget), (2, 1))
    var binding = dag_literal_binding(target, target_kind.declaration(), budget)
    assert_equal(len(binding.operations), 10)
    assert_equal(binding.domain.value().node(), target_ops.at("real").node())
    _ = dag_reuse(source, target, base, second, "toy.kind_retry", [], [], budget)
    var value = source.literal(source_kind, LiteralValue(Rational(-3, 2)))
    var x = source.bound_var("toy.witness", source_ops.carrier)
    var proof = _exists_intro(source, source.base(), x, x == value, value, source.refl(value))
    var theorem = source.prove_step("toy.retained", proof)
    var moved = dag_reuse(source, target, base, theorem, "toy.retained.target", [], [], budget)
    var expected_value = target.literal(target_kind, LiteralValue(Rational(-3, 2)))
    var y = target.bound_var("toy.expected", target_ops.carrier)
    assert_equal(moved.statement_node(), dag_exists(y, y == expected_value).node())
    assert_equal(dag_view(target, expected_value, budget).kind(), TermView.LITERAL)
    assert_equal(len(target.cite(moved).hypotheses()), 0)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
