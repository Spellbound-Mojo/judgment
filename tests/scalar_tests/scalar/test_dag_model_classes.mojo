"""Unconditional H-8 assembler preflight and rollback controls, with no claimed model G proof.

The real conservative model is built over checked stub signatures. Its eight candidate providers prove only True:
these are deliberately wrong inputs, never evidence that the stub satisfies G1–G6b. Whole-input checks precede the
expected G1 target refusal. Genuine eight-output/14-declaration success, late construction/admission refusals and
unchanged native sum.swap belong to the mandatory checked-library probe, reusing live H2 model obligations.
"""
from std.testing import TestSuite, assert_equal, assert_true
from termbank import Budget
from judgment_shell import (
    Class, Fact, LibErrorKind, Session, Step, TypeConstructor, arrow as dag_arrow,
)
from scalar._dag_classical import _DagProfile, _dag_build_classical
from scalar._dag_model_carrier import _DagModelCarrier, _carrier
from scalar._dag_model_classes import _classes_classical, _classes_fact, _classes_step, _dag_admit_model_classes
from scalar._dag_model_definitions import _model_definitions_into
from scalar._dag_natives import _DagNatives
from scalar_tests.support.bridge_inputs import stub_bridge_natives
from scalar_tests.support.bridge_state import BridgeState
from scalar_tests.support.native_statement import _StatementOnly


def _session() raises -> Session:
    return Session(work=1_000_000_000)


@fieldwise_init
struct _Fixture(Copyable, Movable):
    var model: _DagModelCarrier
    var profile: _DagProfile
    var natives: _DagNatives
    var wrong_g: List[Tuple[String, Fact]]


def _fixture(d: Session) raises -> _Fixture:
    _ = _dag_build_classical(d)
    var natives = stub_bridge_natives(d)
    var budget = Budget(UInt64.MAX)
    var model = _carrier(d, natives, budget)
    var profile = _DagProfile()
    _model_definitions_into(d, natives, model, profile)
    # The stub operations used to PREPARE the model are ordinary definitions. Class assembly instead requires
    # formal overloaded heads. Separate, unused formal heads let these control cases reach exact G validation.
    var alpha = d.type_var("test.classes.a")
    var binary = dag_arrow(alpha, dag_arrow(alpha, alpha))
    var roles: List[String] = ["Groups.plus_class.plus", "Groups.zero_class.zero",
                                "Groups.times_class.times", "Groups.one_class.one"]
    for i in range(4):
        var name = String("test.classes.operation.", i)
        _ = d.symbol(name, binary if i % 2 == 0 else alpha, overloaded=True)
        natives.add("constant", roles[i], name)
    for role in [String("Groups.comm_monoid_add"), String("Groups.comm_monoid_mult")]:
        var name = String("test.classes.", role)
        var builder = d.class_(name)
        _ = builder.type_var(String(name, ".a"))
        _ = builder.finish(d.true_())
        natives.add("class", role, name)
    var wrong_g = List[Tuple[String, Fact]]()
    for name in [String("G1"), String("G2"), String("G3"), String("G4"), String("G5"), String("G6a"),
                 String("G7"), String("G6b")]:
        wrong_g.append((name, d.prove_step(String("test.not_model.", name), d.truth(d.base()))))
    return _Fixture(model^, profile^, natives^, wrong_g^)


def _no_outputs(d: Session) raises:
    for name in [String("plus_assoc"), String("plus_comm"), String("plus_unit"), String("times_assoc"),
                 String("times_comm"), String("times_unit"), String("comm_monoid_add"), String("comm_monoid_mult")]:
        var refused = False
        try:
            _ = d.fact(String("scalar.model.classes.", name))
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.NO_MATCH)
        assert_true(refused, "no output prefix survives refusal")


def _refused(d: Session, fixture: _Fixture, profile: _DagProfile, natives: _DagNatives,
              candidates: List[Tuple[String, Fact]], kind: LibErrorKind, message: String = "",
              allowance: UInt64 = UInt64.MAX) raises -> UInt64:
    var before = BridgeState(d)
    var order = profile.order.copy()
    var roles = profile.roles.copy()
    var budget = Budget(allowance)
    var refused = False
    try:
        _ = _dag_admit_model_classes(d, fixture.model, profile, natives, candidates, budget)
    except e:
        refused = True
        assert_equal(e.kind, kind)
        assert_true(e.message.startswith(message), String("refusal stage: ", e.message))
    assert_true(refused)
    before.unchanged(d)
    assert_equal(profile.order, order, "borrowed role order is unchanged")
    assert_equal(len(profile.roles), len(roles))
    for role in roles.items():
        assert_equal(profile.roles[role.key], role.value)
    _ = d.refl(fixture.model.fin.symbol())
    _ = d.refl(fixture.model.subset.abstraction())
    _no_outputs(d)
    return allowance - budget.remaining


def _wrong_target(d: Session, fixture: _Fixture) raises -> UInt64:
    return _refused(d, fixture, fixture.profile, fixture.natives, fixture.wrong_g, LibErrorKind.NO_MATCH,
                    "G1 does not prove the exact target")


def test_whole_g_preflight_and_same_session_retry() raises:
    var d = _session()
    var fixture = _fixture(d)
    var short = fixture.wrong_g.copy()
    _ = short.pop()
    _ = _refused(d, fixture, fixture.profile, fixture.natives, short, LibErrorKind.SHAPE,
                 "model classes require exactly eight")
    var duplicate = fixture.wrong_g.copy()
    duplicate[7] = duplicate[6]
    _ = _refused(d, fixture, fixture.profile, fixture.natives, duplicate, LibErrorKind.SHAPE,
                 "model G providers must have the exact ordered roles")
    var reordered = fixture.wrong_g.copy()
    reordered[0] = fixture.wrong_g[1]
    reordered[1] = fixture.wrong_g[0]
    _ = _refused(d, fixture, fixture.profile, fixture.natives, reordered, LibErrorKind.SHAPE)
    # Check the unused last provider before target G1; none of these attempts can reach a mathematical G proof.
    var bad = fixture.wrong_g.copy()
    bad[7] = ("G6b", d.axiom("test.not_proven", d.true_()))
    _ = _refused(d, fixture, fixture.profile, fixture.natives, bad, LibErrorKind.SHAPE,
                 "a model G provider must be a monomorphic checked theorem")
    var generic = d.theorem("test.generic_unused_header")
    _ = generic.type_var("unused")
    generic.goal(d.true_())
    generic.exact(d.truth(d.base()))
    bad[7] = ("G6b", generic.finish())
    _ = _refused(d, fixture, fixture.profile, fixture.natives, bad, LibErrorKind.SHAPE,
                 "a model G provider must be a monomorphic checked theorem")
    var imported = d.import_theorem(_StatementOnly(), "test.statement")
    bad[7] = ("G6b", imported)
    _ = _refused(d, fixture, fixture.profile, fixture.natives, bad, LibErrorKind.SHAPE)
    bad[7] = ("G6b", d.prove_step("test.imported_provider", d.cite(imported)))
    _ = _refused(d, fixture, fixture.profile, fixture.natives, bad, LibErrorKind.SHAPE,
                 "the model G provider uses a trusted statement")
    var scalar_axiom = d.axiom("scalar.poison", d.true_())
    bad[7] = ("G6b", d.prove_step("test.scalar_provider", d.cite(scalar_axiom)))
    _ = _refused(d, fixture, fixture.profile, fixture.natives, bad, LibErrorKind.SHAPE,
                 "the model G provider depends on a Scalar axiom")
    var other = _session()
    bad[7] = ("G6b", other.prove_step("test.foreign", other.truth(other.base())))
    _ = _refused(d, fixture, fixture.profile, fixture.natives, bad, LibErrorKind.WRONG_KERNEL)
    var child = d.transaction()
    var stale = d.prove_step("test.stale", d.truth(d.base()))
    child.discard()
    bad[7] = ("G6b", stale)
    _ = _refused(d, fixture, fixture.profile, fixture.natives, bad, LibErrorKind.KERNEL)
    _ = _wrong_target(d, fixture)
    _ = _wrong_target(d, fixture)


def test_exact_role_identity_and_native_preflight() raises:
    var d = _session()
    var fixture = _fixture(d)
    # Live, same-kind names and handles are individually valid; they must still designate the same declaration.
    for names in [(String("plus"), String("times")), (String("re"), String("im")),
                  (String("sin"), String("cos"))]:
        var bad = fixture.profile.copy()
        var index = bad.roles[names[0]]
        bad.entries[index].name = bad.name(names[1])
        _ = _refused(d, fixture, bad, fixture.natives, fixture.wrong_g, LibErrorKind.SHAPE,
                     "a model constant name" if names[0] == "plus" else "a model definition name")
    var carrier = fixture.profile.copy()
    var other = d.declare_type("test.other_carrier")
    carrier.entries[carrier.roles["carrier"]].type_ = other
    carrier.entries[carrier.roles["carrier"]].name = "test.other_carrier"
    _ = _refused(d, fixture, carrier, fixture.natives, fixture.wrong_g, LibErrorKind.SHAPE,
                 "the profile has another model carrier")
    var bad_type_name = fixture.profile.copy()
    bad_type_name.entries[bad_type_name.roles["carrier"]].name = "test.other_carrier"
    _ = _refused(d, fixture, bad_type_name, fixture.natives, fixture.wrong_g, LibErrorKind.SHAPE,
                 "a model type name resolves to another handle")
    var native = fixture.natives.copy()
    native.add("constant", "Groups.plus_class.plus", fixture.profile.name("plus"))
    _ = _refused(d, fixture, fixture.profile, native, fixture.wrong_g, LibErrorKind.SHAPE)
    native = fixture.natives.copy()
    native.add("class", "Groups.comm_monoid_mult", "test.missing_class")
    _ = _refused(d, fixture, fixture.profile, native, fixture.wrong_g, LibErrorKind.NO_MATCH)
    _ = d.prove_step("scalar.model.classes.annotation", d.truth(d.base()))
    _ = _wrong_target(d, fixture)
    # Exact output names are reserved, while the unrelated annotation above is harmless.
    var scope = d.transaction()
    _ = d.prove_step("scalar.model.classes.plus_assoc", d.truth(d.base()))
    var before = BridgeState(d)
    var budget = Budget(UInt64.MAX)
    var refused = False
    try:
        _ = _dag_admit_model_classes(d, fixture.model, fixture.profile, fixture.natives, fixture.wrong_g, budget)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.SHAPE)
        assert_true(e.message.startswith("a model class output name is already declared"))
    assert_true(refused)
    before.unchanged(d)
    scope.discard()
    _ = _wrong_target(d, fixture)


def test_classical_scalar_ancestor_guard() raises:
    # Exercise the same whole-input guard directly: no model construction or G fabrication is needed to show
    # that a same-named checked classical provider cannot hide a Scalar axiom ancestor.
    for poisoned in [String("choice"), String("excluded_middle")]:
        var d = _session()
        var constructor = d.type_constructor("test.Carrier", 0)
        var poison = d.axiom("scalar.hidden", d.true_())
        for role in [String("choice"), String("excluded_middle")]:
            var proof = d.cite(poison) if role == poisoned else d.truth(d.base())
            _ = d.prove_step(String("classical.", role), proof)
        var adapter = _DagProfile()
        var budget = Budget(UInt64.MAX)
        var refused = False
        try:
            _classes_classical(d, adapter, constructor, budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.SHAPE)
            assert_true("depends on a Scalar axiom" in e.message)
        assert_true(refused)


def _empty_instance(d: Session, constructor: TypeConstructor, class_: Class,
                     name: String) raises -> Step:
    # Checked evidence for this fixture's empty class. The model carrier case uses the actual subset constructor,
    # not a same-named ordinary type; no G proposition is assumed or fabricated.
    var carrier = constructor.apply([])
    var base = d.base()
    var equation = d.congruence(class_.definition_at(carrier), [d.eq_refl(base, class_.token(carrier))])
    equation = d.convert(equation, class_.membership(carrier) == d.true_())
    var witness = d.prove_step(name, d.eq_mp(d.eq_sym(equation), d.truth(base)))
    d.instance(constructor, List[List[Class]](), class_, witness)
    return d.of_class(carrier, class_)


def test_exact_carrier_instance_ancestry_and_unrelated_later_instance() raises:
    var d = _session()
    var fixture = _fixture(d)
    var constructor = fixture.model.subset.constructor()
    var class_ = d.import_class(fixture.natives.full("class", "Groups.comm_monoid_add"))
    # Both this type and its instance are later than the model carrier. Genuine unrelated instance dependencies
    # remain allowed through completed-Step/Fact checks and all eight G-provider preflights.
    var unrelated = d.type_constructor("test.Unrelated", 0)
    var other_instance = _empty_instance(d, unrelated, class_, "test.other_witness")
    assert_true(other_instance.depends_on_instance_of(unrelated))
    assert_true(not other_instance.depends_on_instance_of(constructor))
    var other_step = d.and_left(d.and_intro(d.truth(d.base()), other_instance))
    var other_fact = d.prove_step("test.other_provider", other_step)
    var budget = Budget(UInt64.MAX)
    _classes_step(d, d.base(), other_step, constructor, "the unrelated completed step", budget)
    _classes_fact(d, other_fact, constructor, "the unrelated completed fact", budget)
    var candidates = fixture.wrong_g.copy()
    candidates[7] = ("G6b", other_fact)
    _ = _refused(d, fixture, fixture.profile, fixture.natives, candidates, LibErrorKind.NO_MATCH,
                 "G1 does not prove the exact target")
    # A PROVEN wrapper does not hide an instance for this exact subset constructor. The unused last provider
    # must be rejected before target G1, while every unsuccessful attempt leaves its caller's rows unchanged.
    var own_instance = _empty_instance(d, constructor, class_, "test.own_witness")
    assert_true(own_instance.depends_on_instance_of(constructor))
    var own_step = d.and_left(d.and_intro(d.truth(d.base()), own_instance))
    var first = d.prove_step("test.own_provider", own_step)
    var wrapped = d.prove_step("test.own_wrapped_provider", d.cite(first))
    var cited = d.cite(wrapped)
    assert_true(cited.depends_on_instance_of(constructor))
    candidates[7] = ("G6b", wrapped)
    _ = _refused(d, fixture, fixture.profile, fixture.natives, candidates, LibErrorKind.SHAPE,
                 "the model G provider depends on an instance of the model carrier")
    for fact_path in [False, True]:
        var before = BridgeState(d)
        var scope = d.transaction()
        var refused = False
        try:
            if fact_path:
                _classes_fact(d, wrapped, constructor, "completed fact", budget)
            else:
                _classes_step(d, d.base(), cited, constructor, "completed step", budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.SHAPE)
            assert_true("depends on an instance of the model carrier" in e.message)
        assert_true(refused)
        scope.discard()
        before.unchanged(d)
    # The presence of an own-carrier instance in today's theory is itself not evidence use. The unrelated
    # provider still gets through preflight after that declaration, without admitting any model output.
    candidates[7] = ("G6b", other_fact)
    _ = _refused(d, fixture, fixture.profile, fixture.natives, candidates, LibErrorKind.NO_MATCH,
                 "G1 does not prove the exact target")


def test_classical_exact_instance_guard() raises:
    for poisoned in [String(), String("choice"), String("excluded_middle")]:
        var d = _session()
        var constructor = d.type_constructor("test.Carrier", 0)
        var unrelated = d.type_constructor("test.Unrelated", 0)
        var builder = d.class_("test.Empty")
        _ = builder.type_var("a")
        var class_ = builder.finish(d.true_())
        var other = _empty_instance(d, unrelated, class_, "test.other_witness")
        var own = _empty_instance(d, constructor, class_, "test.own_witness")
        for role in [String("choice"), String("excluded_middle")]:
            var proof = own if role == poisoned else other
            var wrapped = d.prove_step(String("test.wrapper.", role),
                                       d.and_left(d.and_intro(d.truth(d.base()), proof)))
            _ = d.prove_step(String("classical.", role), d.cite(wrapped))
        var before = BridgeState(d)
        var scope = d.transaction()
        var adapter = _DagProfile()
        var budget = Budget(UInt64.MAX)
        var refused = False
        try:
            _classes_classical(d, adapter, constructor, budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.SHAPE)
            assert_true("depends on an instance of the model carrier" in e.message)
        assert_equal(refused, poisoned.byte_length() != 0)
        if poisoned.byte_length() == 0:
            assert_equal(len(adapter.entries), 2, "both unrelated-instance classical providers remain allowed")
        scope.discard()
        before.unchanged(d)


def test_preflight_limits_restore_and_retry() raises:
    var d = _session()
    var fixture = _fixture(d)
    var cost = _wrong_target(d, fixture)
    assert_true(cost > 1)
    _ = _refused(d, fixture, fixture.profile, fixture.natives, fixture.wrong_g, LibErrorKind.LIMIT, allowance=0)
    _ = _refused(d, fixture, fixture.profile, fixture.natives, fixture.wrong_g, LibErrorKind.LIMIT,
                 allowance=cost // 2)
    _ = _refused(d, fixture, fixture.profile, fixture.natives, fixture.wrong_g, LibErrorKind.LIMIT,
                 allowance=cost - 1)
    # These are preflight-only limits; no claim about inner ACU work or final adoption is made.
    var before = BridgeState(d)
    var grant = d.work_remaining()
    d.spend(grant)
    var refused = False
    var budget = Budget(UInt64.MAX)
    try:
        _ = _dag_admit_model_classes(d, fixture.model, fixture.profile, fixture.natives, fixture.wrong_g, budget)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.LIMIT)
    d.add_work(grant - d.work_remaining())
    assert_true(refused, "session allowance refuses at transaction entrance")
    before.unchanged(d)
    _ = _wrong_target(d, fixture)


def test_unproved_classes_are_refused() raises:
    # X8.4: the carrier has no proof of `ab_group_add` or `semiring`. Their stand-ins here hold of no type, so no
    # membership witness exists; an instance cited with another theorem is refused and none is declared.
    var d = _session()
    var fixture = _fixture(d)
    var constructor = fixture.model.subset.constructor()
    var carrier = fixture.model.subset.kind()
    for role in [String("Groups.ab_group_add"), String("Rings.semiring")]:
        var name = String("test.classes.", role)
        var builder = d.class_(name)
        _ = builder.type_var(String(name, ".a"))
        var class_ = builder.finish(d.false_())
        var before = BridgeState(d)
        var refused = String("none")
        try:
            d.instance(constructor, List[List[Class]](), class_, fixture.wrong_g[0][1])
        except e:
            refused = String(e.kind)
        assert_equal(refused, String(LibErrorKind.KERNEL), String("an instance of ", role, " needs a membership proof"))
        before.unchanged(d)
        refused = String("none")
        try:
            _ = d.of_class(carrier, class_)
        except e:
            refused = String(e.kind)
        assert_equal(refused, String(LibErrorKind.KERNEL), String("no instance of ", role, " is declared"))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
