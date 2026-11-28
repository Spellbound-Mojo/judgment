"""Owning X1 profile over `Session`: whole declarations, eight laws, identity, lifetime, and finite work."""
from std.testing import TestSuite, assert_equal, assert_true
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_DEFINITION, DECL_PROVEN
from judgment_shell import (
    DependencyClass, LibErrorKind, Session, TermView, TypeExpr, TypeView,
    declarations as dag_declarations, type_view as dag_type_view, view as dag_view,
)
from scalar import ProfileLevel
from scalar._dag_profile_api import _DagScalarProfile, _dag_build_scalar_x1, _scalar_profile_level
from library.support.dag_session_state import _LiveState


comptime _WORK: UInt64 = 100_000_000


def test_profile_level_contract() raises:
    for code in range(1, 5):
        assert_equal(_scalar_profile_level(UInt8(code)), UInt8(code))
    assert_equal(_scalar_profile_level(ProfileLevel.ALL.code), ProfileLevel.ELEMENTARY_FUNCTIONS.code)
    for code in [0, 5, 6, 7, 8, 10, 255]:
        var refused = False
        try:
            _ = _scalar_profile_level(UInt8(code))
        except e:
            refused = e.kind == LibErrorKind.UNSUPPORTED
        assert_true(refused, "separate profile levels and malformed values refuse")


def _refused(profile: _DagScalarProfile, d: Session, name: String, fact: Bool,
             expected: LibErrorKind) raises:
    var state = _LiveState(d)
    var refused = False
    try:
        if fact:
            _ = profile.fact(d, name)
        else:
            _ = profile.constant(d, name)
    except e:
        refused = e.kind == expected
    assert_true(refused, "accessor refuses at its declared boundary")
    state.unchanged(d)


def _facts(profile: _DagScalarProfile, d: Session) raises:
    var names: List[String] = [
        "scalar.ite_true", "scalar.ite_false", "scalar.one_div_zero", "scalar.zero_div_zero",
        "scalar.zero_times_infinity", "scalar.finite_sub_self", "scalar.infinity_sub_self",
        "scalar.infinity_sub_self_not_zero",
    ]
    var budget = Budget(_WORK)
    var catalog = dag_declarations(d, budget)
    var proven = 0
    for entry in catalog:
        if entry.kind == DECL_PROVEN:
            assert_equal(entry.name, names[proven])
            var fact = profile.fact(d, entry.name)
            assert_equal(fact.declaration(), entry.decl)
            assert_equal(len(fact.type_params()), 1 if proven < 2 else 0)
            assert_equal(len(d.cite(fact).hypotheses()), 0)
            assert_true(not fact.trusted_class_layer())
            for dependency in fact.dependencies():
                assert_true(dependency.cls != DependencyClass.IMPORTED_STATEMENT)
            proven += 1
    assert_equal(proven, 8)
    # Reading polymorphic ite retains its formal argument, instead of choosing the Scalar carrier implicitly.
    var ite = profile.constant(d, "scalar.ite")
    var view = dag_view(d, ite, budget)
    assert_equal(view.kind(), TermView.CONSTANT)
    assert_equal(len(view.constant()[1]), 1)
    assert_equal(dag_type_view(d, view.constant()[1][0], budget).kind(), TypeView.VARIABLE)
    var alpha = d.prop_type()
    var law = profile.fact(d, "scalar.ite_true")
    var types: List[TypeExpr] = [alpha]
    _ = d.use(d.base(), law, type_args=types)
    var definition = profile.fact(d, "scalar.ite")
    assert_equal(definition.declaration(), view._constant_id())


def _lifetime(profile: _DagScalarProfile) raises:
    var d = Session.open(profile.snapshot, work=_WORK)
    var before = _LiveState(d)
    var tx = d.transaction()
    var old = profile.constant(d, "scalar.one")
    var equation = profile.fact(d, "scalar.nat0")
    var stable = profile.fact(d, "scalar.one_div_zero")
    var old_node = old.node()
    _ = tx.discard()
    before.unchanged(d)
    var stale = False
    try:
        _ = old.node()
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale)
    stale = False
    try:
        _ = equation.declaration()
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale, "a definition equation's authored lifetime does not become a snapshot fact's lifetime")
    _ = stable.declaration()
    var replacement = profile.constant(d, "scalar.one")
    assert_equal(replacement.node(), old_node, "same canonical row does not revive an authored occurrence")
    stale = False
    try:
        _ = old.node()
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale)


def _accessor_limits(profile: _DagScalarProfile, fact: Bool) raises:
    var name = String("scalar.nat0" if fact else "scalar.ite")
    var measured = Session.open(profile.snapshot, work=_WORK)
    var start = measured.work_remaining()
    if fact:
        _ = profile.fact(measured, name)
    else:
        _ = profile.constant(measured, name)
    var cost = start - measured.work_remaining()
    assert_true(cost > 2)
    var cuts: List[UInt64] = [UInt64(0), cost // 2, cost - 1]
    for cut in cuts:
        var d = Session.open(profile.snapshot, work=_WORK)
        var state = _LiveState(d)
        var withheld = d.work_remaining() - cut
        d.spend(withheld)
        var refused = False
        try:
            if fact:
                _ = profile.fact(d, name)
            else:
                _ = profile.constant(d, name)
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        assert_true(refused, "finite fresh allowance refuses without returning a partial handle")
        assert_true(d.work_remaining() <= cut)
        state.unchanged(d)
        d.add_work(withheld)
        if fact:
            _ = profile.fact(d, name)
        else:
            _ = profile.constant(d, name)


def test_x1_ownership_and_limits() raises:
    var budget = Budget(_WORK)
    var profile = _dag_build_scalar_x1(budget)
    var cost = _WORK - budget.remaining
    assert_true(cost > 0 and cost < _WORK)
    var d = Session.open(profile.snapshot, work=_WORK)
    var inspection = Budget(_WORK)
    var catalog = dag_declarations(d, inspection)
    assert_equal(len(catalog), 49)
    var axioms = 0
    var definitions = 0
    var proven = 0
    for entry in catalog:
        assert_true(entry.name.startswith("classical.") or entry.name.startswith("scalar."), entry.name)
        if entry.kind == DECL_AXIOM:
            axioms += 1
        elif entry.kind == DECL_DEFINITION:
            definitions += 1
        elif entry.kind == DECL_PROVEN:
            proven += 1
    assert_equal(axioms, 12)
    assert_equal(definitions, 8)
    assert_equal(proven, 8)
    _facts(profile, d)
    _refused(profile, d, "scalar.Scalar", False, LibErrorKind.SHAPE)
    _refused(profile, d, "scalar.zero", True, LibErrorKind.SHAPE)
    _refused(profile, d, "scalar.no_such_role", True, LibErrorKind.NO_MATCH)
    _refused(profile, d, "scalar.rationals", False, LibErrorKind.NO_MATCH)
    _lifetime(profile)
    _accessor_limits(profile, False)
    _accessor_limits(profile, True)

    # Closing one receiving session does not close the owning profile. Its later sealed prefix is authentic too.
    var first = profile.constant(d, "scalar.one")
    _ = d.declare_type("unrelated.extension")
    var extended = d.seal()
    var stale = False
    try:
        _ = first.node()
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale)
    var closed = False
    try:
        _ = profile.constant(d, "scalar.one")
    except e:
        closed = e.kind == LibErrorKind.SHAPE
    assert_true(closed)
    var descendant = Session.open(extended, work=_WORK)
    _ = profile.constant(descendant, "scalar.one")
    _ = profile.fact(descendant, "scalar.one_div_zero")
    var original = Session.open(profile.snapshot, work=_WORK)
    _ = profile.constant(original, "scalar.one")

    # A separately checked, byte-for-byte same-named profile still has different ownership.
    var other_work = Budget(_WORK)
    var other = _dag_build_scalar_x1(other_work)
    var foreign = Session.open(other.snapshot, work=_WORK)
    _refused(profile, foreign, "scalar.one", False, LibErrorKind.WRONG_KERNEL)
    _refused(profile, foreign, "scalar.one_div_zero", True, LibErrorKind.WRONG_KERNEL)
    _ = other.constant(foreign, "scalar.one")

    # Fresh constructor grants avoid accumulating tombstones or letting one attempt subsidize another.
    var cuts: List[UInt64] = [UInt64(0), cost // 2, cost - 1]
    for cut in cuts:
        var allowance = Budget(cut)
        var refused = False
        var message = String()
        try:
            _ = _dag_build_scalar_x1(allowance)
        except e:
            refused = e.kind == LibErrorKind.LIMIT
            message = e.message
        assert_true(refused)
        if cut == 0:
            assert_true(message.startswith("budget exhausted"), String("the bank's message, without its kind: ", message))
        if cut == cost - 1:
            assert_true(message.startswith("sealing the session:"), "the late cutoff reaches seal admission")
        assert_true(allowance.remaining <= cut)
        if cut == 0:
            assert_equal(allowance.remaining, UInt64(0))
    var retry_work = Budget(_WORK)
    var retry = _dag_build_scalar_x1(retry_work)
    var reopened = Session.open(retry.snapshot, work=_WORK)
    _ = retry.fact(reopened, "scalar.infinity_sub_self_not_zero")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
