"""Unconditional admission controls: checked operands, whole-list preflight, provenance, rollback and retention.

These elementary checked steps are controls for the shared admission boundary, not native Scalar theorem evidence.
The bridge/analysis native fixtures separately require and recheck their real source library.
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from judgment_shell import Expr, Fact, LibErrorKind, Session, Step
from scalar._dag_native_proofs import _dag_native_commit, _dag_native_declarations, _dag_native_sources
from scalar_tests.support.bridge_state import BridgeState
from scalar_tests.support.native_statement import _StatementOnly
from termbank import Budget


def _missing(d: Session, name: String) raises:
    var refused = False
    try:
        _ = d.fact(name)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.NO_MATCH)
    assert_true(refused, String("no premature output ", name))


def _refusal(d: Session, targets: List[Tuple[String, Expr]], steps: List[Step], prefix: String,
             expected: LibErrorKind, allowance: UInt64 = UInt64.MAX, partial_declaration: Bool = False) raises:
    var before = BridgeState(d)
    var scope = d.transaction()
    var budget = Budget(allowance)
    var refused = False
    try:
        _ = _dag_native_declarations(d, targets, steps, prefix, "control", budget)
    except e:
        refused = True
        assert_equal(e.kind, expected)
    assert_true(refused)
    if partial_declaration:
        _ = d.fact(String(prefix, "first")).declaration()
    else:
        _missing(d, String(prefix, "first"))
    scope.discard()
    before.unchanged(d)
    _missing(d, String(prefix, "first"))


def _retention_refusal(d: Session, invalid: Fact, expected: LibErrorKind) raises:
    var before = BridgeState(d)
    var scope = d.transaction()
    _ = d.prove_step("control.retention.prefix", d.truth(d.base()))
    var refused = False
    try:
        _ = _dag_native_commit(scope, [String("invalid")], [invalid], List[Tuple[String, List[String]]]())
    except e:
        refused = True
        assert_equal(e.kind, expected)
    assert_true(refused)
    # The commit helper owns cleanup even when retained-handle validation fails before adoption.
    before.unchanged(d)
    _missing(d, "control.retention.prefix")


def main() raises:
    var d = Session(work=1000000000)
    var truth = d.truth(d.base())
    var true_ = d.true_()
    var targets: List[Tuple[String, Expr]] = [(String("first"), true_), (String("second"), true_)]
    var steps: List[Step] = [truth, truth]
    _refusal(d, targets, [truth], "control.length.", LibErrorKind.SHAPE)
    _refusal(d, [(String("first"), true_), (String("first"), true_)], steps, "control.duplicate.", LibErrorKind.SHAPE)
    _refusal(d, [(String("first"), true_), (String("second"), d.false_())], steps,
             "control.mismatch.", LibErrorKind.NO_MATCH)
    _refusal(d, targets, steps, "control.budget.", LibErrorKind.LIMIT, allowance=16)

    var other = Session()
    assert_equal(other.true_().node(), true_.node(), "foreign core nodes intentionally collide")
    _refusal(d, [(String("first"), true_), (String("second"), other.true_())], steps,
             "control.foreign_target.", LibErrorKind.WRONG_KERNEL)
    _refusal(d, targets, [truth, other.truth(other.base())], "control.foreign_step.", LibErrorKind.WRONG_KERNEL)
    var foreign_fact = other.prove_step("test.foreign.retained", other.truth(other.base()))
    _retention_refusal(d, foreign_fact, LibErrorKind.WRONG_KERNEL)

    var child = d.transaction()
    var stale_step = d.truth(d.base())
    var stale_target = d.true_()
    var stale_fact = d.prove_step("test.stale.retained", stale_step)
    child.discard()
    _retention_refusal(d, stale_fact, LibErrorKind.KERNEL)
    _refusal(d, targets, [truth, stale_step], "control.stale_step.", LibErrorKind.KERNEL)
    _refusal(d, [(String("first"), true_), (String("second"), stale_target)], steps,
             "control.stale_target.", LibErrorKind.KERNEL)
    var assumed = d.assume(d.base(), true_)
    _refusal(d, targets, [truth, d.hypothesis(assumed, assumed)], "control.hypothesis.", LibErrorKind.SHAPE)
    var fixed = d.fix(d.base(), "test.control.local", d.prop_type())
    _refusal(d, targets, [truth, d.truth(fixed[0])], "control.local.", LibErrorKind.SHAPE)

    var imported = d.import_theorem(_StatementOnly(), "test.statement")
    var tainted = d.and_left(d.and_intro(d.lift(truth), d.cite(imported)))
    _refusal(d, targets, [truth, tainted], "control.trusted.", LibErrorKind.SHAPE)
    var wrapper = d.prove_step("test.statement.wrapper", tainted)
    var first = d.prove_step("test.source.first", d.lift(truth))
    var second = d.prove_step("test.source.second", d.lift(truth))
    var roots = Dict[String, String]()
    roots["source.first"] = "test.source.first"
    roots["source.second"] = "test.source.second"
    var budget = Budget(UInt64.MAX)
    var sources = _dag_native_sources(d, [String("first"), String("second")], roots, "source.", budget)
    assert_equal(sources[0].declaration(), first.declaration())
    assert_equal(sources[1].declaration(), second.declaration())
    for variant in range(2):
        var invalid = Dict[String, String]()
        if variant == 1:
            invalid["source.first"] = "test.source.first"
            invalid["wrong.second"] = "test.source.second"
        var state = BridgeState(d)
        var scope = d.transaction()
        var refused = False
        try:
            _ = _dag_native_sources(d, [String("first"), String("second")], invalid, "source.", budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.SHAPE if variant == 0 else LibErrorKind.NO_MATCH)
        assert_true(refused)
        scope.discard()
        state.unchanged(d)
    roots["source.second"] = "test.statement.wrapper"
    var refused = False
    try:
        _ = _dag_native_sources(d, [String("first"), String("second")], roots, "source.", budget)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.SHAPE)
        assert_true("trusted statement" in e.message)
    assert_true(refused)
    _ = wrapper.declaration()

    # A real declaration-phase prefix is rolled back by its owner when the second output name is already taken.
    var occupied = d.prove_step("control.collision.second", d.lift(truth))
    _refusal(d, targets, steps, "control.collision.", LibErrorKind.SHAPE, partial_declaration=True)
    assert_equal(d.fact("control.collision.second").declaration(), occupied.declaration())

    # The same prepared inputs succeed after refusals, and retained handles obey their enclosing scope lifetime.
    var outer = d.transaction()
    var inner = d.transaction()
    _missing(d, "control.success.first")
    _missing(d, "control.success.second")
    var facts = _dag_native_declarations(d, targets, steps, "control.success.", "control", budget)
    var group_names: List[String] = [String("first"), String("second")]
    var groups: List[Tuple[String, List[String]]] = [(String("controls"), group_names^)]
    var result = _dag_native_commit(inner, [String("first"), String("second")], facts, groups^)
    assert_equal(result.by_name[0][0], "first")
    assert_equal(result.by_name[1][0], "second")
    assert_equal(result.groups[0][1], [String("first"), String("second")])
    for item in result.by_name:
        assert_equal(d.cite(item[1]).statement().node(), true_.node())
    outer.discard()
    refused = False
    try:
        _ = result.by_name[0][1].declaration()
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.KERNEL)
    assert_true(refused)
    _missing(d, "control.success.first")
    print("native admission controls: ownership, exact targets, provenance, preflight, prefix rollback and retention")
