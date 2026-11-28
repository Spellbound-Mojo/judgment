"""All 40 session bridge targets over stub signatures: guards, samples, root refusal, and rollback.

The 26 targets other than counterexamples are also dumped as `show` prints them and compared with the committed
`tests/judgment_mathlib/reference/bridge_targets.txt`, which `scripts/scalar/check_bridge_guards.py` reads.
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind, Session, declarations, show
from scalar._dag_bridge_proofs import _dag_admit_bridge_proofs, _dag_bridge_roots
from scalar._dag_bridge_targets import _DagBridgeTerms, _dag_bridge_embedding, _dag_bridge_targets
from scalar._dag_classical import _DagProfile, _dag_build_classical
from scalar._dag_model_carrier import _carrier
from scalar._dag_model_definitions import _model_definitions_into
from scalar_tests.support.bridge_inputs import stub_bridge_natives
from scalar_tests.support.bridge_state import BridgeState
from library.support.dag_identity import NewReader, canonical
from termbank import Budget

comptime TARGETS = "tests/judgment_mathlib/reference/bridge_targets.txt"
comptime GENERATED_TARGETS = ".cache/bridge_targets.txt"


def main() raises:
    var budget = Budget(UInt64.MAX)
    var d = Session(work=1_000_000_000)
    _ = _dag_build_classical(d)
    var natives = stub_bridge_natives(d)
    var scope = d.transaction()
    var model = _carrier(d, natives, budget)
    var profile = _DagProfile()
    _model_definitions_into(d, natives, model, profile)
    var before = len(declarations(d, budget))

    # A budget or root refusal must preserve the surrounding, still-open model transaction.
    for allowance_size in [UInt64.MAX, UInt64(0), UInt64(12)]:
        var allowance = Budget(allowance_size)
        var state = BridgeState(d)
        var refused = False
        try:
            _ = _dag_admit_bridge_proofs(d, model, profile, natives, Dict[String, String](), allowance)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.SHAPE if allowance_size == UInt64.MAX else LibErrorKind.LIMIT)
        assert_true(refused)
        state.unchanged(d)
        assert_equal(len(declarations(d, budget)), before)
        _ = model.subset.kind().node()

    # Stale roles must not resolve recreated names; live foreign roles must not bind by name either.
    var stale = _DagProfile()
    var inner = d.transaction()
    var old_role = d.define("test.bridge.role", d.true_())
    stale.record("role", "test.bridge.role", old_role.symbol())
    inner.discard()
    _ = d.define("test.bridge.role", d.false_())
    var other = Session()
    var other_fact = other.prove_step("test.bridge.role", other.truth(other.base()))
    for variant in range(4):
        var invalid = _DagProfile()
        if variant == 0:
            invalid = stale.copy()
        elif variant == 1:
            invalid.record("role", "test.bridge.role", other.true_())
        elif variant == 2:
            invalid.record("role", "test.bridge.role", other.prop_type())
        else:
            invalid.record("role", "test.bridge.role", other_fact)
        var state = BridgeState(d)
        var refused = False
        try:
            _ = _dag_admit_bridge_proofs(d, model, invalid, natives, Dict[String, String](), budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.KERNEL if variant == 0 else LibErrorKind.WRONG_KERNEL)
        assert_true(refused)
        state.unchanged(d)

    _ = _dag_bridge_embedding(d, _DagBridgeTerms(d, model, natives), budget)
    var actual = _dag_bridge_targets(d, _DagBridgeTerms(d, model, natives), budget)
    assert_equal(len(actual), 40)
    var new_reader = NewReader(List[String]())
    var counterexamples = 0
    for i in range(len(actual)):
        var shape = canonical(new_reader.term(d, actual[i][1].node(), budget))
        assert_true(shape.byte_length() > 0, actual[i][0])
        if actual[i][0].endswith("_counterexample"):
            counterexamples += 1
    assert_equal(counterexamples, 14)

    # The 26 targets as `show` prints them: scripts/scalar/check_bridge_guards.py (scripts-test) evaluates their guards
    # on the reference samples. The committed dump must be what the targets are; copy the generated one after a change.
    var dump = String()
    for target in actual:
        if not target[0].endswith("_counterexample"):
            dump += String(target[0], "\t", show(d, target[1], budget, 100_000), "\n")
    with open(GENERATED_TARGETS, "w") as file:
        file.write(dump)
    var committed: String
    with open(TARGETS, "r") as file:
        committed = file.read()
    assert_equal(committed, dump, String(TARGETS, " differs from the targets; the generated dump is ", GENERATED_TARGETS))

    # A root with the right alias is insufficient: an axiom is not a checked native theorem.
    _ = d.axiom("stub.bridge.root", d.true_())
    var roots = Dict[String, String]()
    for target in actual:
        roots[String("scalar_x83_", target[0])] = "stub.bridge.root"
    var refused = False
    try:
        _ = _dag_bridge_roots(d, roots, budget)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.SHAPE)
    assert_true(refused)
    scope.discard()
    refused = False
    try:
        _ = d.import_type("scalar.model.Scalar")
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.NO_MATCH)
    assert_true(refused)
    print("bridge targets: exact 26/14 statements, guards, samples, root refusal and rollback")
