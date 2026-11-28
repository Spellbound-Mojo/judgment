"""All 105 session analysis targets over stub signatures: syntax, ordering, guards, values, rollback, and lifetime."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind, Session, declarations
from scalar._dag_analysis_targets import _dag_analysis_targets
from scalar._dag_classical import _DagProfile, _dag_build_classical
from scalar._dag_model_carrier import _carrier
from scalar._dag_model_definitions import _model_definitions_into
from scalar_tests.support.bridge_inputs import stub_bridge_natives
from scalar_tests.support.bridge_state import BridgeState
from library.support.dag_identity import NewReader, canonical
from termbank import Budget


def main() raises:
    var budget = Budget(UInt64.MAX)
    var d = Session(work=1_000_000_000)
    _ = _dag_build_classical(d)
    var natives = stub_bridge_natives(d)
    var scope = d.transaction()
    var model = _carrier(d, natives, budget)
    var profile = _DagProfile()
    _model_definitions_into(d, natives, model, profile)
    var scalar = model.subset.kind()
    var before = len(declarations(d, budget))

    # The target helper writes only expressions and leaves transaction ownership with its caller.
    for allowance in [UInt64(0), UInt64(16)]:
        var state = BridgeState(d)
        var inner = d.transaction()
        var limited = Budget(allowance)
        var refused = False
        try:
            _ = _dag_analysis_targets(d, scalar, limited)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.LIMIT)
        assert_true(refused)
        assert_equal(limited.remaining, 0)
        inner.discard()
        state.unchanged(d)
        assert_equal(len(declarations(d, budget)), before)
        _ = scalar.node()

    var actual = _dag_analysis_targets(d, scalar, budget)
    assert_equal(len(actual), 105, "all analytic laws and value equations")
    assert_equal(len(declarations(d, budget)), before, "constructing targets creates no declaration or axiom")
    var new_reader = NewReader(List[String]())
    var laws = 0
    var values = 0
    for i in range(len(actual)):
        var shape = canonical(new_reader.term(d, actual[i][1].node(), budget))
        assert_true(shape.byte_length() > 0, actual[i][0])
        if "_at_" in actual[i][0]:
            assert_true(i >= 45, "value equations follow every general law")
            values += 1
        else:
            assert_true(i < 45, "all general laws precede the value equations")
            laws += 1
        if i == 0:
            assert_equal(actual[i][0], "exp_add")
            assert_equal(shape.count("C:scalar.finite["), 2, "both arguments are finite")
            assert_equal(shape.count("C:core.imp["), 1, "exactly one guard implication")
            assert_equal(shape.count("C:core.forall["), 2, "both arguments are universally bound")
    assert_equal(laws, 45)
    assert_equal(values, 60)
    assert_equal(actual[len(actual) - 1][0], "sqrt_square_at_acceptance_0")
    var last = actual[len(actual) - 1][1]
    scope.discard()
    var stale = False
    try:
        _ = last.node()
    except e:
        stale = True
        assert_equal(e.kind, LibErrorKind.KERNEL)
    assert_true(stale, "targets from the discarded model scope are stale")
    print("analysis targets: exact 45/60 statements, ordering, guards, values, bounded refusal and scope lifetime")
