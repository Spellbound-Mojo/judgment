"""Transparent native aliases are reused only with the exact body and checked transport evidence (G9)."""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from judgment_shell import Expr, LibErrorKind, Session, declarations as dag_declarations, lambda_ as dag_lambda
from scalar._dag_classical import _dag_build_classical
from scalar._dag_bridge_proofs import _dag_bridge_roots
from scalar._dag_bridge_targets import _dag_bridge_target_names
from scalar._dag_model_proofs import _DagNativeHelper, _dag_native_aliases
from scalar_tests.support.bridge_state import BridgeState
from termbank import Budget
from scalar_tests.support.native_statement import _StatementOnly


def _absent(d: Session, name: String) raises:
    var refused = False
    try:
        _ = d.fact(name)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.NO_MATCH)
    assert_true(refused, String("no leaked name ", name))


def _reuse() raises:
    var d = Session(work=1000000000)
    _ = _dag_build_classical(d)
    var budget = Budget(UInt64.MAX)
    var a = d.type_var("test.alias.a")
    var x = d.bound_var("test.alias.x", a)
    var first = d.define("native.constant.Scalar_Model_Definitions.identity", dag_lambda(x, x))
    var second = d.define("native.constant.Scalar_Bridge_Definitions.identity", first.symbol([a]))
    # A valid existing alias may name its formal type variable differently. Reuse must instantiate it at the
    # source's formal type, as the old kernel path does, rather than compare two uninstantiated generic equations.
    var b = d.type_var("test.alias.renamed")
    var y = d.bound_var("test.alias.y", b)
    var existing = d.define("scalar.model.transparent.Scalar_Model_Definitions.identity", dag_lambda(y, y))
    var existing_proof = d.eq_trans(d.use(d.base(), first.equation(), type_args=[b]),
                                   d.eq_sym(d.cite(existing.equation())))
    var existing_fact = d.prove_step("scalar.model.transport.Scalar_Model_Definitions.identity", existing_proof)
    var helpers: List[_DagNativeHelper] = [
        _DagNativeHelper("native.constant.Scalar_Model_Definitions.identity", first.equation()),
        _DagNativeHelper("native.constant.Scalar_Bridge_Definitions.identity", second.equation()),
    ]
    var premise = d.truth(d.base())
    var created = _dag_native_aliases(d, helpers, List[Expr](), d.fact("classical.funext"), premise, budget)
    var count = len(dag_declarations(d, budget))
    assert_equal(created.equations[0][1].declaration(), existing_fact.declaration())
    var reused = _dag_native_aliases(d, helpers, List[Expr](), d.fact("classical.funext"), premise, budget)
    assert_equal(len(dag_declarations(d, budget)), count, "reuse creates no declarations")
    assert_equal(len(reused.equations), 2)
    assert_equal(len(reused.definitions), 2)
    for i in range(2):
        assert_equal(reused.equations[i][1].declaration(), created.equations[i][1].declaration())
        assert_equal(reused.definitions[i].node(), created.definitions[i].node())
    print("native aliases: polymorphic helpers and dependent transported bodies are reused")


def _refused_reuse(mode: Int) raises:
    var d = Session(work=1000000000)
    _ = _dag_build_classical(d)
    var budget = Budget(UInt64.MAX)
    var first = d.define("native.constant.Scalar_Model_Definitions.first", d.true_())
    var bad = d.define("native.constant.Scalar_Bridge_Definitions.bad", d.true_())
    var bad_alias = "scalar.model.transparent.Scalar_Bridge_Definitions.bad"
    var bad_transport = "scalar.model.transport.Scalar_Bridge_Definitions.bad"
    # Six independent malformed reuse states. None provides evidence to the bridge theorem builder.
    if mode != 4:
        var alias = d.define(bad_alias, d.false_() if mode == 0 else d.true_(), transparent=mode != 3)
        if mode == 2:
            _ = d.axiom(bad_transport, bad.symbol() == alias.symbol())
        elif mode == 3 or mode == 5:
            var proof = d.eq_trans(d.cite(bad.equation()), d.eq_sym(d.cite(alias.equation())))
            if mode == 5:
                var statement = d.import_theorem(_StatementOnly(), "test.statement")
                proof = d.and_left(d.and_intro(d.lift(proof), d.cite(statement)))
            _ = d.prove_step(bad_transport, proof)
        else:
            _ = d.prove_step(bad_transport, d.refl(bad.symbol()))
    else:
        _ = d.prove_step(bad_transport, d.refl(bad.symbol()))
    var helpers: List[_DagNativeHelper] = [
        _DagNativeHelper("native.constant.Scalar_Model_Definitions.first", first.equation()),
        _DagNativeHelper("native.constant.Scalar_Bridge_Definitions.bad", bad.equation()),
    ]
    var premise = d.truth(d.base())
    var count = len(dag_declarations(d, budget))
    var state = BridgeState(d)
    var scope = d.transaction()
    var refused = False
    try:
        _ = _dag_native_aliases(d, helpers, List[Expr](), d.fact("classical.funext"), premise, budget)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.SHAPE if mode == 2 or mode == 3 or mode == 5 else LibErrorKind.NO_MATCH)
        if mode == 5:
            assert_true("trusted statement" in e.message)
    # This helper is used within the admission transaction. The first helper has already been aliased before the
    # second helper refuses; discarding must remove that successful prefix, preserving the preexisting bad state.
    assert_true(refused)
    assert_true(len(dag_declarations(d, budget)) > count, "the refusal follows a real successful prefix")
    scope.discard()
    state.unchanged(d)
    assert_equal(len(dag_declarations(d, budget)), count)
    _absent(d, "scalar.model.transparent.Scalar_Model_Definitions.first")
    _absent(d, "scalar.model.transport.Scalar_Model_Definitions.first")
    _ = d.fact(bad_transport).declaration()
    if mode == 5:
        # A checked wrapper cannot launder the same imported statement into a native root either.
        var roots = Dict[String, String]()
        for name in _dag_bridge_target_names():
            roots[String("scalar_x83_", name)] = bad_transport
        refused = False
        try:
            _ = _dag_bridge_roots(d, roots, budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.SHAPE)
            assert_true("trusted statement" in e.message)
        assert_true(refused)


def main() raises:
    _reuse()
    for mode in range(6):
        _refused_reuse(mode)
    print("native aliases: wrong body/endpoints, unproved or statement-only evidence, opacity and absence refuse")
