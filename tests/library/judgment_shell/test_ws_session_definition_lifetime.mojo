"""Erased definition type arguments retain occurrence-local lifetimes (G6, LG5)."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind
from judgment_shell._ws_handles import Expr, _definition_type
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._dag_proof_tactics import _data_definition
from library.judgment_shell.ws_session_fixture import _core
from library.judgment_shell.erased_definition_fixture import _definition, _stale, _unfold


def test_checkout() raises:
    var session = Session.open(_core(), work=10000000)
    var definition = _definition(session)
    var surviving = definition.symbol([session.prop_type()])
    var truth = session.true_()
    var surviving_compound = surviving == truth
    var proof = dag_theorem(session, "discarded_unfold")
    var snapshot = session.snapshot()
    var dropped = session.declare_type("Dropped")
    var dropped_node = dropped.node()
    var occurrence = definition.symbol([dropped])
    var compound = occurrence == truth
    assert_equal(occurrence.node(), surviving.node(), "erasure reuses the pre-snapshot constant")
    assert_equal(compound.node(), surviving_compound.node(), "the compound also reuses a pre-snapshot node")
    proof.goal(occurrence)
    var focus = proof.focus()
    session.checkout(snapshot)
    _stale(occurrence)
    _stale(compound)
    proof._state[].goals[proof._goal].frame._check()
    var code = -1
    try:
        _ = focus.unfold(definition)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "unfold refuses the dropped type")
    var replacement = session.declare_type("Replacement")
    assert_equal(replacement.node(), dropped_node, "the kernel type row is actually reused")
    _stale(occurrence)
    _stale(compound)
    code = -1
    try:
        _ = occurrence == truth
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "an ordinary expression operation cannot revive it")
    _unfold(session, definition, surviving, "surviving_unfold")
    _unfold(session, definition, definition.symbol([replacement]), "replacement_unfold")


def test_lookup_cost() raises:
    var session = Session.open(_core(), work=10000000)
    var definition = _definition(session)
    var ordinary = session.true_()
    var occurrence = definition.symbol([session.prop_type()])
    var before = session.work_remaining()
    _ = ordinary.node()
    var ordinary_cost = before - session.work_remaining()
    before = session.work_remaining()
    _ = occurrence.node()
    var dependent_cost = before - session.work_remaining()
    for i in range(128):
        _ = session.declare_type(String("Unrelated", i))
    before = session.work_remaining()
    _ = ordinary.node()
    assert_equal(before - session.work_remaining(), ordinary_cost, "ordinary lookup avoids the full session")
    before = session.work_remaining()
    _ = occurrence.node()
    assert_equal(before - session.work_remaining(), dependent_cost, "only the occurrence's dependency cone is visited")
    assert_true(dependent_cost > ordinary_cost, "hidden-argument checks are charged")


def run() raises:
    test_checkout()
    test_lookup_cost()
    test_nested_retention()
    test_fork_merge()
    print("PASS erased definition arguments: checkout, nested retention, fork merge, unfolding and bounded lookup")


def test_nested_retention() raises:
    var session = Session.open(_core(), work=10000000)
    var definition = _definition(session)
    var before_scopes = definition.symbol([session.prop_type()])
    var truth = session.true_()
    var outer = session.transaction()
    var inner = session.transaction()
    var created = session.declare_type("RetainedArgument")
    var original = definition.symbol([created])
    var inside = inner.commit(exprs=[original, original == truth], types=[created])
    _stale(original)
    var outside = outer.commit(exprs=inside.expressions(), types=inside.types())
    _stale(inside.expressions()[0])
    _ = outside.expressions()[1].node()
    _unfold(session, definition, outside.expressions()[0], "retained_twice")
    _unfold(session, definition, before_scopes, "older_than_both")

    outer = session.transaction()
    inner = session.transaction()
    var discarded_type = session.declare_type("DiscardedArgument")
    var dropped = definition.symbol([discarded_type])
    var retained_inside = inner.commit(exprs=[dropped, dropped == truth], types=[discarded_type])
    var dropped_node = retained_inside.types()[0].node()
    outer.discard()
    _stale(retained_inside.expressions()[0])
    _stale(retained_inside.expressions()[1])
    var replacement = session.declare_type("ReplacementArgument")
    assert_equal(replacement.node(), dropped_node, "outer discard permits actual type-row reuse")
    _stale(retained_inside.expressions()[0])
    _unfold(session, definition, before_scopes, "older_after_discard")
    _unfold(session, definition, outside.expressions()[0], "retained_after_later_discard")


def test_fork_merge() raises:
    var session = Session.open(_core(), work=20000000)
    var definition = _definition(session)
    var surviving = definition.symbol([session.prop_type()])
    _ = session.axiom("inherited_expression", surviving == session.true_())
    # Leave a stale authored occurrence whose canonical node still exists in the parent.
    var snapshot = session.snapshot()
    var dropped = session.declare_type("DroppedBeforeFork")
    var stale = definition.symbol([dropped])
    session.checkout(snapshot)
    _ = session.declare_type("ReplacementBeforeFork")
    var child = session.fork(work=10000000)
    _ = child.cite(child.fact("inherited_expression")).statement().node()
    # Exercise the same reissued row a session readback would use, without allowing copied stale metadata to revive.
    _stale(Expr(child._state, child._state[].epoch, stale._row))
    var child_definition = _definition(child, "fork_erase")
    var abandoned_scope = child.transaction()
    var abandoned_type = child.declare_type("AbandonedArgument")
    var abandoned = child_definition.symbol([abandoned_type])
    abandoned_scope.discard()
    var tx = child.transaction()
    var argument = child.declare_type("ForkArgument")
    var original = child_definition.symbol([argument])
    var retained = tx.commit(exprs=[original])
    _stale(original)
    var child_statement = retained.expressions()[0] == child.true_()
    _ = child.axiom("merged_expression", child_statement)
    # Grow only authored tables in the parent, forcing nonzero type/expression shifts without new declarations.
    for _ in range(7):
        _ = session.prop_type()
        _ = session.true_()
    var appended_syntax = len(session._state[].syntax)
    var child_prefix = child._state[].fork_syntax
    session.merge(child)
    _stale(retained.expressions()[0])
    _stale(stale)
    _stale(Expr(session._state, session._state[].epoch, appended_syntax + abandoned._row - child_prefix))
    var merged = session.cite(session.fact("merged_expression")).statement()
    _ = merged.node()
    var lhs = session._state[].syntax[merged._row].args[0]
    var arguments = session._state[].syntax[lhs].definition_args.value().copy()
    assert_equal(len(arguments[]), 1)
    var expected_argument = session.import_type("ForkArgument")
    assert_equal(_definition_type(session._state, arguments[][0]).node(), expected_argument.node(),
                 "erased argument identity survives the authored type-row shift")
    var proof = dag_theorem(session, "unfold_after_merge", merged)
    # Reuse the existing checked definition lookup after merge; no foreign child handle is retained.
    var merged_definition = _data_definition(proof._state, proof._goal, "fork_erase")
    assert_true(Bool(merged_definition))
    _ = proof.lhs().unfold(merged_definition.value())
    proof.rfl()
    assert_equal(len(proof.finish().axioms()), 0, "the independent equation needs no carrier axiom")
    _unfold(session, definition, surviving, "parent_survives_merge")


def main() raises:
    run()
