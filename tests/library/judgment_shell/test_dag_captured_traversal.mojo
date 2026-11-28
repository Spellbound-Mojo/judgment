"""Captured inspection, lambda/let opening and lexical proof traversal across canonical registrations."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_details import _step_frames
from judgment_shell._ws_handles import Expr, Fact, dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_views import HeadIndex, dag_view, view_at, let_value, open_binder, open_binder_at
from judgment_shell._dag_theory import DagTheory
from judgment_shell._dag_transport import replace_definitions
from judgment_shell._dag_traversal import dag_walk_equalities
from library.judgment_shell.dag_captured_fixture import AssumptionWalker, let_term
from library.judgment_shell.ws_literal_fixture import _Int
from library.judgment_shell.ws_session_fixture import _core


def inspection_and_opening() raises:
    var z = _Int(Session.open(_core(), 100_000_000))
    var add = z.acu_laws(z.add, z.zero, "add")
    var mul = z.acu_laws(z.mul, z.one, "mul")
    _ = z.d.acu_operator(z.add, z.zero, add[0], add[1], add[2])
    var frame = z.d.base()
    var input = z.mul(z.one, z.zero)
    var binder = dag_lambda(z.x, z.mul(z.x, z.one))
    var let_ = let_term(z.d, binder, z.zero)
    var captured = DagTheory(z.d)
    var budget = Budget(100_000_000)
    var index = HeadIndex(z.d, budget)
    _ = z.d.acu_operator(z.mul, z.one, mul[0], mul[1], mul[2])
    assert_true(z.mul(z.one, z.zero).node() != input.node())
    for variant in range(3):
        var layer = dag_view(z.d, input, budget) if variant == 0 else (
            dag_view(z.d, captured, input, budget) if variant == 1 else dag_view(z.d, index, input, budget))
        _ = z.d.eq_refl(frame, layer.apply()[0])
        assert_equal(layer.apply()[1][0].node(), z.one.node(), "unchanged child keeps the parent receipt")
        _ = z.d.eq_refl(frame, layer.apply()[1][0])
        assert_equal(z.d.apply_at(frame, layer.apply()[0], layer.apply()[1]).node(), input.node())
    _ = z.d.eq_refl(frame, let_value(z.d, let_, budget))
    var opened = open_binder_at(z.d, frame, binder, "saved", budget)
    var expected = z.d.apply_at(opened[0], z.mul, [opened[1], z.one])
    assert_equal(opened[2].node(), expected.node())
    assert_equal(z.d.lambda_at(opened[0], opened[1], opened[2]).node(), binder.node())
    var let_opened = open_binder_at(z.d, frame, let_, "let_saved", budget)
    assert_equal(let_opened[2].node(), z.d.apply_at(let_opened[0], z.mul, [let_opened[1], z.one]).node())
    var current = open_binder(z.d, frame, binder, "current", budget)
    assert_equal(current[2].node(), current[1].node(), "ordinary opening uses current ACU normal form")
    var later = dag_lambda(z.x, z.mul(z.x, z.one))
    try:
        _ = open_binder_at(z.d, frame, later, "late", budget)
        raise LibError(LibErrorKind.FORMAT, "later input was backdated")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    var foreign = Session.open(_core(), 100_000)
    try:
        _ = open_binder_at(foreign, frame, binder, "foreign", budget)
        raise LibError(LibErrorKind.FORMAT, "foreign owner accepted")
    except error:
        assert_equal(error.kind, LibErrorKind.WRONG_KERNEL)
    var local = z.d.fix(frame, "free", z.t)
    var free = z.d.lambda_at(local[0], z.x, local[1])
    try:
        _ = open_binder_at(z.d, frame, free, "capture", budget)
        raise LibError(LibErrorKind.FORMAT, "free local escaped its frame")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    # Measure deterministic caller work with an internal opening; no name reservation remains.
    var measure = Budget(100_000)
    _ = open_binder_at(z.d, frame, binder, "retry", measure, internal=True)
    var cost = UInt64(100_000) - measure.remaining
    var before = z.d._state[].ws[][].verified_view().top()
    var terms = len(z.d._state[].syntax)
    var types = len(z.d._state[].types)
    var short = Budget(cost - 1)
    try:
        _ = open_binder_at(z.d, frame, binder, "retry", short)
        raise LibError(LibErrorKind.FORMAT, "one-short opening succeeded")
    except error:
        assert_equal(error.kind, LibErrorKind.LIMIT)
    assert_equal(z.d._state[].ws[][].verified_view().top(), before, "opening rollback restores rows")
    assert_equal(len(z.d._state[].syntax), terms)
    assert_equal(len(z.d._state[].types), types)
    assert_true("retry" not in z.d._state[].tables.bound_names)
    var exact = Budget(cost)
    _ = open_binder_at(z.d, frame, binder, "retry", exact)
    assert_equal(exact.remaining, UInt64(0))
    var mark = z.d.snapshot()
    var stale = z.d.fix(frame, "dropped", z.t)
    var old_context = stale[0].context()
    z.d.checkout(mark)
    var replacement = z.d.fix(frame, "replacement", z.t)
    assert_equal(replacement[0].context(), old_context)
    try:
        _ = open_binder_at(z.d, stale[0], binder, "stale", budget)
        raise LibError(LibErrorKind.FORMAT, "reused stale frame accepted")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)


def traversal() raises:
    var z = _Int(Session.open(_core(), 100_000_000))
    var add = z.acu_laws(z.add, z.zero, "add")
    var mul = z.acu_laws(z.mul, z.one, "mul")
    var definition = z.d.define("alias", z.one)
    var alias_ = definition.symbol()
    var combine = z.d.symbol("combine", dag_arrow(dag_arrow(z.t, z.t), dag_arrow(dag_arrow(z.t, z.t), z.t)))
    _ = z.d.acu_operator(z.add, z.zero, add[0], add[1], add[2])
    var frame = z.d.base()
    var nested = dag_lambda(z.x, dag_lambda(z.y, z.mul(alias_, z.add(z.x, z.y))))
    var expected = dag_lambda(z.x, dag_lambda(z.y, z.mul(z.one, z.add(z.x, z.y))))
    var reference = z.d.convert(z.d.eq_refl(frame, nested), nested == expected, [alias_])
    var first = z.d.assume(frame, z.one == z.zero, "first")
    var second = z.d.assume(first, z.one == z.zero, "second")
    # Different binders share the closed child one, but must visit it in different lexical frames.
    var pair = combine(dag_lambda(z.x, z.mul(z.one, z.x)), dag_lambda(z.y, z.mul(z.y, z.one)))
    var pair_expected = combine(dag_lambda(z.x, z.mul(z.zero, z.x)), dag_lambda(z.y, z.mul(z.y, z.zero)))
    _ = z.d.acu_operator(z.mul, z.one, mul[0], mul[1], mul[2])
    var budget = Budget(100_000_000)
    var equations: List[Tuple[Expr, Fact]] = [(alias_, definition.equation())]
    var result = replace_definitions(z.d, frame, nested, equations, budget)
    assert_equal(result.right.node(), expected.node(), "nested definition transport at the saved normal form")
    assert_equal(result.proof.statement().node(), reference.statement().node(), "independent checked unfolding")
    assert_true(result.proof.axioms() == reference.axioms())
    var policy = AssumptionWalker(z.one.node(), first, second, 0)
    var walked = dag_walk_equalities(z.d, second, pair, policy, budget)
    assert_equal(policy.visits, 2, "shared node is visited once in each lexical frame")
    assert_equal(walked.right.node(), pair_expected.node())
    assert_equal(_step_frames(z.d._state[], walked.proof.proof()), [first.context(), second.context()],
                 "same-proposition assumptions retain both exact identities")
    _ = view_at(z.d, frame, result.right, budget)


def main() raises:
    inspection_and_opening()
    traversal()
    print("PASS captured inspection, opening and lexical traversal")
