"""Fixed query theory, typed identities, engine boundaries, and exact-budget retry (L3, G6, G9)."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import T_PROOF
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_handles import Expr, Frame
from judgment_shell.ws_session import Session
from judgment_shell._dag_bundle_records import LawBundle
from judgment_shell._dag_protocol import Engine, engine_recipe, run_one
from judgment_shell._dag_protocol_records import (
    EngineDelta, EngineDescriptor, EngineEvent, ExternalClaim, GoalRequest,
)
from judgment_shell._dag_query import QueryView, dag_query_view
from judgment_shell._dag_recipes import Recipe, RecipeStep
from judgment_shell._dag_theory import DagTheory
from judgment_shell._dag_views import HeadIndex, dag_view, dag_type_view
from library.judgment_shell.dag_query_fixture import Workspace, Inspect, InspectHead
from library.judgment_shell.erased_definition_fixture import _definition


def captures() raises:
    var w = Workspace()
    var budget = Budget(100_000_000)
    var index = HeadIndex(w.d, budget)
    var q = dag_query_view(w.d, w.store, w.facts, w.bundles, w.expanders, w.engines)
    var fixed = q.theory(w.d, budget)
    # Both constructors infer the same immutable workspace origins.
    var explicit = type_of(q)(w.d, fixed, w.store, w.facts, w.bundles, w.expanders, w.engines)
    var head = dag_view(w.d, explicit.theory(w.d, budget), w.p, budget).constant()[0]
    _ = head.declaration(w.d)
    var one = Budget(1)
    assert_true(q.theory(w.d, one).same_as(fixed), "capture validation needs one unit, no catalog scan")
    assert_equal(one.remaining, UInt64(0))
    var i = InspectHead(w.p, 0)
    _ = run_one(w.d, i, explicit, EngineEvent.resume(), budget)
    assert_equal(i.calls, 1)
    var e = Inspect(0)
    _ = run_one(w.d, e, q, EngineEvent.transform(w.frame, w.p), budget)
    var earlier_fact = w.d.refl(w.p)
    var signature = w.d._state[].engine.sig
    _ = w.d.axiom("unrelated", w.d.true_())
    assert_equal(w.d._state[].engine.sig, signature, "ordinary axiom changes theory, not canonical signature")
    _ = run_one(w.d, e, q, EngineEvent.new_fact(earlier_fact), budget)
    assert_true(q.theory(w.d, budget).same_as(fixed), "extension preserves capture")
    assert_true(not fixed.same_as(DagTheory(w.d)), "capture retains exact older theory")
    _ = dag_view(w.d, fixed, w.p, budget).constant()
    _ = run_one(w.d, e, q, EngineEvent.transform(w.frame, w.p), budget)
    var old = dag_query_view(w.d, fixed, w.store, w.facts, w.bundles, w.expanders, w.engines)
    assert_true(old.theory(w.d, budget).same_as(fixed), "explicit construction retains the older theory")
    _ = run_one(w.d, i, old, EngineEvent.resume(), budget)
    assert_equal(i.calls, 2)
    var calls = e.calls
    try:
        _ = run_one(w.d, e, q, EngineEvent.transform(w.d.base(), w.p), budget)
        raise LibError(LibErrorKind.FORMAT, "later frame rejected before dispatch")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    assert_equal(e.calls, calls)
    var late_bundles: List[LawBundle] = [LawBundle(w.d, "empty-later", [], [])]
    var old_bundle_query = dag_query_view(w.d, fixed, w.store, w.facts, late_bundles, w.expanders, w.engines)
    try:
        _ = old_bundle_query.bundle(w.d, 0, budget)
        raise LibError(LibErrorKind.FORMAT, "empty later bundle must be refused")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    var later = w.d.symbol("later", w.d.prop_type())
    try:
        _ = run_one(w.d, e, q, EngineEvent.transform(w.frame, later), budget)
        raise LibError(LibErrorKind.FORMAT, "later term rejected even in earlier frame")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    var other = Workspace()
    var wrong = dag_query_view(w.d, DagTheory(other.d), w.store, w.facts, w.bundles, w.expanders, w.engines)
    try:
        _ = wrong.theory(w.d, budget)
        raise LibError(LibErrorKind.FORMAT, "foreign theory capture rejected")
    except error:
        assert_equal(error.kind, LibErrorKind.WRONG_KERNEL)
    var foreign = dag_view(other.d, other.p, budget).constant()[0]
    var own = dag_view(w.d, w.p, budget).constant()[0]
    assert_equal(own._head, foreign._head, "independent sessions deliberately reuse raw head ids")
    try:
        _ = index._declaration_of(w.d, foreign)
        raise LibError(LibErrorKind.FORMAT, "foreign typed head rejected")
    except error:
        assert_equal(error.kind, LibErrorKind.WRONG_KERNEL)
    try:
        _ = index.declaration(other.d, UInt64(foreign._head))
        raise LibError(LibErrorKind.FORMAT, "explicit raw lookup owner rejected")
    except error:
        assert_equal(error.kind, LibErrorKind.WRONG_KERNEL)


def lifetimes() raises:
    var w = Workspace()
    var b = Budget(100_000_000)
    var mark = w.d.snapshot()
    var temporary = w.d.symbol("temporary", w.d.prop_type())
    var head = dag_view(w.d, temporary, b).constant()[0]
    var captured = DagTheory(w.d)
    var query = dag_query_view(w.d, captured, w.store, w.facts, w.bundles, w.expanders, w.engines)
    var index = HeadIndex(w.d, b)
    w.d.checkout(mark)
    var replacement = w.d.symbol("replacement", w.d.prop_type())
    var fresh = dag_view(w.d, replacement, b).constant()[0]
    assert_equal(head._head, fresh._head, "checkout reuses the same raw head")
    try:
        _ = head.same_as(fresh)
        raise LibError(LibErrorKind.FORMAT, "escaped inspected head must stay stale")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
    try:
        _ = captured.same_as(DagTheory(w.d))
        raise LibError(LibErrorKind.FORMAT, "theory reuse cannot revive capture")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
    try:
        _ = index.declaration(w.d, UInt64(fresh._head))
        raise LibError(LibErrorKind.FORMAT, "index cannot reinterpret a replaced row")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
    try:
        _ = query.theory(w.d, b)
        raise LibError(LibErrorKind.FORMAT, "query cannot revive a replaced theory")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
    var transaction = w.d.transaction()
    var local = w.d.fix(w.d.base(), "x", w.d.prop_type())[1]
    var local_id = dag_view(w.d, local, b).local()
    var inside = DagTheory(w.d)
    transaction.discard()
    try:
        _ = inside.same_as(DagTheory(w.d))
        raise LibError(LibErrorKind.FORMAT, "scope capture is stale even if theory row predated scope")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
    try:
        _ = local_id.same_as(local_id)
        raise LibError(LibErrorKind.FORMAT, "escaped local identity remains stale")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
    var child = w.d.fork(10_000_000)
    var child_capture = DagTheory(child)
    w.d.merge(child)
    try:
        child_capture._check(child)
        raise LibError(LibErrorKind.FORMAT, "merged owner invalidates capture")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
    var sealed = DagTheory(w.d)
    _ = w.d.seal()
    try:
        sealed._check(w.d)
        raise LibError(LibErrorKind.FORMAT, "sealed owner invalidates capture")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)


@fieldwise_init
struct Propose(Engine):
    var frame: Frame
    var term: Expr
    var claim: Bool

    def descriptor(self) -> EngineDescriptor:
        return EngineDescriptor("proposal", "1", [])

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        var out = EngineDelta(d)
        if self.claim:
            out.claims.append(ExternalClaim(self.term, "q", "d", "1"))
        else:
            out.goals.append(GoalRequest(self.frame, self.term, 1000))
        return out^


def boundaries() raises:
    var w = Workspace()
    var b = Budget(100_000_000)
    var truth = w.d.true_()
    var recipe = Recipe(w.d)
    recipe.root = recipe.add(RecipeStep.stored(w.d.truth(w.frame)))
    var id = w.facts.add(w.frame, truth, recipe^)
    var q = QueryView(w.d, w.store, w.facts, w.bundles, w.expanders, w.engines)
    var initial = b.remaining
    _ = q.fact(w.d, id, b)
    var cost = initial - b.remaining
    var before = w.d._state[].ws[][].verified_view().count[T_PROOF]()
    var short = Budget(cost - 1)
    try:
        _ = q.fact(w.d, id, short)
        raise LibError(LibErrorKind.FORMAT, "one unit short cannot return a fact")
    except error:
        assert_equal(error.kind, LibErrorKind.LIMIT)
    assert_equal(w.d._state[].ws[][].verified_view().count[T_PROOF](), before, "failed query read retains no proof rows")
    var exact = Budget(cost)
    _ = q.fact(w.d, id, exact)
    assert_equal(exact.remaining, UInt64(0))
    var engine = Inspect(0)
    _ = engine_recipe(w.d, engine, q, GoalRequest(w.frame, truth, 100_000), b)
    var later = w.d.symbol("late", w.d.prop_type())
    var proposer = Propose(w.d.base(), truth, False)
    try:
        _ = run_one(w.d, proposer, q, EngineEvent.resume(), b)
        raise LibError(LibErrorKind.FORMAT, "later output frame rejected")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    proposer = Propose(w.frame, later, True)
    try:
        _ = run_one(w.d, proposer, q, EngineEvent.resume(), b)
        raise LibError(LibErrorKind.FORMAT, "later external claim rejected")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)



@fieldwise_init
struct Close(Engine):
    def descriptor(self) -> EngineDescriptor:
        return EngineDescriptor("close-owner", "1", [])

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        _ = d.seal()
        return EngineDelta(d)


def hidden_inputs() raises:
    var w = Workspace()
    var b = Budget(100_000_000)
    var erase = _definition(w.d)
    var q = QueryView(w.d, w.store, w.facts, w.bundles, w.expanders, w.engines)
    var t = w.d.declare_type("later_type")
    var erased = erase.symbol([t])
    try:
        _ = dag_view(w.d, q.theory(w.d, b), erased, b)
        raise LibError(LibErrorKind.FORMAT, "erased authored argument must be visible")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    var local = w.d.fix(w.d.base(), "late_local", w.d.prop_type())[1]
    var proposer = Propose(w.d.base(), local, True)
    try:
        _ = run_one(w.d, proposer, q, EngineEvent.resume(), b)
        raise LibError(LibErrorKind.FORMAT, "external local scope must be visible")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    var closer = Close()
    try:
        _ = run_one(w.d, closer, q, EngineEvent.resume(), b)
        raise LibError(LibErrorKind.FORMAT, "callback cannot invalidate query then return empty delta")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)

def main() raises:
    captures()
    lifetimes()
    boundaries()
    hidden_inputs()
    print("PASS captured query, typed identities and engine boundaries")
