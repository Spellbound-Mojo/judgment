"""Captured binder reads through current and explicit theory queries and recipe replay."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_handles import Expr, Step, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_bundle_records import LawBundle
from judgment_shell._dag_query import QueryView, dag_query_view
from judgment_shell._dag_protocol import Engine, run_one, engine_recipe
from judgment_shell._dag_protocol_records import EngineDelta, EngineDescriptor, EngineEvent, EvidenceCandidate, ConversionCandidate, GoalRequest
from judgment_shell._dag_recipes import FactTable, ExpanderRegistry, EngineRegistry, Recipe, RecipeStep
from judgment_shell._dag_store import TheoremStore
from judgment_shell._dag_guards import Guard
from judgment_shell._dag_views import dag_view, open_binder_at
from library.judgment_shell.ws_literal_fixture import _Int
from library.judgment_shell.ws_session_fixture import _core


@fieldwise_init
struct Captured(Engine):
    var term: Expr
    var head: Expr
    var reject: Optional[Expr]
    var calls: Int
    var value: Expr
    var condition: Expr
    var comparison: Step
    var callback_top: UInt64

    def descriptor(self) -> EngineDescriptor:
        return EngineDescriptor("captured-binder", "1", [])

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        self.calls += 1
        var goal = event.as_goal()
        _ = dag_view(d, view.theory(d, budget), self.term, budget).kind()
        var head = dag_view(d, view.theory(d, budget), self.head, budget).constant()[0]
        _ = head.declaration(d)
        var opened = open_binder_at(d, goal.frame, self.term, "callback", budget, internal=True)
        var closed = d.lambda_at(opened[0], opened[1], opened[2])
        if closed.node() != self.term.node():
            raise LibError(LibErrorKind.SHAPE, "captured callback changed the binder")
        var proof = d.eq_refl(goal.frame, closed)
        var recipe = Recipe(d)
        recipe.root = recipe.add(RecipeStep.stored(proof))
        var result = EngineDelta(d)
        result.evidence.append(EvidenceCandidate(goal.frame, goal.proposition, recipe^))
        var conversion = Recipe(d)
        conversion.root = conversion.add(RecipeStep.stored(self.comparison))
        result.conversions.append(ConversionCandidate(goal.frame, self.value, self.value,
                                                          Guard.atom(self.condition), conversion^))
        if self.reject:
            result.goals.append(GoalRequest(goal.frame, self.reject.value(), 100_000))
        self.callback_top = d._state[].ws[][].verified_view().top()
        return result^


def main() raises:
    var z = _Int(Session.open(_core(), 100_000_000))
    var add = z.acu_laws(z.add, z.zero, "add")
    var mul = z.acu_laws(z.mul, z.one, "mul")
    _ = z.d.acu_operator(z.add, z.zero, add[0], add[1], add[2])
    var frame = z.d.base()
    var term = dag_lambda(z.x, z.mul(z.x, z.one))
    var truth = z.d.eq_refl(frame, term).statement()
    var h = z.d.assume(frame, z.d.true_())
    var comparison = z.d.imp_intro(h, z.d.eq_refl(h, z.one))
    var budget = Budget(100_000_000)
    var store = TheoremStore(z.d)
    var facts = FactTable(z.d)
    var bundles = List[LawBundle]()
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var query = dag_query_view(z.d, store, facts, bundles, expanders, engines)
    var fixed = query.theory(z.d, budget)
    _ = z.d.acu_operator(z.mul, z.one, mul[0], mul[1], mul[2])
    var late = z.d.symbol("late", z.d.prop_type())
    var explicit = dag_query_view(z.d, fixed, store, facts, bundles, expanders, engines)
    # These are new receipts authored only after the registration; query admission
    # checks their unchanged nodes, while captured construction still rejects them.
    var late_one = z.d.import_symbol("one")
    var late_true = z.d.true_()
    var engine = Captured(term, z.mul, None, 0, late_one, late_true, comparison, 0)
    var ie = Captured(term, z.mul, None, 0, late_one, late_true, comparison, 0)
    var goal = GoalRequest(frame, truth, 1_000_000)
    _ = run_one(z.d, engine, query, EngineEvent.new_goal(goal), budget)
    _ = run_one(z.d, ie, explicit, EngineEvent.new_goal(goal), budget)
    _ = engine_recipe(z.d, engine, query, goal, budget)
    _ = engine_recipe(z.d, ie, explicit, goal, budget)
    assert_equal(engine.calls, 2)
    assert_equal(ie.calls, 2)
    try:
        _ = z.d.eq_refl(frame, late_one)
        raise LibError(LibErrorKind.FORMAT, "query verification changed the original construction receipt")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    try:
        _ = run_one(z.d, engine, query, EngineEvent.new_goal(GoalRequest(frame, late, 100_000)), budget)
        raise LibError(LibErrorKind.FORMAT, "out-of-theory input reached engine")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    assert_equal(engine.calls, 2)
    engine.reject = late
    var escaped = False
    try:
        _ = run_one(z.d, engine, query, EngineEvent.new_goal(goal), budget)
        escaped = True
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)
    assert_true(not escaped, "a rejected output returns no partial delta")
    # Engine-owned state/rows deliberately survive (run_one contract). Rejection
    # occurs before recipe validation and adds no rows beyond the callback itself.
    assert_equal(z.d._state[].ws[][].verified_view().top(), engine.callback_top)
    engine.reject = None
    _ = engine_recipe(z.d, engine, query, goal, budget)
    var measured = Budget(1_000_000)
    _ = run_one(z.d, engine, query, EngineEvent.new_goal(goal), measured)
    var cost = UInt64(1_000_000) - measured.remaining
    var short = Budget(cost - 1)
    try:
        _ = run_one(z.d, engine, query, EngineEvent.new_goal(goal), short)
        raise LibError(LibErrorKind.FORMAT, "one-short protocol check returned a delta")
    except error:
        assert_equal(error.kind, LibErrorKind.LIMIT)
    var exact = Budget(cost)
    _ = run_one(z.d, engine, query, EngineEvent.new_goal(goal), exact)
    assert_equal(exact.remaining, UInt64(0))
    print("PASS captured engine callbacks, recipes, predispatch refusal and atomic retry")
