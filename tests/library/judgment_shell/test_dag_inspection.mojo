"""Checked inspection payloads preserve ownership, polymorphic arguments, values and lifetimes."""
from std.testing import assert_equal, assert_true
from apn_mojo import Integer
from termbank import Budget
from termbank.dag import FactKey, FactRow, NodeId, TheoryId, NONE
from judgment_core import LiteralImpl, LiteralValue
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_handles import Step, dag_arrow
from judgment_shell.ws_session import Session
from judgment_shell._dag_views import TermView, dag_type_view, dag_view
from judgment_shell._dag_bundle_records import LawBundle
from judgment_shell._dag_query import QueryView
from judgment_shell._dag_protocol import Engine, run_one
from judgment_shell._dag_protocol_records import EngineDelta, EngineDescriptor, EngineEvent, EvidenceCandidate, GoalRequest
from judgment_shell._dag_recipes import FactTable, ExpanderRegistry, EngineRegistry, Recipe, RecipeStep
from judgment_shell._dag_store import TheoremStore
from library.judgment_shell.ws_session_fixture import _class, _core
from library.judgment_shell.ws_literal_fixture import _Int, _binds



@fieldwise_init
struct _Stored(Engine):
    var proof: Step
    var calls: Int

    def descriptor(self) -> EngineDescriptor:
        return EngineDescriptor("captured-proof", "1", [])

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        self.calls += 1
        var result = EngineDelta(d)
        var goal = event.as_goal()
        var recipe = Recipe(d)
        recipe.root = recipe.add(RecipeStep.stored(self.proof))
        result.evidence.append(EvidenceCandidate(goal.frame, goal.proposition, recipe^))
        return result^

def main() raises:
    var d = Session.open(_core(), 100_000_000)
    var budget = Budget(100_000_000)
    var t = d.declare_type("T")
    var constructor = d.type_constructor("Box", 1)
    var applied = constructor(t)
    var type = dag_type_view(d, applied, budget)
    var head = type.constructor()[0]
    assert_equal(head.declaration(d).declaration(), constructor._decl)
    assert_true(type.constructor()[1][0].same_as(t), "constructor arguments remain typed handles")
    var alpha = d.type_var("a")
    _ = d.symbol("id", dag_arrow(alpha, alpha))
    var instance = d.import_symbol("id", [t])
    var constant = dag_view(d, instance, budget)
    assert_equal(constant.kind(), TermView.CONSTANT)
    assert_equal(len(constant.constant()[1]), 1)
    assert_true(constant.constant()[1][0].same_as(t), "instantiated constant retains exact type arguments")
    var cls = _class(d, "C")
    var sorted = d.type_var("sorted", [cls])
    var variable = dag_type_view(d, sorted, budget)
    assert_equal(variable.variable()[1][0].declaration(), cls._decl)
    var transaction = d.transaction()
    var transient = d.declare_type("transient")
    var escaped = dag_type_view(d, transient, budget).constructor()[0]
    transaction.discard()
    try:
        _ = escaped.declaration(d)
        raise LibError(LibErrorKind.FORMAT, "escaped constructor cannot survive discard")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
    var z = _Int(Session.open(_core(), 100_000_000))
    var laws = z.literal_laws()
    var add = z.acu_laws(z.add, z.zero, "add")
    var mul = z.acu_laws(z.mul, z.one, "mul")
    var frame = z.d.base()
    var before_extension = z.d.truth(frame)
    var store = TheoremStore(z.d)
    var facts = FactTable(z.d)
    var bundles = List[LawBundle]()
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var query = QueryView(z.d, store, facts, bundles, expanders, engines)
    var captured = query.theory(z.d, budget)
    _ = z.d.acu_operator(z.add, z.zero, add[0], add[1], add[2])
    assert_true(captured._signature != z.d._state[].engine.sig, "ACU changes canonical signature")
    # This composite is created only under the newer signature, so there is no old-signature cached fact.
    var cold = z.lt(z.neg(z.one), z.add(z.one, z.one))
    var summary = FactRow(NONE, NONE, NONE, NONE, NONE, NONE, NONE, 0, 0)
    assert_true(not z.d._state[].ws[][].verified_view().fact(
        FactKey(NodeId(cold.node()), TheoryId(captured._signature)), summary), "fixture requires cold checker derivation")
    _ = dag_view(z.d, captured, cold, budget)
    var engine = _Stored(before_extension, 0)
    # The checker validates this newly authored node at the capture's signature.
    # A goal stamped by current true_() cannot reject a genuine stored old-frame proof.
    _ = run_one(z.d, engine, query, EngineEvent.new_goal(GoalRequest(frame, z.d.true_(), 100_000_000)), budget)
    assert_equal(engine.calls, 1)
    _ = z.d.acu_operator(z.mul, z.one, mul[0], mul[1], mul[2])
    var mark = z.d.snapshot()
    var kind = z.d.literal_kind("integers", LiteralImpl.EXACT_INTEGER, z.t, None, _binds(z), laws)
    var two = z.d.literal(kind, LiteralValue(Integer(2)))
    var literal = dag_view(z.d, two, budget)
    var escaped_kind = literal.literal()[0]
    assert_true(escaped_kind.same_as(kind), "literal inspection returns the checked kind")
    assert_equal(String(literal.literal()[1].value()), "2")
    z.d.checkout(mark)
    try:
        _ = escaped_kind.same_as(escaped_kind)
        raise LibError(LibErrorKind.FORMAT, "escaped literal kind cannot survive checkout")
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
    print("PASS checked inspection payloads")
