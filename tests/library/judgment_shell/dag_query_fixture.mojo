"""Shared workspace and engines for captured-query runtime and compiler contracts."""
from termbank import Budget
from judgment_shell.errors import LibError
from judgment_shell._ws_handles import Expr, Frame
from judgment_shell.ws_session import Session
from judgment_shell._dag_bundle_records import LawBundle
from judgment_shell._dag_protocol import Engine
from judgment_shell._dag_protocol_records import EngineDelta, EngineDescriptor, EngineEvent, EvidenceCandidate
from judgment_shell._dag_query import QueryView
from judgment_shell._dag_recipes import EngineRegistry, ExpanderRegistry, FactTable, Recipe, RecipeStep
from judgment_shell._dag_store import TheoremStore
from judgment_shell._dag_views import dag_view
from library.judgment_shell.ws_session_fixture import _core


struct Workspace(Movable):
    var d: Session
    var p: Expr
    var frame: Frame
    var store: TheoremStore
    var facts: FactTable
    var bundles: List[LawBundle]
    var expanders: ExpanderRegistry
    var engines: EngineRegistry

    def __init__(out self) raises:
        self.d = Session.open(_core(), 100_000_000)
        self.p = self.d.symbol("P", self.d.prop_type())
        self.frame = self.d.base()
        self.store = TheoremStore(self.d)
        self.facts = FactTable(self.d)
        self.bundles = []
        self.expanders = ExpanderRegistry()
        self.engines = EngineRegistry()


@fieldwise_init
struct Inspect(Engine):
    var calls: Int

    def descriptor(self) -> EngineDescriptor:
        return EngineDescriptor("capture-inspection", "1", [])

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        self.calls += 1
        var result = EngineDelta(d)
        if event.kind() == EngineEvent.TRANSFORM:
            _ = dag_view(d, view.theory(d, budget), event.as_transform()[1], budget).kind()
        if event.kind() == EngineEvent.NEW_GOAL:
            var goal = event.as_goal()
            var proof = d.truth(goal.frame)
            var recipe = Recipe(d)
            recipe.root = recipe.add(RecipeStep.stored(proof))
            result.evidence.append(EvidenceCandidate(goal.frame, proof.statement(), recipe^))
        return result^


@fieldwise_init
struct InspectHead(Engine):
    var term: Expr
    var calls: Int

    def descriptor(self) -> EngineDescriptor:
        return EngineDescriptor("typed-head-inspection", "1", [])

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        self.calls += 1
        var head = dag_view(d, view.theory(d, budget), self.term, budget).constant()[0]
        _ = head.declaration(d)
        return EngineDelta(d)
