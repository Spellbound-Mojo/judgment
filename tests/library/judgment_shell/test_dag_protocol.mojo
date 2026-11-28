"""One-event engine execution over the bank session (P5.2: `protocol`), as the old `test_protocol`,
`test_protocol_failures` and `test_protocol_views`.

A store-rewriting engine proposes a conversion and exact evidence whose recipes prove the independently stated
guarded equality; the recipe bridge and a SEARCH callback select checked evidence; goal caps keep unspent outer
allowance. Mismatched candidates, ill-typed goals and claims, foreign deltas, replenished budgets, bad descriptors,
malformed events and foreign sessions are refused with the old kinds, and nothing becomes a fact. Fact reads check
their advertised propositions, bundle reads copy and are budgeted, stale bundle handles are refused, and transform
results keep their handles and check their owners.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_handles import Expr, Frame, Step, dag_arrow, forall, implies
from judgment_shell.ws_session import Session
from judgment_shell._dag_bundle_records import LawBundle
from judgment_shell._dag_conversions import RewriteWith
from judgment_shell._dag_guards import Guard, meaning
from judgment_shell._dag_protocol import Engine, engine_recipe, run_one
from judgment_shell._dag_protocol_records import (
    Capability, ConversionCandidate, EngineDelta, EngineDescriptor, EngineEvent,
    EvidenceCandidate, ExternalClaim, GoalRequest, TransformResult,
)
from judgment_shell._dag_query import QueryView
from judgment_shell._dag_recipes import EngineRegistry, ExpanderRegistry, FactId, FactTable, Recipe
from judgment_shell._dag_recipes import RecipeStep
from judgment_shell._dag_run import dag_run
from judgment_shell._dag_store import TheoremStore, _authored, _side
from judgment_shell._theorem_ids import TheoremId
from library.support.dag_identity import checked_bank


def _code(kind: LibErrorKind) -> Int:
    return Int(kind.code)


def _equation_left(proposition: Expr) raises LibError -> Optional[Expr]:
    # The left side of an authored equation, or of an authored implication's equation conclusion.
    var body = proposition
    if _authored(body, 2, "→"):
        body = _side(body, 1)
    if not _authored(body, 2, "="):
        return None
    return _side(body, 0)


@fieldwise_init
struct _Rewrite(Engine):
    var theorem: TheoremId
    var calls: Int

    def descriptor(self) -> EngineDescriptor:
        return EngineDescriptor("toy-rewrite", "1", [Capability.PROVE, Capability.REWRITE])

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        self.calls += 1
        var delta = EngineDelta(d)
        var frame: Frame
        var input: Expr
        if event.kind() == EngineEvent.TRANSFORM:
            var data = event.as_transform()
            frame = data[0]
            input = data[1]
        elif event.kind() == EngineEvent.NEW_GOAL:
            var goal = event.as_goal()
            var left = _equation_left(goal.proposition)
            if not left:
                return delta^
            frame = goal.frame
            input = left.value()
        else:
            return delta^
        var rewrite = RewriteWith(d, view.store(), self.theorem, budget)
        var candidate = rewrite.convert(d, frame, input, budget)
        if not candidate:
            return delta^
        var converted = candidate.take()
        var recipe = Recipe(d)
        recipe.root = recipe.add(RecipeStep.stored(converted.proof))
        if event.kind() == EngineEvent.NEW_GOAL:
            var proposition = converted.proof.statement()
            if proposition.node() == event.as_goal().proposition.node():
                delta.evidence.append(EvidenceCandidate(frame, proposition, recipe^))
        else:
            var guard = Guard.top(d)
            swap(guard, converted.guard)
            delta.conversions.append(ConversionCandidate(frame, input, converted.output, guard^, recipe^))
        return delta^


@fieldwise_init
struct _Reflexivity(Engine):
    def descriptor(self) -> EngineDescriptor:
        return EngineDescriptor("toy-reflexivity", "1", [Capability.PROVE])

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        var delta = EngineDelta(d)
        if event.kind() != EngineEvent.NEW_GOAL:
            return delta^
        var goal = event.as_goal()
        var left = _equation_left(goal.proposition)
        if not left:
            return delta^
        var proof = d.eq_refl(goal.frame, left.value())
        var actual = proof.statement()
        if actual.node() == goal.proposition.node():
            var recipe = Recipe(d)
            recipe.root = recipe.add(RecipeStep.stored(proof))
            delta.evidence.append(EvidenceCandidate(goal.frame, actual, recipe^))
        return delta^


def _reflexivity_callback(d: Session, query: Expr, frame: Frame,
                          mut budget: Budget) raises LibError -> Recipe:
    var store = TheoremStore(d)
    var facts = FactTable(d)
    var bundles = List[LawBundle]()
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var view = QueryView(d, store, facts, bundles, expanders, engines)
    var engine = _Reflexivity()
    return engine_recipe(d, engine, view, GoalRequest(frame, query, budget.remaining), budget)


@fieldwise_init
struct _Proposals(Engine):
    var mode: Int
    var frame: Frame
    var proposition: Expr
    var input: Expr
    var output: Expr
    var proof: Step
    var foreign: Frame
    var calls: Int

    def descriptor(self) -> EngineDescriptor:
        if self.mode == 8:
            return EngineDescriptor("bad", "1", [Capability.PROVE, Capability.PROVE])
        return EngineDescriptor("proposals", "1", [Capability.PROVE])

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        self.calls += 1
        var delta = EngineDelta(d)
        var recipe = Recipe(d)
        recipe.root = recipe.add(RecipeStep.stored(self.proof))
        if self.mode == 0 or self.mode == 1:
            delta.evidence.append(EvidenceCandidate(self.frame, self.proposition, recipe^))
        elif self.mode == 2:
            delta.conversions.append(
                ConversionCandidate(self.frame, self.input, self.output, Guard.top(d), recipe^))
        elif self.mode == 3:
            delta.conversions.append(
                ConversionCandidate(self.frame, self.input, self.output, Guard.atom(self.proposition), recipe^))
        elif self.mode == 4:
            delta.goals.append(GoalRequest(self.frame, self.input, 10))
        elif self.mode == 5:
            delta.claims.append(ExternalClaim(self.input, "external?", "decider", "1"))
        elif self.mode == 6:
            # A delta owned by another session.
            delta._state = self.foreign._state.copy()
        elif self.mode == 7:
            budget.remaining += 1
        elif self.mode == 9:
            delta.evidence.append(EvidenceCandidate(self.frame, self.proposition, Recipe(d)))
        elif self.mode == 10:
            delta.goals.append(GoalRequest(self.frame, self.proposition, 10))
            delta.claims.append(ExternalClaim(self.proposition, "external?", "decider", "1"))
        return delta^


def test_protocol() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bview = w[].view()
    var d = Session._over(bank, bview, 0, bview.top())
    var t = d.declare_type("T")
    var a = d.symbol("a", t)
    var f = d.symbol("f", dag_arrow(t, t))
    var g = d.symbol("g", dag_arrow(t, t))
    var p = d.symbol("P", d.prop_type())
    var x = d.bound_var("x", t)
    var law = d.axiom("rewrite", forall(x, implies(p, f(x) == g(x))))
    var base = d.base()
    var budget = Budget(100_000_000)
    var store = TheoremStore(d)
    var id = store.register(d, law, Optional[Step](None), budget)
    var facts = FactTable(d)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    engines.register("refl", _reflexivity_callback, budget)
    var proof = d.eq_refl(base, a)
    var fact_recipe = Recipe(d)
    fact_recipe.root = fact_recipe.add(RecipeStep.stored(proof))
    var fact_id = facts.add(base, proof.statement(), fact_recipe^)
    var bundles = List[LawBundle]()
    var query = QueryView(d, store, facts, bundles, expanders, engines)
    assert_true(query.fact_count() == 1 and query.bundle_count() == 0,
                "the read-only query view exposes the selected workspace")
    var checked_fact = query.fact(d, fact_id, budget)
    assert_equal(checked_fact.statement().node(), (a == a).node(),
                 "fact reads execute and validate their advertised recipes")
    var engine = _Rewrite(id, 0)
    var input = f(a)
    var output = g(a)
    var expected = implies(p, input == output)
    var transformed = run_one(d, engine, query, EngineEvent.transform(base, input), budget)
    assert_true(len(transformed.conversions) == 1 and len(transformed.evidence) == 0,
                "the toy store engine proposes a conversion")
    ref candidate = transformed.conversions[0]
    assert_true(candidate.frame.context() == base.context() and candidate.input.node() == input.node()
                and candidate.output.node() == output.node(),
                "the candidate names the independent expected conversion")
    var direct = dag_run(d, candidate.recipe, facts, expanders, engines, budget)
    assert_equal(direct.step.statement().node(), expected.node(),
                 "the candidate recipe proves exactly the guarded equality")
    var goal = GoalRequest(base, expected, 1_000_000)
    var evidence = run_one(d, engine, query, EngineEvent.new_goal(goal), budget)
    assert_true(len(evidence.evidence) == 1 and evidence.evidence[0].proposition.node() == expected.node(),
                "the toy engine returns an exact requested evidence candidate")
    var adapted = engine_recipe(d, engine, query, goal, budget)
    assert_equal(len(adapted.steps), 1, "the bridge returns the checked candidate as one stored step")
    assert_equal(dag_run(d, adapted, facts, expanders, engines, budget).step.statement().node(), expected.node(),
                 "the protocol-to-recipe bridge selects checked matching evidence")
    var resumed = run_one(d, engine, query, EngineEvent.resume(), budget)
    var informed = run_one(d, engine, query, EngineEvent.new_fact(proof), budget)
    assert_true(len(resumed.goals) == 0 and len(informed.evidence) == 0 and engine.calls == 5,
                "stateful engines receive one call per event, including resume and new fact")
    var search = Recipe(d)
    var equation = a == a
    search.root = search.add(RecipeStep.search("refl", equation, base))
    var searched = dag_run(d, search, facts, expanders, engines, budget)
    assert_equal(searched.step.statement().node(), equation.node(),
                 "a EngineRegistry callback can dispatch through the full protocol")
    var previous = engine.calls
    var bounded = Budget(1000)
    var kind = -1
    try:
        _ = run_one(d, engine, query, EngineEvent.new_goal(GoalRequest(base, expected, 0)), bounded)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.LIMIT), "a zero goal allowance cannot run an engine")
    assert_true(bounded.remaining == 1000 and engine.calls == previous,
                "goal caps preserve unspent outer allowance and stop before the engine")
    assert_equal(query.fact_count(), 1, "running engines and SEARCH does not publish facts")


def _expected(mode: Int) -> Int:
    if mode == 7 or mode == 8 or mode == 9:
        return _code(LibErrorKind.FORMAT)
    if mode == 6:
        return _code(LibErrorKind.WRONG_KERNEL)
    return _code(LibErrorKind.SHAPE)


def test_failures() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bview = w[].view()
    var d = Session._over(bank, bview, 0, bview.top())
    var other_bank = DagBank()
    var ow = ArcPointer(other_bank.writer())
    checked_bank(other_bank, ow)
    var oview = ow[].view()
    var other = Session._over(other_bank, oview, 0, oview.top())
    var foreign = other.base()
    var p = d.symbol("P", d.prop_type())
    var q = d.symbol("Q", d.prop_type())
    var t = d.declare_type("T")
    var a = d.symbol("a", t)
    var base = d.base()
    var truth = d.truth(base)
    var true_term = truth.statement()
    var refl = d.eq_refl(base, p)
    var child = d.assume(base, p)
    var budget = Budget(100_000_000)
    var store = TheoremStore(d)
    var facts = FactTable(d)
    var bundles = List[LawBundle]()
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var query = QueryView(d, store, facts, bundles, expanders, engines)
    for mode in range(10):
        var engine = _Proposals(mode, child if mode == 1 else base, true_term if mode == 1 else p,
                                a if mode == 4 or mode == 5 else p, q, refl if mode == 2 or mode == 3 else truth,
                                foreign, 0)
        var allowance = Budget(1_000_000)
        var kind = -1
        try:
            _ = run_one(d, engine, query, EngineEvent.resume(), allowance)
        except e:
            kind = Int(e.kind.code)
        assert_equal(kind, _expected(mode),
                     String("candidate, scope, type, owner, descriptor and budget refusals are typed: mode ", mode))
        assert_equal(query.fact_count(), 0, "failed engine steps publish no facts")
    var engine = _Proposals(10, base, p, p, q, truth, foreign, 0)
    var proposals = run_one(d, engine, query, EngineEvent.resume(), budget)
    assert_true(len(proposals.goals) == 1 and len(proposals.claims) == 1 and len(proposals.evidence) == 0,
                "well-scoped goals and external metadata remain proposals")
    assert_equal(query.fact_count(), 0, "the harness does not publish evidence")
    var kind = -1
    try:
        _ = engine_recipe(d, engine, query, GoalRequest(base, p, 10000), budget)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.NO_MATCH), "claims alone do not satisfy a SEARCH proof request")
    var unrelated = _Proposals(0, base, true_term, p, q, truth, foreign, 0)
    kind = -1
    try:
        _ = engine_recipe(d, unrelated, query, GoalRequest(base, p, 10000), budget)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.NO_MATCH), "the bridge selects the exact requested proposition")
    var calls = engine.calls
    for variant in range(3):
        var event = EngineEvent(EngineEvent.RESUME, None, truth, None, None)
        if variant == 1:
            event = EngineEvent(255, None, None, None, None)
        elif variant == 2:
            event = EngineEvent(EngineEvent.NEW_GOAL, None, None, None, None)
        kind = -1
        try:
            _ = run_one(d, engine, query, event, budget)
        except e:
            kind = Int(e.kind.code)
        assert_equal(kind, _code(LibErrorKind.FORMAT), "malformed event representations are refused")
        assert_equal(engine.calls, calls, "the event is checked before calling the engine")
    var short = Budget(1000)
    kind = -1
    try:
        _ = run_one(d, engine, query, EngineEvent.new_goal(GoalRequest(base, p, 5)), short)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.LIMIT), "goal work cannot borrow its unused outer allowance")
    assert_true(short.remaining >= 995 and short.remaining <= 1000, "exhaustion debits only the work within the cap")
    for which in range(2):
        kind = -1
        try:
            if which == 0:
                _ = query.fact(d, FactId(0), budget)
            else:
                _ = query.bundle(d, 0, budget)
        except e:
            kind = Int(e.kind.code)
        assert_equal(kind, _code(LibErrorKind.FORMAT), "query indices have explicit errors")
    kind = -1
    try:
        _ = run_one(other, engine, query, EngineEvent.resume(), budget)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.WRONG_KERNEL), "the query owner is checked before dispatch")
    kind = -1
    try:
        _ = run_one(d, engine, query, EngineEvent.transform(foreign, p), budget)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.WRONG_KERNEL), "event frames belong to the session")


def test_views() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bview = w[].view()
    var d = Session._over(bank, bview, 0, bview.top())
    var other_bank = DagBank()
    var ow = ArcPointer(other_bank.writer())
    checked_bank(other_bank, ow)
    var oview = ow[].view()
    var other = Session._over(other_bank, oview, 0, oview.top())
    var p = d.symbol("P", d.prop_type())
    var base = d.base()
    var budget = Budget(100_000_000)
    var store = TheoremStore(d)
    var facts = FactTable(d)
    var recipe = Recipe(d)
    recipe.root = recipe.add(RecipeStep.stored(d.truth(base)))
    var id = facts.add(base, p, recipe^)
    var bundles: List[LawBundle] = [LawBundle(d, "Generic", [], [])]
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var query = QueryView(d, store, facts, bundles, expanders, engines)
    var kind = -1
    try:
        _ = query.fact(d, id, budget)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.SHAPE), "a query fact is returned only after its proposition is verified")
    var copied = query.bundle(d, 0, budget)
    copied.schema = "changed"
    assert_equal(query.bundle(d, 0, budget).schema, "Generic", "bundle reads copy without exposing mutation")
    var short = Budget(0)
    kind = -1
    try:
        _ = query.bundle(d, 0, short)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.LIMIT), "query reads are budgeted")
    var snapshot = d.snapshot()
    var temporary = d.symbol("temporary", d.prop_type())
    var stale_bundles: List[LawBundle] = [LawBundle(d, "Generic", [("c", temporary)], [])]
    var stale = QueryView(d, store, facts, stale_bundles, expanders, engines)
    d.rollback(snapshot)
    kind = -1
    try:
        _ = stale.bundle(d, 0, budget)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.KERNEL), "bundle reads refuse stale handles")
    var foreign_bundles: List[LawBundle] = [LawBundle(other, "Generic", [], [])]
    var mixed = QueryView(d, store, facts, foreign_bundles, expanders, engines)
    kind = -1
    try:
        _ = mixed.bundle(d, 0, budget)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.WRONG_KERNEL), "bundle reads refuse another session's bundle")
    var equality = d.eq_refl(base, p)
    var strict = TransformResult.strict(p, equality)
    assert_true(strict.kind() == TransformResult.STRICT and strict.output().node() == p.node()
                and strict.judgment().proof() == equality.proof(),
                "a strict result retains the proposed output and actual proof handle")
    var assumed = d.assume(base, p)
    var conditional_proof = d.imp_intro(assumed, d.eq_refl(assumed, p))
    var conditional = TransformResult.conditional(p, Guard.atom(p), conditional_proof)
    var condition = conditional.guard(budget)
    assert_true(meaning(d, condition, budget).node() == p.node()
                and conditional.judgment().proof() == conditional_proof.proof(),
                "conditional results preserve the caller-supplied guard and proof")
    var branches = List[Tuple[Guard, Expr]]()
    branches.append((Guard.atom(p), p))
    var piecewise = TransformResult.piecewise(branches^, conditional_proof, budget)
    assert_true(piecewise.kind() == TransformResult.PIECEWISE and len(piecewise.branches()) == 1,
                "piecewise records own their branches for later coordinator validation")
    var absent = TransformResult.no_result("no matching equation")
    assert_true(absent.kind() == TransformResult.NO_RESULT and absent.reason() == "no matching equation",
                "no-result diagnostics remain separate from evidence")
    kind = -1
    try:
        _ = absent.judgment()
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.SHAPE), "outcome accessors check their variants")
    var foreign = other.truth(other.base()).statement()
    kind = -1
    try:
        _ = TransformResult.strict(foreign, equality)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, _code(LibErrorKind.WRONG_KERNEL), "outcome ownership is explicit")


def run() raises:
    """Run the test's checks."""
    test_protocol()
    test_failures()
    test_views()
    print("test_dag_protocol: ok")


def main() raises:
    run()
