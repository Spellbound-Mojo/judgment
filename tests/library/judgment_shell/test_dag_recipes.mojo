"""Recipe data over the bank session (P5.2: `recipes`), as the old `test_recipes` and the inspection and registry part
of `test_recipe_persistence`.

Structure, citations, closedness (SEARCH and nondeterministic expanders make a recipe open; references, roots and
citation cycles are FORMAT; unknown expanders UNSUPPORTED; foreign tables and handles WRONG_KERNEL; exhausted work
LIMIT), fact inspection (bounded at every allowance, an owned copy, citations not expanded, stale handles KERNEL),
versioned registries and checked accessors.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core import RuleTag
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_handles import Expr, Frame, Step
from judgment_shell.ws_session import Session
from judgment_shell._dag_recipes import (
    EngineRegistry, ExpanderRegistry, FactId, FactTable, Operand, Recipe, RecipeStep, RecipeStepRef,
)
from library.support.dag_identity import checked_bank


def _expand(d: Session, step: RecipeStep, previous: List[Step],
            mut budget: Budget) raises LibError -> Recipe:
    var result = Recipe(d)
    result.root = result.add(RecipeStep.rule(RuleTag.TRUTH, [step.as_derived().operands[0].copy()]))
    return result^


def _search(d: Session, query: Expr, frame: Frame, mut budget: Budget) raises LibError -> Recipe:
    var result = Recipe(d)
    result.root = result.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(frame)]))
    return result^


def _kind(e: LibError) -> Int:
    return Int(e.kind.code)


def test_closedness() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var base = d.base()
    var truth = d.true_()
    var facts = FactTable(d)
    var expanders = ExpanderRegistry()
    var budget = Budget(100000)
    var r = Recipe(d)
    r.root = r.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
    assert_true(r.is_closed(facts, expanders, budget), "a primitive recipe is closed")
    var fact = facts.add(base, truth, r.copy())
    var cited = Recipe(d)
    cited.root = cited.add(RecipeStep.cite(fact))
    assert_true(cited.is_closed(facts, expanders, budget), "a closed citation is closed")
    var open = Recipe(d)
    open.root = open.add(RecipeStep.search("missing", truth, base))
    assert_false(open.is_closed(facts, expanders, budget), "SEARCH makes a recipe open")
    _ = cited.add(RecipeStep.search("missing", truth, base))
    assert_false(cited.is_closed(facts, expanders, budget), "an unused SEARCH also makes it open")
    var got = -1
    var malformed = Recipe(d)
    malformed.root = malformed.add(RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(RecipeStepRef(0))]))
    try:
        _ = malformed.is_closed(facts, expanders, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "a self reference is FORMAT")
    var cycle = Recipe(d)
    cycle.root = cycle.add(RecipeStep.cite(FactId(1)))
    var cyclic = facts.add(base, truth, cycle.copy())
    assert_equal(cyclic.index, 1, "the cycle fixture's table-local index")
    got = -1
    try:
        _ = cycle.is_closed(facts, expanders, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "a citation cycle is FORMAT")
    var zero = Budget(0)
    got = -1
    try:
        _ = r.is_closed(facts, expanders, zero)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "closedness is budgeted")
    var invalid = Recipe(d)
    got = -1
    try:
        _ = invalid.is_closed(facts, expanders, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "an invalid root is FORMAT")
    invalid.root = invalid.add(RecipeStep.cite(FactId(-1)))
    got = -1
    try:
        _ = invalid.is_closed(facts, expanders, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "a missing fact is FORMAT")
    for kind in range(2):
        var unknown = Recipe(d)
        if kind:
            unknown.root = unknown.add(RecipeStep.certificate("absent", [], truth, base))
        else:
            unknown.root = unknown.add(RecipeStep.derived("absent", []))
        got = -1
        try:
            _ = unknown.is_closed(facts, expanders, budget)
        except e:
            got = _kind(e)
        assert_equal(got, Int(LibErrorKind.UNSUPPORTED.code), "an unknown expander is UNSUPPORTED")
    expanders.register_derived("random", _expand, False, budget)
    var random = Recipe(d)
    random.root = random.add(RecipeStep.derived("random", [Operand.context(base)]))
    assert_false(random.is_closed(facts, expanders, budget), "a nondeterministic expander is open")
    # Another session over the same bank: its handles and tables are foreign.
    var other = Session._over(bank, view, 0, view.top())
    var alien_facts = FactTable(other)
    got = -1
    try:
        _ = r.is_closed(alien_facts, expanders, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "closedness checks the table's owner")
    got = -1
    try:
        _ = alien_facts.add(base, truth, r.copy())
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "fact insertion checks ownership")
    var foreign = Recipe(d)
    foreign.root = foreign.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(other.base())]))
    got = -1
    try:
        _ = foreign.is_closed(facts, expanders, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "closedness checks each handle's owner")
    got = -1
    try:
        _ = r.steps[0].as_stored()
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "step accessors are checked")
    got = -1
    try:
        _ = Operand.term(truth).as_decls()
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "operand accessors are checked")
    assert_equal(Int(Operand.context(base).kind()), Int(Operand.CONTEXT), "operand kinds keep their codes")
    assert_equal(Int(Operand.positions([[0]]).kind()), 9, "the last operand code")
    assert_equal(Int(RecipeStep.search("e", truth, base).kind()), 6, "the last step code")
    _ = bank.committed()


def test_inspection() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var base = d.base()
    var truth = d.true_()
    var budget = Budget(1000000)
    var facts = FactTable(d)
    var recipe = Recipe(d)
    recipe.root = recipe.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
    var fact = facts.add(base, truth, recipe.copy())
    var measured = Budget(100000)
    var snapshot = facts.inspect(d, fact, measured)
    assert_true(snapshot.recipe.root.index == 0 and snapshot.proposition.format() == "True",
                "inspection reads the advertised fact")
    snapshot.recipe.root = RecipeStepRef(-1)
    assert_equal(facts.inspect(d, fact, budget).recipe.root.index, 0, "a snapshot's mutation cannot change the fact")
    var cost = 100000 - measured.remaining
    for allowance in range(Int(cost)):
        var short = Budget(UInt64(allowance))
        var got = -1
        try:
            _ = facts.inspect(d, fact, short)
        except e:
            got = _kind(e)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "all snapshot work is bounded")
    var exact = Budget(cost)
    _ = facts.inspect(d, fact, exact)
    assert_equal(Int(exact.remaining), 0, "the exact inspection allowance succeeds")
    var other = Session._over(bank, view, 0, view.top())
    var got = -1
    try:
        _ = facts.inspect(other, fact, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "inspection checks the owner")
    got = -1
    try:
        _ = facts.inspect(d, FactId(100), budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "a missing fact is FORMAT")
    var malformed = Recipe(d)
    malformed.root = malformed.add(RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(RecipeStepRef(0))]))
    var bad = facts.add(base, truth, malformed^)
    got = -1
    try:
        _ = facts.inspect(d, bad, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "inspection rejects forward premises")
    var cyclic = Recipe(d)
    cyclic.root = cyclic.add(RecipeStep.cite(FactId(2)))
    var cycle = facts.add(base, truth, cyclic^)
    assert_equal(facts.inspect(d, cycle, budget).recipe.steps[0].as_cite().index, 2,
                 "inspection does not expand citations")
    # Handles made after a snapshot are stale once the session returns to it (G6).
    var mark = d.snapshot()
    var inner = d.assume(base, truth)
    var stale = Recipe(d)
    stale.root = stale.add(RecipeStep.rule(RuleTag.HYPOTHESIS, [Operand.context(inner), Operand.hyp(inner)]))
    var stale_operand = facts.add(base, truth, stale^)
    var stale_frame = facts.add(inner, truth, recipe.copy())
    d.rollback(mark)
    for id in [stale_operand, stale_frame]:
        got = -1
        try:
            _ = facts.inspect(d, id, budget)
        except e:
            got = _kind(e)
        assert_equal(got, Int(LibErrorKind.KERNEL.code), "a stale handle is KERNEL")
    _ = bank.committed()


def test_registries() raises:
    var budget = Budget(1000000)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    expanders.register_derived("legacy", _expand, True, budget)
    var legacy = expanders.inspect("legacy", False, budget)
    assert_true(legacy.version == "" and legacy.deterministic and not legacy.certificate,
                "legacy registrations are unversioned")
    expanders.register_derived_versioned("same", "derived-v2", _expand, True, budget)
    expanders.register_certificate_versioned("same", "certificate-v3", _expand, False, budget)
    var derived = expanders.inspect("same", False, budget)
    var certificate = expanders.inspect("same", True, budget)
    assert_true(derived.version == "derived-v2" and derived.deterministic and certificate.version == "certificate-v3"
                and not certificate.deterministic, "the namespaces keep independent metadata")
    derived.version = "changed"
    assert_equal(expanders.inspect("same", False, budget).version, "derived-v2", "inspection returns a copy")
    for variant in range(3):
        var got = -1
        try:
            expanders.register_derived_versioned("same" if variant == 0 else "" if variant == 1 else "empty-version",
                                                 "" if variant == 2 else "v", _expand, True, budget)
        except e:
            got = _kind(e)
        assert_equal(got, Int(LibErrorKind.FORMAT.code), "duplicates and empty metadata are FORMAT")
    var zero = Budget(0)
    var got = -1
    try:
        expanders.register_derived_versioned("retry", "1", _expand, True, zero)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "registration is bounded")
    expanders.register_derived_versioned("retry", "1", _expand, True, budget)
    got = -1
    try:
        _ = expanders.inspect("unknown", False, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.UNSUPPORTED.code), "unknown metadata is UNSUPPORTED")
    for kind in range(2):
        got = -1
        try:
            if kind == 0:
                expanders.register_derived("legacy", _expand, True, budget)
            else:
                expanders.register_certificate("same", _expand, True, budget)
        except e:
            got = _kind(e)
        assert_equal(got, Int(LibErrorKind.FORMAT.code), "a duplicate registration is FORMAT")
        got = -1
        try:
            if kind == 0:
                expanders.register_derived("new", _expand, True, zero)
            else:
                expanders.register_certificate("new", _expand, True, zero)
        except e:
            got = _kind(e)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "registration consumes the shared budget")
    engines.register("truth", _search, budget)
    got = -1
    try:
        engines.register("truth", _search, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "a duplicate engine is FORMAT")
    got = -1
    try:
        engines.register("new", _search, zero)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "engine registration is bounded")


def run() raises:
    """Run the test's checks."""
    test_closedness()
    test_inspection()
    test_registries()
    print("test_dag_recipes: ok")


def main() raises:
    run()
