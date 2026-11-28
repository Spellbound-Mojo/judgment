# output: library ok: derived recipes recheck and imported sources survive theorem labels
"""Check the linked library's derived rules, recipes, and provenance labels on `Session`."""
from std.testing import assert_equal, assert_true
from judgment_shell import (
    ClaimTable, DependencyClass, EngineRegistry, ExpanderRegistry, FactTable,
    Operand, Recipe, RecipeStep, Session, equal_of_iff, iff_intro,
    label, register_derived_rules, run,
)
from termbank import Budget


def main() raises:
    var session = Session(work=1000000)
    var budget = Budget(100000)
    var root = session.base()
    var truth = session.true_()
    var assumed = session.assume(root, truth)
    var identity = session.imp_intro(assumed, session.hypothesis(assumed))
    var direct = equal_of_iff(session, iff_intro(session, identity, identity))
    var expected = session.eq_refl(root, truth).statement()
    assert_equal(direct.statement().node(), expected.node())

    var expanders = ExpanderRegistry()
    register_derived_rules(expanders, budget)
    var recipe = Recipe(session)
    var premise = recipe.add(RecipeStep.stored(identity))
    var equivalent = recipe.add(RecipeStep.derived("iff_intro", [Operand.step(premise), Operand.step(premise)]))
    recipe.root = recipe.add(RecipeStep.derived("equal_of_iff", [Operand.step(equivalent)]))
    var facts = FactTable(session)
    assert_true(recipe.is_closed(facts, expanders, budget))
    var engines = EngineRegistry()
    var ran = run(session, recipe, facts, expanders, engines, budget)
    assert_equal(ran.step.statement().node(), expected.node())

    var ax = session.axiom("probe.axiom", truth)
    var proven = session.prove_step("probe.proven", session.cite(ax))
    var cited = session.cite(proven)
    var claims = ClaimTable(session)
    var evidence = label(session, claims, cited, budget)
    assert_true(DependencyClass.UNCLASSIFIED in evidence.classes)
    assert_true(DependencyClass.THEOREM in evidence.classes)
    print("library ok: derived recipes recheck and imported sources survive theorem labels")
