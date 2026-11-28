# output: library ok: closed recipe replay and label provenance
"""Exercise L-recipes and L-labels against the switched `Session` packages."""
from judgment_core import RuleTag
from judgment_shell import (
    ClaimTable, DependencyClass, EngineRegistry, EvidenceLevel, ExpanderRegistry,
    FactTable, Operand, Recipe, RecipeStep, Session, label, run,
)
from std.testing import assert_equal, assert_true
from termbank import Budget


def main() raises:
    var s = Session()
    var budget = Budget(100000)
    var root = s.base()
    var truth = s.true_()
    var recipe = Recipe(s)
    var t_step = recipe.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(root)]))
    var both = recipe.add(RecipeStep.rule(RuleTag.AND_INTRO, [Operand.step(t_step), Operand.step(t_step)]))
    recipe.root = recipe.add(RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(both)]))
    var facts = FactTable(s)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    assert_true(recipe.is_closed(facts, expanders, budget))
    var result = run(s, recipe, facts, expanders, engines, budget)
    assert_true(result.step.statement().same_as(truth))
    var ax = s.axiom("probe.axiom", truth)
    var claims = ClaimTable(s)
    var ev = label(s, claims, s.cite(ax), budget)
    assert_equal(ev.level, EvidenceLevel.CHECKED)
    assert_true(DependencyClass.UNCLASSIFIED in ev.classes)
    print("library ok: closed recipe replay and label provenance")
