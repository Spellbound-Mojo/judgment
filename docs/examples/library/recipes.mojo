"""Execute a closed recipe in a session and verify its checked conclusion."""
from std.testing import assert_equal, assert_true
from judgment_core import RuleTag
from judgment_shell import EngineRegistry, ExpanderRegistry, FactTable, Operand, Recipe, RecipeStep, Session, run
from termbank import Budget


def main() raises:
    var s = Session()
    var context = s.base()
    var recipe = Recipe(s)
    var truth = recipe.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(context)]))
    var both = recipe.add(RecipeStep.rule(RuleTag.AND_INTRO, [Operand.step(truth), Operand.step(truth)]))
    recipe.root = recipe.add(RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(both)]))
    var facts = FactTable(s)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var budget = Budget(10000)
    assert_equal(recipe.is_closed(facts, expanders, budget), True)
    var direct = run(s, recipe, facts, expanders, engines, budget)
    assert_true(direct.step.statement().same_as(s.true_()))
    assert_equal(len(direct.step.hypotheses()), 0)
    print("recipe execution and checking: ok")
