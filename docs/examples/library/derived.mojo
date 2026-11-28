"""Use direct derived rules and check their recipe forms in a session."""
from std.testing import assert_true
from judgment_shell import (
    EngineRegistry, ExpanderRegistry, FactTable, Operand, Props, Recipe,
    RecipeStep, Session, connective_laws, equal_of_iff, iff_intro,
    register_derived_rules, run,
)
from termbank import Budget


def main() raises:
    var s = Session()
    var root = s.base()
    var truth = s.true_()
    var assumed = s.assume(root, truth)
    var identity = s.imp_intro(assumed, s.hypothesis(assumed))
    var equivalent = iff_intro(s, identity, identity)
    var equal = equal_of_iff(s, equivalent)
    var props = Props(s)
    var expected = props.eq(truth, truth)
    assert_true(equal.statement().same_as(expected))

    var budget = Budget(100000)
    var expanders = ExpanderRegistry()
    register_derived_rules(expanders, budget)
    var recipe = Recipe(s)
    var premise = recipe.add(RecipeStep.stored(identity))
    var iff_step = recipe.add(RecipeStep.derived("iff_intro", [Operand.step(premise), Operand.step(premise)]))
    recipe.root = recipe.add(RecipeStep.derived("equal_of_iff", [Operand.step(iff_step)]))
    var facts = FactTable(s)
    var engines = EngineRegistry()
    var result = run(s, recipe, facts, expanders, engines, budget)
    assert_true(result.step.statement().same_as(expected))

    var laws = connective_laws(s, budget)
    _ = laws.and_assoc.statement()
    _ = laws.or_unit.statement()
    print("derived rules and constructive laws: ok")
