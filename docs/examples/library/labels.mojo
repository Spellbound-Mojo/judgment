"""Preserve sources and track an external claim through export and discharge."""
from std.testing import assert_equal, assert_true
from judgment_shell import (
    ClaimTable, DependencyClass, EvidenceLevel, Session,
    assume_claim, discharge, export_claims, implies, label, label_unchecked,
)
from termbank import Budget


def main() raises:
    var s = Session()
    var budget = Budget(100000)
    var claims = ClaimTable(s)
    var p = s.prop("example.P")
    var imported = s.axiom("example.imported", p)
    var context = s.base()
    var step = s.use(context, imported)
    var checked = label(s, claims, step, budget)
    assert_equal(checked.level, EvidenceLevel.CHECKED)
    assert_true(DependencyClass.UNCLASSIFIED in checked.classes)

    var assumed = assume_claim(s, claims, context, p, "prove P", "example-decider", "1", budget)
    var result = s.hypothesis(assumed)
    var guarded = export_claims(s, claims, result, [assumed], budget)
    var expected = implies(p, p)
    assert_true(guarded.statement().same_as(expected))
    assert_equal(len(guarded.hypotheses()), 0)
    var conditional = label(s, claims, guarded, budget)
    assert_true(DependencyClass.EXTERNAL in conditional.classes)
    assert_equal(conditional.claims[0].decider, "example-decider")
    var discharged = discharge(s, claims, guarded, step, budget)
    var final_label = label(s, claims, discharged, budget)
    assert_true(discharged.statement().same_as(p))
    assert_equal(len(final_label.claims), 0)
    assert_equal(label_unchecked().level, EvidenceLevel.UNCHECKED)
    print("evidence labels and provenance: ok")
