"""Check a proposed substitution, preserve its guard, and retain a reusable theorem."""

from std.testing import assert_true
from judgment import Session, arrow, implies
from judgment_shell import LibErrorKind


def main() raises:
    var s = Session()
    var a_type = s.declare_type("A")
    var a = s.symbol("a", a_type)
    var b = s.symbol("b", a_type)
    var c = s.symbol("c", a_type)
    var f = s.symbol("f", arrow(a_type, a_type))

    var tx = s.transaction()
    var outer = s.base()
    var guard = a == b
    var assumed = s.assume(outer, guard, "ab")
    var input = f(a)
    var candidate = f(b)
    var expected = input == candidate

    # Check congruence under the guard hypothesis a = b.
    var same_function = s.eq_refl(assumed, f)
    var argument_equality = s.hypothesis(assumed)
    var checked = s.congruence(same_function, [argument_equality])
    assert_true(checked.statement().same_as(expected))
    assert_true(len(checked.hypotheses()) == 1)
    assert_true(checked.hypotheses()[0].same_as(guard))

    # The same evidence cannot justify a different replacement.
    var wrong = input == f(c)
    var rejected = False
    try:
        _ = s.convert(checked, wrong)
    except e:
        rejected = e.kind == LibErrorKind.KERNEL
    assert_true(rejected)

    var exported = s.imp_intro(assumed, checked)
    var conditional = implies(guard, expected)
    assert_true(exported.statement().same_as(conditional))
    assert_true(len(exported.hypotheses()) == 0)
    var saved = s.prove_step("rewrite_f", exported)
    var retained = tx.commit(expressions=[a, b, f], facts=[saved])

    # Use retained handles and look up the saved theorem; do not reuse old inner handles.
    var ra = retained.expressions()[0]
    var rb = retained.expressions()[1]
    var rf = retained.expressions()[2]
    var theorem = s.fact("rewrite_f")
    var context = s.base()
    var rule = s.use(context, theorem)
    var final_guard = ra == rb
    var final_expected = rf(ra) == rf(rb)
    assert_true(rule.statement().same_as(implies(final_guard, final_expected)))
    assert_true(len(theorem.axioms()) == 0)

    var premise = s.assume(context, final_guard, "guard")
    var result = s.imp_elim(s.lift_to(rule, premise), s.hypothesis(premise))
    assert_true(result.statement().same_as(final_expected))
    assert_true(len(result.hypotheses()) == 1)
    assert_true(result.hypotheses()[0].same_as(final_guard))
    print("Accepted: f(a) = f(b), under a = b")
    print("Rejected: the same evidence for f(a) = f(c)")
    print("Retained theorem: a = b implies f(a) = f(b)")
    print("Reuse still requires evidence for a = b")
