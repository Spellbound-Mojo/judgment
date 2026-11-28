"""ST4 reuse of a discharged predicate assumption under a fix, through the Store entry point."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_shell import LibErrorKind, Session, arrow, require_closed
from judgment_store import reuse
from store.judgment_store.dag_interpret_fixture import _core, _decls


def test_scoped_theorem_reuse() raises:
    var base = _core()
    var source = Session.open(base, work=10000000)
    var target = Session.open(base, work=10000000)
    var p = source.symbol("P", arrow(source.prop_type(), source.prop_type()))
    var q = target.symbol("Q", arrow(target.prop_type(), target.prop_type()))
    var wrong = target.symbol("wrong", target.prop_type())
    var x = source.fix(source.base(), "x", source.prop_type())
    var assumption = source.assume(x[0], p(x[1]), "source_assumption")
    var discharged = source.imp_intro(assumption, source.hypothesis(assumption))
    var theorem = source.prove_step("source_theorem", source.forall_intro(x[0], discharged))

    # An independent target derivation, without translating any source operand.
    var y = target.fix(target.base(), "y", target.prop_type())
    var target_assumption = target.assume(y[0], q(y[1]), "target_assumption")
    var expected_step = target.forall_intro(y[0], target.imp_intro(target_assumption, target.hypothesis(target_assumption)))
    var expected = target.prove_step("expected", expected_step)
    var source_decls = _decls(source)
    var target_decls = _decls(target)
    var work = Budget(1000000)
    var code = -1
    try:
        _ = reuse(source, target, base, theorem, "translated", [(p, wrong)], [], work)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code), "wrong predicate image is rejected")
    assert_equal(_decls(source), source_decls, "failed reuse leaves source unchanged")
    assert_equal(_decls(target), target_decls, "failed reuse publishes no declaration")
    code = -1
    try:
        _ = target.fact("translated")
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.NO_MATCH.code), "rejected reuse does not reserve its target name")

    work = Budget(1000000)
    var result = reuse(source, target, base, theorem, "translated", [(p, q)], [], work)
    assert_true(result.statement().same_as(expected.statement()), "independently proved target conclusion")
    assert_equal(len(result.axioms()), 0, "discharged hypotheses introduce no axioms")
    assert_equal(len(result.axioms()), len(expected.axioms()), "independent target axiom basis")
    require_closed(target, target.cite(result).statement(), work)
    assert_equal(_decls(source), source_decls, "reuse preserves the source signature")
    assert_equal(_decls(target), target_decls + 1, "only the final theorem is published")


def run() raises:
    test_scoped_theorem_reuse()
    print("PASS Store scoped theorem reuse with same-name retry")


def main() raises:
    run()
