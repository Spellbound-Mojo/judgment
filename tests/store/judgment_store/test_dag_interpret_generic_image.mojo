"""ST4 ordinary reuse accepts generic Proven proof images at authored types (IN-1, IN-2; I-5, LG1, G9)."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_shell import LibErrorKind, Session, lambda_, read_equality
from judgment_store import reuse
from store.judgment_store.dag_interpret_fixture import _core, _decls


def test_generic_proven_image() raises:
    var base = _core()
    var source = Session.open(base, work=50000000)
    var target = Session.open(base, work=50000000)
    var a = source.type_var("image.authored.a")
    var x = source.bound_var("x", a)
    var source_definition = source.define("source_identity", lambda_(x, x), transparent=False)
    var source_symbol = source_definition.symbol([a])
    var source_equation = source.cite(source_definition.equation())
    var theorem = source.prove_step("source_equation", source_equation)

    # Independently construct and prove the target equation, without transporting source syntax or proof rows.
    var ta = target.type_var("image.authored.a")
    var y = target.bound_var("y", ta)
    var target_body = lambda_(y, y)
    var target_definition = target.define("target_identity", target_body, transparent=False)
    var target_symbol = target_definition.symbol([ta])
    var independent_step = target.cite(target_definition.equation())
    var independent = read_equality(independent_step)
    assert_equal(independent.left.node(), target_symbol.node())
    assert_equal(independent.right.node(), target_body.node())
    var image = target.prove_step("target_equation", independent_step)
    assert_true(image.statement_node() != independent_step.statement().node(), "proof image key renamed the authored type")
    var wrong_step = target.refl(target_symbol)
    var wrong_endpoints = read_equality(wrong_step)
    assert_equal(wrong_endpoints.left.node(), target_symbol.node())
    assert_equal(wrong_endpoints.right.node(), target_symbol.node(), "same function type, different proposition")
    var wrong = target.prove_step("wrong_equation", wrong_step)
    assert_true(wrong.statement_node() != image.statement_node())
    var source_count = _decls(source)
    var target_count = _decls(target)
    var work = Budget(10000000)
    var code = -1
    var image_failure = False
    try:
        _ = reuse(source, target, base, theorem, "translated", [(source_symbol, target_symbol)],
                  [(source_definition.equation(), wrong)], work)
    except error:
        code = Int(error.kind.code)
        image_failure = "interpretation proof image" in error.message
    assert_equal(code, Int(LibErrorKind.KERNEL.code))
    assert_true(image_failure, "ordinary reuse reached checked target proof-image validation")
    assert_equal(_decls(source), source_count)
    assert_equal(_decls(target), target_count, "refused image publishes no declaration")
    code = -1
    try:
        _ = target.fact("translated")
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.NO_MATCH.code))

    work = Budget(10000000)
    var translated = reuse(source, target, base, theorem, "translated", [(source_symbol, target_symbol)],
                           [(source_definition.equation(), image)], work)
    assert_equal(translated.statement_node(), image.statement_node(), "independently derived target conclusion")
    var actual_axioms = translated.axioms()
    var expected_axioms = image.axioms()
    assert_equal(len(actual_axioms), len(expected_axioms))
    assert_equal(len(expected_axioms), 0, "independent opaque identity equation introduces no axiom")
    assert_equal(len(target.cite(translated).hypotheses()), 0)
    assert_equal(_decls(source), source_count)
    assert_equal(_decls(target), target_count + 1, "only the translated theorem is published")


def run() raises:
    test_generic_proven_image()
    print("PASS ordinary Store reuse: generic Proven proof image, independent conclusion/basis, wrong image refusal and same-name retry")


def main() raises:
    run()
