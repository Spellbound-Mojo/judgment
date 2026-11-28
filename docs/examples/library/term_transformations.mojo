"""Rewrite symbolic expressions directly with Transformation and obtain checked equality evidence."""

from std.testing import assert_equal, assert_true
from judgment import Session, arrow, lambda_


def main() raises:
    var s = Session()
    var A = s.declare_type("A")
    var f = s.symbol("f", arrow(A, A))
    var a = s.symbol("a", A)
    var b = s.symbol("b", A)

    # Define twice(x) = f(f(x)) and state an idempotence law for f.
    var def_builder = s.definition("twice")
    var x = def_builder.var("x", A)
    var twice = def_builder.finish(f(f(x)))
    var law_builder = s.axiom("f_idem")
    var u = law_builder.var("u", A)
    var f_idem = law_builder.finish(f(f(u)) == f(u))

    # Session-level Transformation: unfold twice(a), then rewrite f(f(a)) to f(a).
    var tr = s.transform(twice(a))
    _ = tr.focus().unfold(twice)
    _ = tr.focus().rw(f_idem)
    var eq_step = tr.evidence()
    assert_true(tr.input().same_as(twice(a)))
    assert_true(tr.output().same_as(f(a)))
    assert_true(eq_step.statement().same_as(twice(a) == f(a)))
    print("Input:", tr.input().format())
    print("Output:", tr.output().format())
    print("Checked evidence:", eq_step.statement().format())

    # Proof-level Transformation: rewrite under a local hypothesis and close the goal.
    var proof = s.theorem("twice_congr")
    var ab = proof.given("ab", a == b)
    proof.goal(twice(a) == f(b))
    var ptr = proof.transform(twice(a))
    _ = ptr.focus().unfold(twice)
    _ = ptr.focus().rw(f_idem)
    _ = ptr.at(a).rw(ab)
    proof.exact(ptr.evidence())
    var theorem = proof.finish()
    assert_equal(len(theorem.axioms()), 1)
    print("Proved theorem:", theorem)
