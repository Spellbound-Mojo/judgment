"""End-to-end statements, scoped subgoals, forward export, and owner lifetime."""

from judgment_core import CoreName
from judgment_shell import Expr, Fact, Focus, LibErrorKind, Session, Step, eq, implies
from library.support.check import Checker


def escaped_expression() raises -> Expr:
    var s = Session()
    return s.prop("survivor")


def escaped_fact() raises -> Fact:
    var s = Session()
    var p = s.prop("P")
    var proof = s.theorem("id", implies(p, p))
    var h = proof.intro()
    proof.exact(h)
    return proof.finish()


def escaped_focus() raises -> Tuple[Focus, Step, Expr]:
    var s = Session()
    var p = s.prop("P")
    var q = s.prop("Q")
    var proof = s.theorem("orphan", implies(p == q, p == q))
    var evidence = proof.intro()
    return (proof.lhs(), evidence^, q^)


def main() raises:
    var c = Checker("authoring")
    var s = Session()
    var p = s.prop("P")
    var q = s.prop("Q")
    c.check(eq(p, q).same_as(p == q), "lowercase eq agrees with symbolic ==")
    c.check(not p.same_as(q), "canonical identity is a Boolean")
    c.check((p & (q | p)).format() == "P ∧ (Q ∨ P)", "display preserves grouping")
    var other = Session()
    var foreign = other.prop("P")
    c.check(not p.same_as(foreign), "identity includes session")
    try:
        _ = p & foreign
        c.check(False, "foreign operand accepted")
    except error:
        c.check(error.kind == LibErrorKind.WRONG_KERNEL, "foreign operand rejected")
    try:
        _ = s.theorem("foreign", foreign)
        c.check(False, "foreign target accepted")
    except error:
        c.check(error.kind == LibErrorKind.WRONG_KERNEL, "foreign target rejected")
    try:
        _ = s.prop("P")
        c.check(False, "duplicate symbol accepted")
    except error:
        c.check(error.kind == LibErrorKind.KERNEL, "kernel rejects duplicate declaration")

    var target = implies(p & q, q & p)
    var proof = s.theorem("swap", target)
    try:
        _ = s.fact("swap")
        c.check(False, "unfinished theorem published")
    except error:
        c.check(error.kind == LibErrorKind.NO_MATCH, "unfinished theorem cannot cite itself")
    var h = proof.intro("h")
    var goals = proof.split()
    goals[0].exact(proof.right(h))
    try:
        _ = proof.finish()
        c.check(False, "incomplete split finished")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "all subgoals must finish")
    goals[1].sorry()
    try:
        _ = proof.finish()
        c.check(False, "sorry manufactured a theorem")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "sorry remains a blocking obligation")
    goals[1].resume()
    goals[1].exact(proof.left(h))
    var theorem = proof.finish()
    c.check(theorem.statement().same_as(target), "declared goal is preserved")
    c.check(s.fact("swap").statement().same_as(target), "completion registers checked theorem")

    # Check that the finished theorem's backing step has no open hypotheses.
    c.check(len(theorem.step().hypotheses()) == 0, "theorem has no open hypotheses")
    try:
        _ = proof.finish()
        c.check(False, "repeat finish accepted")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "repeat finish rejected")
    try:
        _ = proof.left(h)
        c.check(False, "finished proof used to derive another fact")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "finished proof is closed")

    var forward = s.proof()
    var premise = forward.assume(p & q)
    _ = forward.assume(p)  # Unused: forward export deliberately omits it.
    var swapped = forward.conjoin(forward.right(premise), forward.left(premise))
    var forward_result = forward.finish(swapped)
    c.check(forward_result.statement().same_as(target), "forward proof exports actual dependency closure")

    # Goal-first completion must retain an explicitly stated unused premise.
    var unused_target = implies(q, p == p)
    var unused = s.lemma("unused", unused_target)
    _ = unused.intro()
    unused.rfl()
    c.check(unused.finish().statement().same_as(unused_target), "unused declared premise is not dropped")

    var siblings = s.theorem("siblings", implies(p, p) & implies(q, q))
    var children = siblings.split()
    var hp = children[0].intro()
    var hq = children[1].intro()
    try:
        children[1].exact(hp)
        c.check(False, "sibling evidence escaped its context")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "sibling context rejected before matching")
    children[0].exact(hp)
    children[1].exact(hq)
    _ = siblings.finish()

    var first = s.theorem("race", p == p)
    var second = s.theorem("race", p == p)
    first.rfl()
    second.rfl()
    _ = first.finish()
    try:
        _ = second.finish()
        c.check(False, "duplicate completion overwrote theorem")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "names checked again at publication")
    c.check(escaped_expression().format() == "survivor", "expression retains destroyed Session's storage")
    c.check(escaped_fact().statement().format() == "P → P", "fact retains destroyed Session and Proof storage")
    var orphan = escaped_focus()
    var refreshed = orphan[0].to(orphan[2], using=orphan[1])
    c.check(refreshed.expression().same_as(orphan[2]), "focus retains both proof and session after wrapper destruction")

    var invalid = s.theorem("misuse", p == p)
    var reflexive = invalid.refl(p)
    for operation in range(8):
        try:
            if operation == 0:
                _ = invalid.intro()
            elif operation == 1:
                _ = invalid.split()
            elif operation == 2:
                _ = invalid.assume(p)
            elif operation == 3:
                _ = invalid.left(reflexive)
            elif operation == 4:
                _ = invalid.right(reflexive)
            elif operation == 5:
                invalid.resume()
            elif operation == 6:
                _ = invalid.finish(reflexive)
            else:
                _ = invalid.lhs().at(p, occurrence=-1)
            c.check(False, "operation accepted invalid proof/goal shape")
        except error:
            c.check(error.kind == LibErrorKind.SHAPE, "misuse has a typed shape failure")
    invalid.rfl()
    _ = invalid.finish()
    c.finish()
