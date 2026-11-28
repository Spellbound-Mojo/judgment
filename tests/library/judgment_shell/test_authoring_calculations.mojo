"""Equality calculations retain endpoints, scoped evidence, and deferred steps."""

from judgment_shell import LibErrorKind, Session, implies
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_calculations")
    var s = Session()
    var A = s.declare_type("A")
    var a = s.symbol("a", A)
    var b = s.symbol("b", A)
    var d = s.symbol("d", A)
    var proof = s.theorem("chain")
    var ab = proof.given("ab", a == b)
    var bd = proof.given("bd", b == d)
    proof.goal(a == d)
    var calculation = proof.calc(a)
    calculation.eq(b, using=ab)
    var missing = calculation.step("second", to=d)
    missing.sorry()
    var refused = False
    try:
        _ = calculation.finish()
    except error:
        refused = error.kind == LibErrorKind.SHAPE
    c.check(refused, "deferred equality blocks calculation completion")
    c.check(calculation.current().same_as(d) and proof.target().same_as(a == d), "chain remembers its endpoint without changing the theorem target")
    missing.resume()
    missing.exact(bd)
    var result = calculation.finish()
    c.check(result.statement().same_as(a == d), "equality transitivity checks the chain endpoints")
    proof.exact(result)
    var theorem = proof.finish()
    c.check(theorem.statement().same_as(implies(a == b, implies(b == d, a == d))) and len(theorem.axioms()) == 0, "completion discharges the original assumptions")

    var retry = s.theorem("retry", a == a)
    var chain = retry.calc(a)
    refused = False
    try:
        chain.eq(b, using=retry.refl(a))
    except error:
        refused = error.kind == LibErrorKind.SHAPE
    c.check(refused and chain.current().same_as(a), "invalid endpoints leave the chain unchanged")
    var first = chain.step("first", to=a)
    var second = chain.step("second", to=a)
    second.rfl()
    first.rfl()
    retry.exact(chain.finish())
    _ = retry.finish()
    c.check(True, "independent steps may be solved out of order")

    var local = s.theorem("local", a == a)
    var x = local.define("x", a)
    var inside = local.calc(x)
    inside.eq(a, using=local.defining_eq(x))
    var step = inside.step("identity", to=a)
    c.check(len(step.obligations()[0].variables()) == 1 and len(step.obligations()[0].assumptions()) == 1, "step inspection retains the exact definition context")
    step.rfl()
    _ = local.lhs().rw(inside.finish(), reverse=True)
    _ = local.lhs().unfold(x)
    local.rfl()
    _ = local.finish()
    c.finish()
