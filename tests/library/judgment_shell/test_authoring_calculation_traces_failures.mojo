"""Labels cannot justify invalid equalities, and expired evidence is not checked."""

from judgment_shell import LibErrorKind, Session
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_calculation_traces_failures")
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var proof = s.theorem("failures", P == P)
    var chain = proof.calc(P)
    chain.eq(P, using=proof.refl(P), label="valid")
    var original = chain.format()
    try:
        chain.eq(Q, using=proof.refl(P), label="proved")
        c.check(False, "a label justified mismatched endpoints")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "labeled reasons still require the exact equality")
    c.check(chain.format() == original and chain.current().same_as(P), "a failed labeled append preserves the complete trace and endpoint")
    var other = Session()
    var R = other.prop("R")
    var foreign = other.theorem("foreign", R == R)
    try:
        chain.eq(P, using=foreign.refl(R), label="valid")
        c.check(False, "foreign labeled evidence accepted")
    except error:
        c.check(error.kind == LibErrorKind.WRONG_KERNEL, "labels grant no ownership rights")
    var pending = chain.step("pending", to=P)
    var claim = pending.have("local", P == P)
    try:
        chain.eq(P, using=claim.fact(), label="local")
        c.check(False, "a label leaked provisional evidence")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "labels grant no provisional cross-step evidence")
    claim.rfl()
    pending.rfl()
    proof.exact(chain.finish())
    _ = proof.finish()

    var host = s.theorem("lifetime", P == P)
    var checked = host.calc(P)
    var solved = host.calc(P)
    var step = solved.step("temporary", to=P)
    var checkpoint = step.checkpoint()
    var transaction = s.transaction()
    checked.eq(P, using=host.refl(P), label="temporary")
    step.rfl()
    transaction.discard()
    for phase in range(2):
        try:
            _ = checked.format() if phase == 0 else solved.format()
            c.check(False, "expired equality evidence displayed as checked or solved")
        except error:
            c.check(error.kind == LibErrorKind.KERNEL, "formatting validates live immediate reasons and solved-leaf evidence")
    step.restore(checkpoint)
    c.check(solved.format() == "P\n= P [temporary: open]", "a valid restored state remains inspectable after refusal")
    step.rfl()
    host.exact(solved.finish())
    _ = host.finish()

    transaction = s.transaction()
    var expired = s.theorem("expired")
    var value = expired.var("value", s.prop_type())
    expired.goal(value == value)
    var empty = expired.calc(value)
    transaction.discard()
    try:
        _ = empty.format()
        c.check(False, "an expired captured context was formatted")
    except error:
        c.check(error.kind == LibErrorKind.KERNEL, "even empty traces validate their captured context")
    c.finish()
