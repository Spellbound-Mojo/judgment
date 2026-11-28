"""Calculation traces distinguish checked evidence and every unfinished leaf."""

from judgment_shell import LibErrorKind, Session
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_calculation_traces")
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var proof = s.theorem("trace", P == P)
    var chain = proof.calc(P)
    c.check(chain.format() == "P", "empty chains display only their starting expression")
    var reason = String("identity α")
    chain.eq(P, using=proof.refl(P), label=reason)
    reason = "changed"
    chain.eq(P, using=proof.refl(P))
    var prefix = String("P\n= P [identity α: checked]\n= P [checked]")
    c.check(chain.format() == prefix and reason == "changed", "labels are owned authored text and omitted labels show only checked status")
    var first = chain.step("identity α", to=P)
    var second = chain.step("second", to=P)
    var saved = first.checkpoint()
    var original = chain.format()
    c.check(original == prefix + "\n= P [identity α: open]\n= P [second: open]", "reason labels do not reserve step names")
    second.rfl()
    var claim = first.have("aux", (P == P) & (Q == Q))
    first.rfl()
    var branches = claim.split()
    c.check(chain.format() == prefix + "\n= P [identity α: 2 open]\n= P [second: solved]", "a solved continuation never hides unfinished claims")
    branches[1].sorry()
    var mixed = chain.format()
    c.check(mixed == prefix + "\n= P [identity α: 1 open, 1 deferred]\n= P [second: solved]", "mixed branch status keeps every deferred leaf visible")
    try:
        _ = chain.finish()
        c.check(False, "displaying a trace completed its proof")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "unfinished trace steps still block completion")
    branches[0].sorry()
    c.check(chain.format() == prefix + "\n= P [identity α: 2 deferred]\n= P [second: solved]", "multiple deferred leaves are counted")
    branches[0].resume()
    branches[0].rfl()
    c.check(chain.format() == prefix + "\n= P [identity α: deferred]\n= P [second: solved]", "one remaining deferred leaf uses the plain status")
    branches[1].resume()
    c.check(chain.format() == prefix + "\n= P [identity α: open]\n= P [second: solved]", "resumption updates the live trace")
    branches[1].rfl()
    c.check(chain.format() == prefix + "\n= P [identity α: solved]\n= P [second: solved]", "a step is solved only when all its leaves close")
    first.restore(saved)
    c.check(chain.format() == prefix + "\n= P [identity α: open]\n= P [second: solved]", "restoration refreshes status and ignores discarded later goals")
    first.rfl()
    c.check(original == prefix + "\n= P [identity α: open]\n= P [second: open]" and mixed == prefix + "\n= P [identity α: 1 open, 1 deferred]\n= P [second: solved]", "previous trace strings remain immutable")
    proof.exact(chain.finish())
    var theorem = proof.finish()
    c.check(theorem.statement().same_as(P == P) and len(theorem.axioms()) == 0 and len(theorem.admissions()) == 0, "trace construction adds no evidence or dependencies")

    var assumed = s.axiom("explicit_assumption", P == Q)
    for phase in range(2):
        var dependent = s.theorem("dependent_" + String(phase), P == Q)
        var assumed_chain = dependent.calc(P)
        if phase == 0:
            assumed_chain.eq(Q, using=assumed, label="reflexivity")
            c.check(assumed_chain.format() == "P\n= Q [reflexivity: checked]", "authored labels do not infer theorem provenance")
        else:
            var step = assumed_chain.step("explicit", to=Q)
            step.exact(assumed)
            c.check(assumed_chain.format() == "P\n= Q [explicit: solved]", "solved reports construction status rather than absence of assumptions")
        dependent.exact(assumed_chain.finish())
        var result = dependent.finish()
        c.check(result.axioms() == ["explicit_assumption"] and len(result.admissions()) == 0, "labels and statuses preserve actual theorem dependencies")
    c.finish()
