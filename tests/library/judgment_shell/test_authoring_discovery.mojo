"""Theorem discovery inspects checked candidates without changing a proof."""

from judgment_shell import LibErrorKind, Session, implies
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_discovery")
    var s = Session()
    var theorem = s.theorem("join")
    var params = theorem.props("P Q")
    var p = theorem.given("p", params[0])
    var q = theorem.given("q", params[1])
    theorem.goal(params[0] & params[1])
    theorem.exact(theorem.conjoin(p, q))
    _ = theorem.finish()
    var P = s.prop("P")
    var proof = s.theorem("discovered", implies(P, P & P))
    _ = proof.intro()
    var id = proof._goal
    var count = len(proof.obligations())
    var found = proof.suggest("jo")
    c.check(len(found) == 1 and found[0].name() == "join", "prefix and goal matching find a named theorem")
    c.check(len(found[0].terms()) == 2 and len(found[0].premises()) == 2, "candidate explains inferred arguments and remaining premises")
    c.check(proof._goal == id and len(proof.obligations()) == count, "suggestions change no logical state")
    var holes = proof.apply(found[0])
    holes[0].assumption()
    holes[1].assumption()
    _ = proof.finish()
    c.check(s.find("join")[0] == "join" and len(s.find(limit=0)) == 0, "name lookup is bounded and deterministic")

    var second = s.theorem("second", implies(P, P & P))
    _ = second.intro()
    var candidates = second.suggest("join")
    second.change(P & P)
    var rejected = False
    try:
        _ = second.apply(candidates[0])
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    c.check(rejected, "a changed goal invalidates a saved suggestion")
    var fresh = second.suggest("join")
    var other = s.theorem("other", P & P)
    rejected = False
    try:
        _ = other.apply(fresh[0])
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    c.check(rejected, "a suggestion cannot silently apply to another proof")
    c.finish()
