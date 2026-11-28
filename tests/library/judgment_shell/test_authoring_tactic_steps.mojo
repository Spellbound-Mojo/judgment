"""Every goal step is a composable tactic, and tactics and direct steps continue each other's work.

Quantifier introduction and elimination, case analysis, claims, local
definitions, conversion, recipes, and deferral run as tactic values. A step
may name a premise or variable that an earlier step of the same tactic
introduced; an absent name does not match, so `or_else` can try another.
After a tactic, direct steps find what it introduced by name.
"""

from judgment_shell import LibErrorKind, Session, arrow, exists, forall, hole, iff, implies
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_tactic_steps")
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")

    # Existential distribution over disjunction, each direction one tactic, the split direct.
    var distributed = s.theorem("exists_or_by_tactics")
    var A = distributed.type_var("A")
    var F = distributed.var("F", arrow(A, s.prop_type()))
    var G = distributed.var("G", arrow(A, s.prop_type()))
    var x = distributed.bound_var("x", A)
    var statement = iff(exists(x, F(x) | G(x)), exists(x, F(x)) | exists(x, G(x)))
    distributed.goal(statement)
    var t = distributed.tactics()
    var directions = distributed.split()
    var pick_w = t.choose_left().then(t.witness("w")).then(t.assumption()).or_else(
        t.choose_right().then(t.witness("w")).then(t.assumption()))
    var forward = t.intro("h").then(t.obtain("h", "w", "hw")).then(t.cases("hw", "hf", "hg")).then(pick_w)
    c.check(directions[0].by(forward).status() == "progress" and len(distributed.obligations()) == 1,
            "intro, obtain, cases, and witness compose by the names they give, closing the forward direction")
    var either = t.choose_left().then(t.assumption()).or_else(t.choose_right().then(t.assumption()))
    var backward = t.intro("h").then(t.cases("h", "l", "r")).then(
        t.obtain("l", "u", "hu").or_else(t.obtain("r", "u", "hu"))).then(t.witness("u")).then(either)
    c.check(directions[1].by(backward).status() == "solved", "an absent premise name does not match, so or_else tries the other branch's")
    var result = distributed.finish()
    c.check(len(result.axioms()) == 0, "the tactic proof reconstructs the equivalence without axioms")

    # Universal introduction, then direct steps on the variable the tactic named.
    var universal = s.theorem("forall_mixed")
    var B = universal.type_var("B")
    var H = universal.var("H", arrow(B, s.prop_type()))
    var y = universal.bound_var("y", B)
    universal.goal(forall(y, implies(H(y), H(y))))
    t = universal.tactics()
    c.check(universal.by(t.intro("h")).status() == "no_match", "intro does not match a universal goal")
    c.check(universal.by(t.intro_var("z")).status() == "progress", "intro_var opens the universal")
    var z = universal.variable("z")
    c.check(universal.target().same_as(implies(H(z), H(z))), "variable finds the tactic's variable by its name")
    var hz = universal.intro("hz")
    universal.exact(hz)
    _ = universal.finish()

    var missing = False
    try:
        _ = universal.variable("z")
    except error:
        missing = True
    c.check(missing, "a finished proof has no variable to find")

    # Witness: explicit, by name, and a witness of another type.
    var exist = s.theorem("exists_witness")
    var C = exist.type_var("C")
    var K = exist.var("K", arrow(C, s.prop_type()))
    var a = exist.var("a", C)
    var v = exist.bound_var("v", C)
    exist.goal(implies(K(a), exists(v, K(v))))
    t = exist.tactics()
    c.check(exist.by(t.witness(a)).status() == "no_match", "witness does not match an implication goal")
    c.check(exist.by(t.intro("ka").then(t.witness(P))).status() == "no_match", "a witness of another type does not match")
    c.check(exist.by(t.intro("ka").then(t.witness("nobody"))).status() == "no_match", "an absent variable name does not match")
    c.check(exist.by(t.intro("ka").then(t.witness(a)).then(t.exact("ka"))).status() == "solved", "an explicit witness closes with the named premise")
    _ = exist.finish()

    # Cases: by evidence and by name; a premise that is not a disjunction is an error, not an alternative.
    var disjunction = s.theorem("or_swap", implies(P | Q, Q | P))
    t = disjunction.tactics()
    var swapped = t.intro("pq").then(t.cases("pq", "p", "q")).then(
        t.choose_right().then(t.exact("p")).or_else(t.choose_left().then(t.exact("q"))))
    var shape_error = False
    try:
        _ = disjunction.by(t.intro("pq").then(t.split()).or_else(t.intro("pq").then(t.cases("pq"))).then(t.cases("left")))
    except error:
        shape_error = error.kind == LibErrorKind.SHAPE
    c.check(shape_error and len(disjunction.obligations()) == 1, "cases on a premise that is not a disjunction is an error, and the draft is unchanged")
    c.check(disjunction.by(t.cases("nothing")).status() == "no_match", "cases on an absent premise does not match")
    c.check(disjunction.by(swapped).status() == "solved", "a case analysis leaves both branches to the next tactic, left first")
    _ = disjunction.finish()

    # A direct step's evidence in a tactic, and a tactic's branches continued directly.
    var direct = s.theorem("or_direct", implies(P | Q, Q | P))
    var pq = direct.intro("pq")
    t = direct.tactics()
    c.check(direct.by(t.cases(pq, "p", "q")).status() == "progress", "cases takes a direct step's evidence")
    direct.choose_right()
    direct.exact(direct.fact("p"))
    var right = direct.select("right")
    right.choose_left()
    right.exact(right.fact("q"))
    _ = direct.finish()

    # Obtain names the property so later steps, tactic or direct, can find it.
    var named = s.theorem("obtain_named")
    var D = named.type_var("D")
    var R = named.var("R", arrow(D, s.prop_type()))
    var w = named.bound_var("w", D)
    named.goal(implies(exists(w, R(w)), exists(w, R(w))))
    t = named.tactics()
    c.check(named.by(t.intro("e").then(t.obtain("e", "k", "rk"))).status() == "progress", "obtain continues with the witness and its named property")
    var k = named.variable("k")
    named.witness(k)
    named.exact(named.fact("rk"))
    _ = named.finish()
    var clash = s.theorem("obtain_clash")
    var E = clash.type_var("E")
    var S = clash.var("S", arrow(E, s.prop_type()))
    var e = clash.bound_var("e", E)
    clash.goal(implies(exists(e, S(e)), P | ~P))
    var same_name = False
    try:
        _ = clash.by(clash.tactics().intro("h").then(clash.tactics().obtain("h", "m", "m")))
    except error:
        same_name = error.kind == LibErrorKind.SHAPE
    c.check(same_name, "obtain refuses one name for the witness and its property")

    # Have leaves the claim, then the continuation, in which the claim's premise has its name.
    var claimed = s.theorem("have_claim", implies(P, P & P))
    t = claimed.tactics()
    c.check(claimed.by(t.intro("hp").then(t.have("c", P)).then(t.assumption().or_else(t.split().then(t.exact("c"))))).status() == "solved",
            "the claim is proved first and its premise closes the continuation")
    var wrong = s.theorem("exact_wrong", implies(P, P & P))
    t = wrong.tactics()
    var wrong_evidence = False
    try:
        _ = wrong.by(t.intro("hp").then(t.exact("hp").or_else(t.split())))
    except error:
        wrong_evidence = True
    c.check(wrong_evidence and len(wrong.obligations()) == 1, "a named premise that does not prove the goal is an error, never an alternative")
    _ = claimed.finish()

    # Local definitions, unfolding, and change.
    var opaque = s.define("Negative", ~P, transparent=False)
    var unfolded = s.theorem("unfold_tactic", implies(~P, opaque.symbol()))
    t = unfolded.tactics()
    c.check(unfolded.by(t.unfold(opaque)).status() == "no_match", "unfold does not match a goal with another head")
    c.check(unfolded.by(t.intro("np").then(t.unfold(opaque)).then(t.exact("np"))).status() == "solved", "unfold expands the target's head")
    _ = unfolded.finish()
    var alias = s.define("Both", P & P)
    var changed = s.theorem("change_tactic", implies(P, alias.symbol()))
    t = changed.tactics()
    c.check(changed.by(t.intro("hp").then(t.change(Q, [alias]))).status() == "no_match", "change to a target that is not convertible does not match")
    var reported = changed.by(t.intro("hp").then(t.change(P & P, [alias])).then(t.split()).then(t.exact("hp")))
    c.check(reported.status() == "solved", "change converts with the permitted definition and continues")
    _ = changed.finish()
    var same = s.theorem("change_same", implies(P, P))
    t = same.tactics()
    c.check(same.by(t.intro("hp").then(t.change(P).repeat(5))).status() == "progress", "change to the target itself makes no change, so repeat stops")
    c.check(same.by(t.change(P)).status() == "no_change", "and alone reports no change")
    same.exact(same.fact("hp"))
    _ = same.finish()
    var local = s.theorem("define_tactic", implies(P, P))
    t = local.tactics()
    c.check(local.by(t.define("d", P)).status() == "progress", "define continues in the definition's scope")
    var d = local.variable("d")
    var hd = local.intro("hd")
    c.check(local.defining_eq(d).statement().same_as(d == P), "the symbol the tactic defined is found by name with its equation")
    var other_head = local.tactics().unfold(d)
    c.check(local.by(other_head).status() == "no_match", "unfold of a local symbol that is not the head does not match")
    local.exact(hd)
    _ = local.finish()

    # Refine leaves the holes; a recipe concluding something else does not match.
    var recipes = s.theorem("refine_tactic", (P == P) & (Q == Q))
    t = recipes.tactics()
    c.check(recipes.by(t.refine(hole("first", Q == Q))).status() == "no_match", "a recipe with another conclusion does not match")
    c.check(recipes.by(t.refine(hole("first", P == P).conjoin(hole("second", Q == Q))).then(t.rfl())).status() == "solved",
            "refine leaves its holes, in order, to the next tactic")
    _ = recipes.finish()

    # Sorry defers without evidence; the deferred goal is resumed directly.
    var later = s.theorem("sorry_tactic", (P == P) & (P | ~P))
    t = later.tactics()
    var report = later.by(t.split().then(t.rfl().or_else(t.sorry())))
    c.check(report.status() == "progress" and len(later.obligations()) == 1, "sorry defers the goal it cannot close")
    var blocked = False
    try:
        _ = later.finish()
    except error:
        blocked = error.kind == LibErrorKind.SHAPE
    c.check(blocked, "a deferred goal blocks completion")
    var deferred = later.select(later.obligations()[0])
    deferred.resume()
    c.check(deferred.by(t.sorry()).status() == "progress", "a resumed goal can be deferred again by a tactic")

    # Exact, apply, and rw by premise name.
    var named_rules = s.theorem("by_names", implies(implies(P, Q), implies(P, Q)))
    t = named_rules.tactics()
    c.check(named_rules.by(t.intro("pq").then(t.intro("p")).then(t.exact("absent"))).status() == "no_match", "exact of an absent name does not match")
    c.check(named_rules.by(t.intro("pq").then(t.intro("p")).then(t.apply("pq")).then(t.exact("p"))).status() == "solved",
            "apply and exact take premises introduced earlier in the same tactic")
    _ = named_rules.finish()
    var rewriting = s.theorem("rw_name", implies(P == Q, P == Q))
    t = rewriting.tactics()
    c.check(rewriting.by(t.intro("e").then(t.rw("e")).then(t.rfl())).status() == "solved", "rw takes an equality premise by name")
    _ = rewriting.finish()

    # An empty name is refused when the tactic is built.
    var empty_names = 0
    var factory = s.theorem("empty_names", P).tactics()
    try:
        _ = factory.apply("")
    except error:
        empty_names += 1 if error.kind == LibErrorKind.SHAPE else 0
    try:
        _ = factory.exact("")
    except error:
        empty_names += 1 if error.kind == LibErrorKind.SHAPE else 0
    try:
        _ = factory.witness("")
    except error:
        empty_names += 1 if error.kind == LibErrorKind.SHAPE else 0
    try:
        _ = factory.cases("")
    except error:
        empty_names += 1 if error.kind == LibErrorKind.SHAPE else 0
    c.check(empty_names == 4, "an empty premise or variable name is refused when the tactic is built")

    # Evidence from another session is refused when the tactic is built.
    var other = Session()
    var X = other.prop("X")
    var foreign = other.theorem("foreign", implies(X, X))
    var fx = foreign.intro("fx")
    var refused_owner = False
    try:
        _ = s.theorem("owner", P).tactics().cases(fx)
    except error:
        refused_owner = True
    c.check(refused_owner, "a tactic refuses evidence of another session")
    c.finish()
