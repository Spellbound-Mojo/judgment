"""Stable structural goal paths and unambiguous named selection."""

from judgment_shell import LibErrorKind, Session, exists, forall, hole, iff, implies
from library.support.authoring_apply import conjunction
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_named_goals")
    var s = Session()
    var join = conjunction(s)
    var P = s.prop("P")
    var Q = s.prop("Q")
    var proof = s.theorem("equivalence", iff(P, P))
    _ = proof.split()
    var goals = proof.obligations()
    c.check(goals[0].path() == ["forward"] and goals[1].path() == ["backward"], "equivalence directions have structural names")
    c.check(goals[0].name() == "equivalence", "the enclosing theorem name remains separate from its branch path")
    c.check(goals[0].format() == "goal 1 [open] equivalence [forward]\n  ⊢ P → P", "inspection displays the branch address")
    var forward = proof.select("forward")
    _ = forward.intro()
    var current = proof.select("forward")
    c.check(current.target().same_as(P), "a fresh named lookup follows introduction within the same branch")
    current.assumption()
    var backward = proof.select("backward")
    backward.sorry()
    c.check(proof.obligations()[0].path() == ["backward"], "a solved sibling never renumbers deferred work")
    backward = proof.select(["backward"])
    backward.resume()
    _ = backward.intro()
    backward.assumption()
    c.check(proof.finish().statement().same_as(iff(P, P)), "named directions reconstruct the exact equivalence")

    var nested = s.theorem("nested", ((P == P) & (Q == Q)) & ((P == P) & (Q == Q)))
    _ = nested.split()
    var left = nested.select("left")
    var right = nested.select("right")
    _ = left.split()
    _ = right.split()
    var rejected = False
    try:
        _ = nested.select("left")
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    c.check(rejected and len(nested.obligations()) == 4, "ambiguous short names never select the first matching goal")
    var captured = nested.obligations()[0]
    var copied = captured.path()
    copied.clear()
    c.check(captured.path() == ["left", "left"], "path access returns independent owned components")
    var part = nested.select(["left", "right"])
    part.rfl()
    part = nested.select(["right", "right"])
    part.rfl()
    part = nested.select(["right", "left"])
    part.rfl()
    part = nested.select("left")
    c.check(part._goal == captured.id(), "a short name becomes usable when only one matching obligation remains")
    part.rfl()
    c.check(len(nested.finish().axioms()) == 0, "nested named selection adds no evidence")

    # A sibling branch's assumption of another proposition is out of scope. Branches that assume one proposition
    # over one frame share that hypothesis (authoring spec, "Variables and hypotheses"), so the check uses P ∨ Q.
    var apart = s.theorem("apart", implies(P | Q, P))
    var apart_either = apart.intro()
    var apart_branches = apart.cases(apart_either, left_name="case", right_name="case")
    var apart_left = apart.select("left")
    rejected = False
    try:
        apart_left.exact(apart_branches[1].fact())
    except error:
        rejected = True
    c.check(rejected, "naming branches grants no sibling assumption scope")
    var cases = s.theorem("cases", implies(P | P, P))
    var either = cases.intro()
    var branches = cases.cases(either, left_name="case", right_name="case")
    left = cases.select("left")
    right = cases.select("right")
    _ = branches
    left.assumption()
    right.assumption()
    _ = cases.finish()
    c.check(True, "equal case-assumption names do not make structural branch names ambiguous")

    var claims = s.theorem("claims", (P == P) & (Q == Q))
    _ = claims.have("left", P == P)
    _ = claims.split()
    rejected = False
    try:
        _ = claims.select("left")
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    c.check(rejected, "a claim and branch with the same short name require full paths")
    part = claims.select(["claim", "left"])
    part.rfl()
    part = claims.select(["left"])
    part.rfl()
    part = claims.select("right")
    part.rfl()
    _ = claims.finish()

    var literal = s.theorem("literal_path", P == P)
    _ = literal.have("part.with / punctuation", P == P)
    part = literal.select(["claim", "part.with / punctuation"])
    part.rfl()
    part = literal.select(List[String]())
    part.rfl()
    c.check(len(literal.finish().axioms()) == 0, "path components are literal strings rather than parsed display text")

    var applied = s.theorem("applied", (P == P) & (Q == Q))
    _ = applied.apply(join, terms=[P == P, Q == Q], using=[applied.refl(P)])
    c.check(applied.obligations()[0].path() == ["premise_2"], "premise names retain their theorem order after an explicit supplied prefix")
    part = applied.select("premise_2")
    part.rfl()
    _ = applied.finish()

    var negative = s.theorem("negative")
    var rule = negative.given("rule", implies(P, ~P))
    var hp = negative.given("hp", P)
    negative.goal(s.false_())
    _ = negative.apply(rule, using=[hp])
    part = negative.select("premise_2")
    part.assumption()
    c.check(len(negative.finish().axioms()) == 0, "logical conversion steps do not change premise numbering")

    var recipe_proof = s.theorem("recipe_proof", (P == P) & (Q == Q))
    _ = recipe_proof.refine(hole("first", P == P).conjoin(hole("second", Q == Q)))
    c.check(recipe_proof.obligations()[0].path() == ["hole", "first"], "recipe holes retain their authored names and namespace")
    part = recipe_proof.select(["hole", "second"])
    part.rfl()
    part = recipe_proof.select("first")
    part.rfl()
    _ = recipe_proof.finish()

    var quantified = s.theorem("quantified")
    var A = quantified.type_var("A")
    var x = quantified.bound_var("x", A)
    var y = quantified.bound_var("y", A)
    quantified.goal(forall(x, implies(P, exists(y, y == x))))
    var value = quantified.intro_var("value")
    _ = quantified.intro()
    quantified.witness(value)
    c.check(len(quantified.obligations()[0].path()) == 0, "universal, implication, and witness steps preserve the main continuation address")
    part = quantified.select("quantified")
    part.rfl()
    _ = quantified.finish()

    var restored = s.theorem("restored", (P == P) & (Q == Q))
    var checkpoint = restored.checkpoint()
    _ = restored.split()
    var old = restored.obligations()[0]
    var old_handle = restored.select("left")
    restored.restore(checkpoint)
    _ = restored.split()
    rejected = False
    try:
        _ = restored.select(old)
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    c.check(rejected, "name reuse after restore does not make stale snapshots select new goals")
    rejected = False
    try:
        old_handle.rfl()
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    c.check(rejected, "a previously selected handle keeps its discarded identity")
    part = restored.select(old.path())
    c.check(part._goal != old.id(), "selecting an old path is explicitly a fresh lookup")
    part.rfl()
    part = restored.select("right")
    part.rfl()
    _ = restored.finish()

    var composed = s.theorem("composed", iff(P, P))
    var t = composed.tactics()
    _ = composed.by(t.split().then(t.intro()))
    part = composed.select("backward")
    part.assumption()
    part = composed.select("forward")
    part.assumption()
    c.check(len(composed.finish().axioms()) == 0, "names survive staged tactic installation")
    rejected = False
    try:
        _ = composed.select("forward")
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    c.check(rejected, "finished proofs reject named selection")
    var absent = s.theorem("absent", P == P)
    rejected = False
    try:
        _ = absent.select("missing")
    except error:
        rejected = error.kind == LibErrorKind.NO_MATCH
    c.check(rejected and absent.obligations()[0].id() == 0, "unknown names report NO_MATCH without changing the selected goal")
    absent.rfl()
    _ = absent.finish()
    for phase in range(2):
        var unavailable = s.proof() if phase == 0 else s.theorem("header")
        rejected = False
        try:
            _ = unavailable.select(List[String]())
        except error:
            rejected = error.kind == LibErrorKind.SHAPE
        c.check(rejected, "forward proofs and unfixed headers have no named goals")
    c.finish()
