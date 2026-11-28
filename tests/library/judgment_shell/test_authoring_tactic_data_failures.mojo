"""Ill-typed, ambiguous, or obsolete data raises a typed error and changes nothing (LG6, G9)."""

from judgment_shell import Candidate, ExprData, LibErrorKind, Proof, Session, TacticData, TypeData, arrow, implies
from library.support.check import Checker


def refused(mut c: Checker, mut proof: Proof, data: TacticData, kind: LibErrorKind, message: String) raises:
    var before = proof.format()
    var raised = False
    try:
        _ = proof.by(proof.compile(data))
    except error:
        raised = error.kind == kind
    c.check(raised, message)
    c.check(proof.format() == before, "a refused data program changes nothing")


def main() raises:
    var c = Checker("authoring_tactic_data_failures")
    var s = Session()
    var P = s.prop("P")
    var T = s.declare_type("T")
    _ = s.symbol("R", arrow(T, s.prop_type()))
    var proof = s.theorem("failures", implies(P, P | P))
    _ = proof.intro("p")
    var R_of_P = ExprData.app(ExprData.name("R"), [ExprData.name("P")])
    refused(c, proof, TacticData.have("c", R_of_P), LibErrorKind.KERNEL, "an ill-typed application is a kernel error, not no_match")
    refused(c, proof, TacticData.have("c", ExprData.infix("⊕", ExprData.name("P"), ExprData.name("P"))), LibErrorKind.SHAPE, "an unknown infix symbol is refused")
    refused(c, proof, TacticData.have("c", ExprData.infix("=", ExprData.integer(1), ExprData.integer(2))), LibErrorKind.SHAPE, "a numeral without a typed operand is refused")
    refused(c, proof, TacticData.have("c", ExprData.infix("=", ExprData.name("P"), ExprData.rational(1, 2))), LibErrorKind.UNSUPPORTED, "rational numerals are not supported yet")
    refused(c, proof, TacticData.have("c", ExprData.forall("x", TypeData.name("R"), ExprData.name("P"))), LibErrorKind.SHAPE, "a type name that names a constant is refused")
    refused(c, proof, TacticData.have("c", ExprData.name("T")), LibErrorKind.SHAPE, "an expression name that names a type is refused")
    refused(c, proof, TacticData.cases("p"), LibErrorKind.SHAPE, "evidence of the wrong shape is an error, not no_match")
    refused(c, proof, TacticData.exact(""), LibErrorKind.SHAPE, "an empty evidence name is refused")
    refused(c, proof, TacticData.choose_left().then(TacticData.have("c", R_of_P)), LibErrorKind.KERNEL,
            "an error after successful steps rolls the whole attempt back")

    var bound = False
    try:
        _ = proof.compile(TacticData.skip().repeat(-1))
    except error:
        bound = error.kind == LibErrorKind.SHAPE
    c.check(bound, "a negative repeat bound is refused when compiled")

    # Candidates for another revision or an absent goal.
    var data = proof.current_goal().data()
    var plan = TacticData.choose_left().then(TacticData.exact("p"))
    var before = proof.format()
    var wrong = False
    try:
        _ = proof.by(Candidate(data.path(), data.revision() + 1, plan))
    except error:
        wrong = error.kind == LibErrorKind.SHAPE
    c.check(wrong and proof.format() == before, "a candidate for another revision is refused and changes nothing")
    var absent = False
    try:
        _ = proof.by(Candidate(["nowhere"], data.revision(), plan))
    except error:
        absent = error.kind == LibErrorKind.NO_MATCH
    c.check(absent and proof.format() == before, "a candidate for an absent path is refused")
    c.check(proof.by(Candidate(data.path(), data.revision(), plan)).status() == "solved", "the current candidate still runs")
    _ = proof.finish()

    # A snapshot keeps its own revision: after an in-place change, its candidate is stale.
    var rewritten = s.theorem("rewritten")
    var A = rewritten.type_var("A")
    var u = rewritten.var("u", A)
    var v = rewritten.var("v", A)
    _ = rewritten.given("uv", u == v)
    rewritten.goal(u == v)
    var snapshot = rewritten.current_goal()
    _ = rewritten.by(rewritten.tactics().rw("uv"))
    var old = snapshot.data()
    var stale = False
    try:
        _ = rewritten.by(Candidate(old.path(), old.revision(), TacticData.rfl()))
    except error:
        stale = error.kind == LibErrorKind.SHAPE
    c.check(stale, "a candidate from a snapshot taken before an in-place rewrite is stale")
    # A candidate that does not match leaves the handle's selection where it was.
    var fresh = rewritten.current_goal().data()
    var selected = rewritten.current_goal().path()
    c.check(rewritten.by(Candidate(fresh.path(), fresh.revision(), TacticData.split())).status() == "no_match", "a non-matching candidate reports no_match")
    c.check(rewritten.current_goal().path() == selected, "and keeps the selection")
    # Tokens belong to one proof: another proof's root goal does not accept it.
    var twin = s.theorem("twin", implies(P, P))
    var crossed = False
    try:
        _ = twin.by(Candidate(fresh.path(), fresh.revision(), TacticData.intro("p")))
    except error:
        crossed = error.kind == LibErrorKind.SHAPE
    c.check(crossed, "a candidate made for another proof's goal is refused")
    c.check(rewritten.by(Candidate(fresh.path(), fresh.revision(), TacticData.rfl())).status() == "solved", "the fresh candidate closes the rewritten goal")
    _ = rewritten.finish()

    # Names of the wrong kind are errors: a type parameter as an expression, a variable as a type.
    var kinds = s.theorem("kinds")
    var B = kinds.type_var("B")
    var w = kinds.var("w", B)
    kinds.goal(w == w)
    refused(c, kinds, TacticData.have("c", ExprData.infix("=", ExprData.name("B"), ExprData.name("B"))), LibErrorKind.SHAPE, "a type parameter's name is not an expression")
    refused(c, kinds, TacticData.have("c", ExprData.forall("x", TypeData.name("w"), ExprData.name("P"))), LibErrorKind.SHAPE, "a variable's name is not a type")
    kinds.rfl()
    _ = kinds.finish()

    # A definition named in data keeps its definition: unfold expands it.
    var both = s.define("Both", P & P, transparent=False)
    var unfolding = s.theorem("unfold_data", implies(P, both.symbol()))
    var steps = TacticData.intro("p").then(TacticData.unfold("Both")).then(TacticData.split()).then(TacticData.exact("p"))
    c.check(unfolding.by(unfolding.compile(steps)).status() == "solved", "unfold expands a global definition named in data")
    _ = unfolding.finish()
    var restated = s.theorem("unfold_claim", implies(P, both.symbol()))
    var claim = TacticData.intro("p").then(TacticData.have("c", ExprData.name("Both"))).then(
        TacticData.unfold("Both").then(TacticData.split()).then(TacticData.exact("p")).or_else(TacticData.exact("c")))
    c.check(restated.by(restated.compile(claim)).status() == "solved", "a definition resolved from data can be unfolded")
    _ = restated.finish()

    # Data from another session's names is resolved here, never carried over.
    var other = Session()
    _ = other.prop("Q")
    var foreign = other.theorem("foreign", implies(other.prop("S"), other.prop("U")))
    c.check(foreign.by(foreign.compile(TacticData.intro("p").then(TacticData.exact("P")))).status() == "no_match",
            "a name absent from this session does not match")
    c.finish()
