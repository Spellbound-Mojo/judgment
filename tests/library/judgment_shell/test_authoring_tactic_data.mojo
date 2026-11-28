"""Plain-data tactic programs behave as the value programs they describe.

Each scenario runs a TacticData program and the equivalent Tactic program on
twin drafts; the reports and finished statements must agree, and finished
statements must be the independently authored targets. Data is built before
any session exists and reused across sessions.
"""

from judgment_shell import Candidate, ExprData, LibErrorKind, Session, TacticData, TypeData, arrow, exists, forall, implies
from library.support.check import Checker


def forward_data() -> TacticData:
    # ∃x. F x ∨ G x → (∃x. F x) ∨ (∃x. G x), by names only.
    var pick = TacticData.choose_left().then(TacticData.witness(ExprData.name("w"))).then(TacticData.assumption()).or_else(
        TacticData.choose_right().then(TacticData.witness(ExprData.name("w"))).then(TacticData.assumption()))
    return TacticData.intro("h").then(TacticData.obtain("h", "w", "hw")).then(TacticData.cases("hw", "hf", "hg")).then(pick)


def main() raises:
    var c = Checker("authoring_tactic_data")
    var program = forward_data()

    # The same data in two sessions, against the value program.
    for _ in range(2):
        var s = Session()
        var proof = s.theorem("exists_or_data")
        var A = proof.type_var("A")
        var F = proof.var("F", arrow(A, s.prop_type()))
        var G = proof.var("G", arrow(A, s.prop_type()))
        var x = proof.bound_var("x", A)
        var statement = implies(exists(x, F(x) | G(x)), exists(x, F(x)) | exists(x, G(x)))
        proof.goal(statement)
        var twin = s.theorem("exists_or_value")
        var B = twin.type_var("A")
        var F2 = twin.var("F", arrow(B, s.prop_type()))
        var G2 = twin.var("G", arrow(B, s.prop_type()))
        var y = twin.bound_var("x", B)
        twin.goal(implies(exists(y, F2(y) | G2(y)), exists(y, F2(y)) | exists(y, G2(y))))
        var t = twin.tactics()
        var pick = t.choose_left().then(t.witness("w")).then(t.assumption()).or_else(t.choose_right().then(t.witness("w")).then(t.assumption()))
        var value = t.intro("h").then(t.obtain("h", "w", "hw")).then(t.cases("hw", "hf", "hg")).then(pick)
        var by_data = proof.by(proof.compile(program))
        var by_value = twin.by(value)
        c.check(by_data.status() == by_value.status() and by_data.status() == "solved", "data and value programs give the same report")
        var finished = proof.finish()
        c.check(len(finished.axioms()) == 0, "the data proof finishes without axioms")
        c.check(String(finished).endswith(String(twin.finish()).split("⊢")[1]), "data and value proofs finish with the same statement")

    # Expressions in data: binders, connectives, application, and name precedence.
    var s = Session()
    var P = s.prop("P")
    var T = s.declare_type("T")
    var R = s.symbol("R", arrow(T, s.prop_type()))
    var proof = s.theorem("forall_claim")
    var a = proof.var("a", T)
    _ = proof.given("ra", R(a))
    var z = proof.bound_var("z", T)
    proof.goal(implies(P, P & exists(z, R(z))))
    var claim = ExprData.exists("y", TypeData.name("T"), ExprData.app(ExprData.name("R"), [ExprData.name("y")]))
    var steps = TacticData.intro("p").then(TacticData.have("c", claim)).then(
        TacticData.witness(ExprData.name("a")).then(TacticData.exact("ra")).or_else(
            TacticData.split().then(TacticData.assumption())))
    var report = proof.by(proof.compile(steps))
    c.check(report.status() == "solved" and len(report.goals()) == 0 and report.work_spent() > 0, "a claim stated as data is proved and used")
    _ = proof.finish()

    # Binder names shadow goal names: ∀a:T. R a, with a header variable named a.
    var shadow = s.theorem("shadowed")
    var b = shadow.var("a", T)
    _ = shadow.given("all", forall(z, R(z)))
    shadow.goal(R(b))
    var stated = ExprData.forall("a", TypeData.name("T"), ExprData.app(ExprData.name("R"), [ExprData.name("a")]))
    c.check(shadow.by(shadow.compile(TacticData.have("again", stated))).status() == "progress", "a binder name in data shadows the header variable")
    var claimed = shadow.select(["claim", "again"])
    c.check(claimed.target().same_as(forall(z, R(z))), "the bound name refers to the binder, not to the variable")
    claimed.exact(claimed.fact("all"))
    var rest = shadow.select(List[String]())
    rest.exact(rest.use(rest.fact("again"), terms=[b]))
    _ = shadow.finish()

    # An absent name does not match; or_else tries the alternative.
    var absent = s.theorem("absent_names", implies(P, P))
    var missing = TacticData.intro("p").then(TacticData.exact("nothing"))
    c.check(absent.by(absent.compile(missing)).status() == "no_match", "an absent premise name does not match")
    c.check(absent.by(absent.compile(TacticData.intro("p").then(TacticData.witness(ExprData.name("ghost"))))).status() == "no_match", "an absent expression name does not match")
    c.check(absent.by(absent.compile(missing.or_else(TacticData.intro("p").then(TacticData.assumption())))).status() == "solved", "or_else runs the alternative")
    _ = absent.finish()

    # Registered theorems are cited by name.
    var registered = s.theorem("p_imp_p", implies(P, P))
    _ = registered.intro("p")
    registered.assumption()
    _ = registered.finish()
    var cite = s.theorem("cite", implies(P, P))
    c.check(cite.by(cite.compile(TacticData.exact("p_imp_p"))).status() == "solved", "exact cites a registered theorem when no premise has the name")
    _ = cite.finish()

    # Goal data describes the goal; its target resolves back to the same expression.
    var described = s.theorem("described")
    var d = described.var("d", T)
    _ = described.given("rd", R(d))
    var w = described.bound_var("w", T)
    described.goal(exists(w, R(w)) & R(d))
    var data = described.current_goal().data()
    c.check(data.path() == List[String]() and data.status() == "open", "goal data has the goal's path and status")
    c.check(data.variables() == ["d"] and data.variable_types()[0].format() == "T", "goal data lists the visible variables with their types")
    c.check(data.premises() == ["rd"] and data.statements()[0].format() == "R(d)", "goal data lists the visible premises with their statements")
    c.check(data.target().format() == "(∃w:T. R(w) ∧ R(d))", "the target is described with the displayed names")
    var restated = described.compile(TacticData.have("same", data.target()))
    c.check(described.by(restated).status() == "progress" and described.select(["claim", "same"]).target().same_as(exists(w, R(w)) & R(d)),
            "resolving the described target gives back the same expression")
    var main = described.select(List[String]())
    main.exact(main.fact("same"))

    # Candidates: a fresh one runs on its goal; an obsolete one is refused.
    var target = described.select(["claim", "same"])
    var goal = target.current_goal().data()
    var plan = TacticData.split().then(TacticData.witness(ExprData.name("d")).then(TacticData.exact("rd")).or_else(TacticData.exact("rd")))
    var candidate = Candidate(goal.path(), goal.revision(), plan)
    var before = described.format()
    var tried = target.trial(target.compile(plan))
    c.check(tried.status() == "solved" and described.format() == before, "a trial reports solved and leaves the draft unchanged")
    c.check(described.by(candidate).status() == "solved", "a candidate for the current revision runs on its goal")
    var stale = False
    try:
        _ = described.by(candidate)
    except error:
        stale = error.kind == LibErrorKind.SHAPE or error.kind == LibErrorKind.NO_MATCH
    c.check(stale, "a candidate for a goal that has changed is refused")
    c.check(len(described.finish().axioms()) == 0, "the candidate's proof finishes")

    # Reports name the goals left, and a capped attempt stops without changing the draft.
    var halves = s.theorem("halves", implies(P, P & P))
    var split = halves.by(halves.compile(TacticData.intro("p").then(TacticData.split())))
    var left_over = split.goals()
    c.check(len(left_over) == 2 and left_over[0] == ["left"] and left_over[1] == ["right"], "a report lists the paths of the goals it leaves")
    var current = halves.format()
    var capped = halves.by(halves.compile(TacticData.assumption().all_goals()), work=3)
    c.check(capped.status() == "resource_exhausted" and halves.format() == current and capped.work_spent() <= 3, "a capped attempt stops within its cap and changes nothing")
    c.check(halves.by(halves.compile(TacticData.assumption().all_goals())).status() == "solved", "the uncapped attempt succeeds")
    _ = halves.finish()
    c.finish()
