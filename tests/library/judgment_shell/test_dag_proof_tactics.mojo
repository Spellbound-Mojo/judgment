"""Tactics over the bank session: `Proof` steps, `Tactics` and `TacticData` checked against the statuses, changes, goal
paths, printed goals, finished statements and refusals they give on fixed scripts.

Covered: each combinator (then, or_else, repeat, all_goals, require_closed) and each primitive the session's proof
provides (intro, intro_var, split, the disjunct choices, witness, cases, obtain, have, define, exact, apply, rfl,
assumption, skip), steps by premise name, `compile` of `TacticData` with its name resolution and expression
descriptions, `Goal.data`, candidates and their revision tokens, trials, the reports' goal paths and work, and the
failure and limit paths: a failed or exhausted attempt changes neither the draft nor the session's rows (G9), and a
capped attempt keeps the rest of the allowance. A library refusal is checked by its kind and message, a kernel's by its
kind. Rfl decides convertibility first, and exhaustion is told by kernel kind. Sorry defers without evidence; rw, change
and unfold are `test_dag_proof_rewrite`'s.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import BankError, BankErrorKind, Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import (
    Candidate, ExprData, LibError, LibErrorKind, Session, TacticData, TacticReport, TypeData, forall, implies,
)
from judgment_core import ErrorKind
from judgment_shell.errors import _kernel_error
from judgment_shell._ws_handles import dag_arrow, dag_exists, forall, dag_iff, implies
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._dag_proof_rules import _exhausted
from judgment_shell._dag_proof_tactics import TacticReport
from library.support.dag_identity import checked_bank


def _err(e: LibError) -> String:
    return String(e.kind, ": ", e.message)


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _refused(n: String, expected: String, what: String) raises:
    # A library refusal by its kind and message; a kernel's (`expected` is "KERNEL") by its kind, the message being the
    # kernel's own.
    if expected == "KERNEL":
        assert_equal(String(n.split(":")[0]), "KERNEL", what)
    else:
        assert_equal(n, expected, what)


def _names(names: List[String]) -> String:
    # The names in order, as `[a, b]`.
    var text = String("[")
    for i in range(len(names)):
        if i > 0:
            text += ", "
        text += names[i]
    return text + "]"


def _report(r: TacticReport) -> String:
    # The report's status, whether it changed the draft, and the paths of the goals it leaves active, each from the
    # theorem root ("/" alone is the root).
    var text = String(r.status(), ", ", "changed" if r.changed() else "unchanged", ", goals [")
    var goals = r.goals()
    for i in range(len(goals)):
        if i > 0:
            text += "; "
        text += "/"
        for j in range(len(goals[i])):
            if j > 0:
                text += "/"
            text += goals[i][j]
    return text + "]"


def test_combinators() raises:
    """Then, or_else, repeat, all_goals and require_closed; rollback, no change, exhaustion and invalid evidence."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var new = dag_theorem(d, "composed", implies(dP, dP & dP))
    var dt = new.tactics()
    var dreport = new.by(dt.intro().then(dt.split()).then(dt.assumption()).require_closed())
    assert_equal(_report(dreport), "solved, changed, goals []", "composition closes every subgoal")
    assert_true(dreport.work_spent() > 0, "the attempt reports its work")
    assert_equal(new.finish().format(), "⊢ P → P ∧ P", "the composed theorem")

    var dretry = dag_theorem(d, "retry", (dP == dP) | dQ)
    assert_equal(_report(dretry.by(dt.choose_right().then(dt.rfl()).or_else(dt.choose_left().then(dt.rfl())))),
                 "solved, changed, goals []", "or_else restores the goal before the other disjunct")
    assert_equal(dretry.finish().format(), "⊢ P = P ∨ Q", "the alternative's theorem")

    var dfailed = dag_theorem(d, "failed", (dP == dP) & dQ)
    var before = dfailed.format()
    var rows = _rows(d)
    assert_equal(_report(dfailed.by(dt.split().then(dt.rfl()))), "no_match, unchanged, goals []",
                 "a later failure rolls back earlier solved children")
    assert_equal(dfailed.format(), "failed: 1 obligation\n\ngoal 0 [open] failed\n  ⊢ P = P ∧ Q", "the failed draft")
    assert_equal(dfailed.format(), before, "the failed draft is unchanged")
    assert_equal(Int(rows), Int(_rows(d)), "a failed attempt leaves no row (G9)")
    assert_equal(_report(dfailed.by(dt.skip().repeat(1000))), "no_change, unchanged, goals []",
                 "repeat stops when its body makes no change")
    assert_equal(Int(rows), Int(_rows(d)), "no change leaves no row")
    assert_equal(_report(dfailed.by(dt.split())), "progress, changed, goals [/left; /right]", "progress")
    assert_equal(dfailed.format(),
                 "failed: 2 obligations\n\ngoal 1 [open] failed [left]\n  ⊢ P = P\n\ngoal 2 [open] failed [right]\n"
                 "  ⊢ Q", "the split draft")
    assert_equal(dfailed.current_goal().format(), "goal 1 [open] failed [left]\n  ⊢ P = P", "the selected first child")

    var dmany = dag_theorem(d, "many", ((dP == dP) & (dQ == dQ)) & (dP == dP))
    assert_equal(_report(dmany.by(dt.split().or_else(dt.skip()).repeat(4))),
                 "progress, changed, goals [/left/left; /left/right; /right]",
                 "bounded repetition reports honest progress")
    assert_equal(dmany.format(),
                 "many: 3 obligations\n\ngoal 2 [open] many [right]\n  ⊢ P = P\n\ngoal 3 [open] many [left / left]\n"
                 "  ⊢ P = P\n\ngoal 4 [open] many [left / right]\n  ⊢ Q = Q", "the repeated splits")
    assert_equal(_report(dmany.by(dt.split().then(dt.rfl()).or_else(dt.rfl()).all_goals())),
                 "solved, changed, goals []", "all_goals visits every branch")
    assert_equal(dmany.finish().format(), "⊢ P = P ∧ Q = Q ∧ P = P", "the theorem by all_goals")

    # Closure counts every outstanding goal, not only the attempt's.
    var dopen = dag_theorem(d, "open", (dP == dP) & (dQ == dQ))
    var dparts = dopen.split()
    assert_equal(_report(dparts[1].by(dt.rfl().require_closed())), "no_match, unchanged, goals []",
                 "require_closed sees the sibling and rolls back")
    assert_equal(dopen.format(),
                 "open: 2 obligations\n\ngoal 1 [open] open [left]\n  ⊢ P = P\n\ngoal 2 [open] open [right]\n  ⊢ Q = Q",
                 "closure failure keeps both goals")
    assert_equal(_report(dparts[1].by(dt.rfl())), "progress, changed, goals []", "the sibling alone")

    # Exhaustion is distinct from no match, changes nothing, and can be retried.
    var dbounded = dag_theorem(d, "bounded", dP == dP)
    var dreflexivity = dt.rfl()
    before = dbounded.format()
    rows = _rows(d)
    d._state[].budget.remaining = 2
    dreport = dbounded.by(dreflexivity)
    d._state[].budget.remaining = 1000000
    assert_equal(_report(dreport), "resource_exhausted, unchanged, goals []", "resource exhaustion")
    assert_equal(dbounded.format(), before, "exhaustion keeps the draft")
    assert_equal(Int(rows), Int(_rows(d)), "exhaustion leaves no row (G9)")
    assert_equal(_report(dbounded.by(dreflexivity)), "solved, changed, goals []", "the retry")
    assert_equal(dbounded.finish().format(), "⊢ P = P", "the retried theorem")

    # Invalid explicit evidence is an error, never hidden by an alternative.
    var dinvalid = dag_theorem(d, "invalid", dP == dP)
    var n = String()
    try:
        _ = dinvalid.by(dt.exact(dinvalid.refl(dQ)).or_else(dt.rfl()))
    except e:
        n = _err(e)
    assert_equal(String(n.split(":")[0]), "KERNEL", "invalid evidence is not an alternative")
    assert_equal(dinvalid.format(), "invalid: 1 obligation\n\ngoal 0 [open] invalid\n  ⊢ P = P", "the refused draft")

    # Construction refusals: a negative bound, a foreign tactic.
    n = String()
    try:
        _ = dt.skip().repeat(-1)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: repeat requires a nonnegative bound", "a negative repeat bound")
    var bank2 = DagBank()
    var w2 = ArcPointer(bank2.writer())
    checked_bank(bank2, w2)
    var view2 = w2[].view()
    var other = Session._over(bank2, view2, 0, view2.top())
    var foreign = dag_theorem(other, "foreign", other.true_())
    var refused = False
    try:
        _ = dt.skip().then(foreign.tactics().skip())
    except e:
        refused = True
    assert_true(refused, "a tactic of another session is refused")
    refused = False
    try:
        _ = dinvalid.by(foreign.tactics().skip())
    except e:
        refused = True
    assert_true(refused, "a proof refuses another session's tactic")
    _ = bank.committed()
    _ = bank2.committed()


def test_steps() raises:
    """Each primitive, steps by premise name, and tactic and direct steps continuing each other's work."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dT = d.declare_type("T")
    var dF = d.symbol("F", dag_arrow(dT, d.prop_type()))
    var dG = d.symbol("G", dag_arrow(dT, d.prop_type()))
    var da = d.symbol("a", dT)

    # Existential distribution over disjunction: each direction one tactic.
    var new = dag_theorem(d, "exists_or")
    # The two sides bind distinct variables: an existential eliminated into a goal that binds its own variable
    # trips the session's capture check in `_exists_elim` (a P2 defect, reported separately).
    var dx = d.bound_var("x", dT)
    var dx2 = d.bound_var("x2", dT)
    new.goal(dag_iff(dag_exists(dx, dF(dx) | dG(dx)), dag_exists(dx2, dF(dx2)) | dag_exists(dx2, dG(dx2))))
    var dt = new.tactics()
    var ddirections = new.split()
    var dpick = dt.choose_left().then(dt.witness("w")).then(dt.assumption()).or_else(
        dt.choose_right().then(dt.witness("w")).then(dt.assumption()))
    assert_equal(_report(ddirections[0].by(dt.intro("h").then(dt.obtain("h", "w", "hw"))
                                           .then(dt.cases("hw", "hf", "hg")).then(dpick))),
                 "progress, changed, goals []", "intro, obtain, cases and witness compose by the names they give")
    assert_equal(new.format(),
                 "exists_or: 1 obligation\n\ngoal 2 [open] exists_or [backward]\n"
                 "  ⊢ (∃x2:T. F(x2)) ∨ (∃x2:T. G(x2)) → (∃x:T. F(x) ∨ G(x))", "the backward direction left")
    var deither = dt.choose_left().then(dt.assumption()).or_else(dt.choose_right().then(dt.assumption()))
    assert_equal(_report(ddirections[1].by(dt.intro("h").then(dt.cases("h", "l", "r")).then(
                     dt.obtain("l", "u", "hu").or_else(dt.obtain("r", "u", "hu"))).then(dt.witness("u"))
                 .then(deither))),
                 "solved, changed, goals []", "an absent premise name does not match, so or_else tries the other")
    assert_equal(new.finish().format(), "⊢ (∃x:T. F(x) ∨ G(x)) ↔ (∃x2:T. F(x2)) ∨ (∃x2:T. G(x2))",
                 "the equivalence by tactics")

    # Universal introduction, then direct steps on the variable the tactic named.
    var duniversal = dag_theorem(d, "forall_mixed")
    var dy = d.bound_var("y", dT)
    duniversal.goal(forall(dy, implies(dF(dy), dF(dy))))
    assert_equal(_report(duniversal.by(dt.intro("h"))), "no_match, unchanged, goals []",
                 "intro does not match a universal")
    assert_equal(_report(duniversal.by(dt.intro_var("z"))), "progress, changed, goals [/]",
                 "intro_var opens the universal")
    assert_equal(duniversal.variable("z").format(), "z", "the tactic's variable by name")
    assert_equal(duniversal.format(),
                 "forall_mixed: 1 obligation\n\ngoal 1 [open] forall_mixed\n  z: T\n  ⊢ F(z) → F(z)",
                 "the opened universal")
    duniversal.exact(duniversal.intro("hz"))
    assert_equal(duniversal.finish().format(), "⊢ ∀y:T. F(y) → F(y)", "the universal theorem")

    # Witness: explicit, by name, and of another type.
    var dexist = dag_theorem(d, "exists_witness")
    var dv = d.bound_var("v", dT)
    dexist.goal(implies(dF(da), dag_exists(dv, dF(dv))))
    assert_equal(_report(dexist.by(dt.witness(da))), "no_match, unchanged, goals []",
                 "witness does not match an implication")
    assert_equal(_report(dexist.by(dt.intro("ka").then(dt.witness(dP)))), "no_match, unchanged, goals []",
                 "a witness of another type does not match")
    assert_equal(_report(dexist.by(dt.intro("ka").then(dt.witness("nobody")))), "no_match, unchanged, goals []",
                 "an absent variable name does not match")
    assert_equal(_report(dexist.by(dt.intro("ka").then(dt.witness(da)).then(dt.exact("ka")))),
                 "solved, changed, goals []", "an explicit witness")
    assert_equal(dexist.finish().format(), "⊢ F(a) → (∃v:T. F(v))", "the existential theorem")

    # Cases: an error for a premise that is not a disjunction, no match for an absent one.
    var dswap = dag_theorem(d, "or_swap", implies(dP | dQ, dQ | dP))
    var n = String()
    var rows = _rows(d)
    try:
        _ = dswap.by(dt.intro("pq").then(dt.split()).or_else(dt.intro("pq").then(dt.cases("pq")))
                     .then(dt.cases("left")))
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: cases requires evidence of a disjunction", "cases on a premise that is not a disjunction")
    assert_equal(Int(rows), Int(_rows(d)), "an error leaves no row (G9)")
    assert_equal(dswap.format(), "or_swap: 1 obligation\n\ngoal 0 [open] or_swap\n  ⊢ P ∨ Q → Q ∨ P",
                 "the refused draft")
    assert_equal(_report(dswap.by(dt.cases("nothing"))), "no_match, unchanged, goals []", "cases on an absent premise")
    assert_equal(_report(dswap.by(dt.intro("pq").then(dt.cases("pq", "p", "q")).then(
                     dt.choose_right().then(dt.exact("p")).or_else(dt.choose_left().then(dt.exact("q")))))),
                 "solved, changed, goals []", "both branches, left first")
    assert_equal(dswap.finish().format(), "⊢ P ∨ Q → Q ∨ P", "the theorem by cases")

    # A direct step's evidence in a tactic, and the branches continued directly.
    var ddirect = dag_theorem(d, "or_direct", implies(dP | dQ, dQ | dP))
    var dpq = ddirect.intro("pq")
    assert_equal(_report(ddirect.by(dt.cases(dpq, "p", "q"))), "progress, changed, goals [/left; /right]",
                 "cases of a direct step")
    assert_equal(ddirect.format(),
                 "or_direct: 2 obligations\n\ngoal 2 [open] or_direct [left]\n  pq: [local] ⊢ P ∨ Q\n"
                 "  p: [local] ⊢ P\n  ⊢ Q ∨ P\n\ngoal 3 [open] or_direct [right]\n  pq: [local] ⊢ P ∨ Q\n"
                 "  q: [local] ⊢ Q\n  ⊢ Q ∨ P", "the two cases")
    ddirect.choose_right()
    ddirect.exact(ddirect.fact("p"))
    var dright = ddirect.select("right")
    dright.choose_left()
    dright.exact(dright.fact("q"))
    assert_equal(ddirect.finish().format(), "⊢ P ∨ Q → Q ∨ P", "the theorem continued directly")

    # Obtain names its property; one name for both is refused.
    var dnamed = dag_theorem(d, "obtain_named")
    var du = d.bound_var("u", dT)
    var du2 = d.bound_var("u2", dT)
    dnamed.goal(implies(dag_exists(du, dF(du)), dag_exists(du2, dF(du2))))
    n = String()
    try:
        _ = dnamed.by(dt.intro("e").then(dt.obtain("e", "m", "m")))
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: obtain names its witness and its property differently",
                 "one name for the witness and its property")
    assert_equal(_report(dnamed.by(dt.intro("e").then(dt.obtain("e", "k", "rk")))), "progress, changed, goals [/]",
                 "obtain continues with the witness")
    assert_equal(dnamed.format(),
                 "obtain_named: 1 obligation\n\ngoal 2 [open] obtain_named\n  e: [local] ⊢ ∃u:T. F(u)\n  k: T\n"
                 "  rk: [local] ⊢ F(k)\n  ⊢ ∃u2:T. F(u2)", "the obtained witness and property")
    dnamed.witness(dnamed.variable("k"))
    dnamed.exact(dnamed.fact("rk"))
    assert_equal(dnamed.finish().format(), "⊢ (∃u:T. F(u)) → (∃u2:T. F(u2))", "the theorem by obtain")

    # Have leaves the claim, then the continuation; a named premise that does not prove the goal is an error.
    var dclaimed = dag_theorem(d, "have_claim", implies(dP, dP & dP))
    var dclaim = dt.intro("hp").then(dt.have("c", dP)).then(dt.assumption().or_else(dt.split().then(dt.exact("c"))))
    assert_equal(_report(dclaimed.by(dclaim)), "solved, changed, goals []",
                 "the claim is proved first and closes the continuation")
    assert_equal(dclaimed.finish().format(), "⊢ P → P ∧ P", "the theorem by a claim")
    var dwrong = dag_theorem(d, "exact_wrong", implies(dP, dP & dP))
    n = String()
    try:
        _ = dwrong.by(dt.intro("hp").then(dt.exact("hp").or_else(dt.split())))
    except e:
        n = _err(e)
    assert_equal(String(n.split(":")[0]), "KERNEL", "a named premise that does not prove the goal")
    assert_equal(dwrong.format(), "exact_wrong: 1 obligation\n\ngoal 0 [open] exact_wrong\n  ⊢ P → P ∧ P",
                 "the refused draft")

    # A local definition continues in its scope.
    var dlocal = dag_theorem(d, "define_tactic", implies(dP, dP))
    assert_equal(_report(dlocal.by(dt.define("dd", dP))), "progress, changed, goals [/]", "define continues")
    assert_equal(dlocal.format(),
                 "define_tactic: 1 obligation\n\ngoal 1 [open] define_tactic\n  dd: Prop\n  [local] ⊢ dd = P\n"
                 "  ⊢ P → P", "the definition's scope")
    assert_equal(dlocal.defining_eq(dlocal.variable("dd")).format(), "[local] ⊢ dd = P",
                 "the defined symbol's equation by name")
    dlocal.exact(dlocal.intro("hd"))
    assert_equal(dlocal.finish().format(), "⊢ P → P", "the theorem through a definition")

    # Exact and apply by premise name.
    var drules = dag_theorem(d, "by_names", implies(implies(dP, dQ), implies(dP, dQ)))
    assert_equal(_report(drules.by(dt.intro("pq").then(dt.intro("p")).then(dt.exact("absent")))),
                 "no_match, unchanged, goals []", "an absent name")
    assert_equal(_report(drules.by(dt.intro("pq").then(dt.intro("p")).then(dt.apply("pq")).then(dt.exact("p")))),
                 "solved, changed, goals []", "apply and exact take premises introduced earlier")
    assert_equal(drules.finish().format(), "⊢ (P → Q) → P → Q", "the theorem by names")

    # An empty name is refused when the tactic is built.
    var dfactory = dag_theorem(d, "empty_names", dP).tactics()
    for which in range(4):
        n = String()
        try:
            if which == 0:
                _ = dfactory.apply("")
            elif which == 1:
                _ = dfactory.exact("")
            elif which == 2:
                _ = dfactory.witness("")
            else:
                _ = dfactory.cases("")
        except e:
            n = _err(e)
        assert_equal(n, "SHAPE: a tactic's premise or variable name is not empty", String("an empty name ", which))

    # A deferred goal remains outstanding and blocks closure; requiring closure rolls the whole attempt back.
    var later = dag_theorem(d, "later", implies(dP == dQ, dP == dQ))
    var lt = later.tactics()
    var before = later.format()
    rows = _rows(d)
    for which in range(2):
        if which == 0:
            assert_equal(_report(later.by(lt.intro("e").then(lt.sorry()).require_closed())),
                         "no_match, unchanged, goals []", "deferred work blocks closure")
        else:
            assert_equal(_report(later.by(lt.intro("e").then(lt.skip()).or_else(lt.sorry()).then(lt.rw("e"))
                                          .then(lt.sorry()).require_closed())),
                         "no_match, unchanged, goals []", "deferred rewritten work blocks closure")
        assert_equal(later.format(), before, "a failed closure changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), "a failed closure leaves no row")
    _ = bank.committed()


def test_data() raises:
    """Compile of TacticData: name resolution, expressions, goal data, candidates, trials and reports."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dT = d.declare_type("T")
    var dR = d.symbol("R", dag_arrow(dT, d.prop_type()))
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)

    # A data program by names.
    var pick = TacticData.choose_left().then(TacticData.witness(ExprData.name("w"))).then(
        TacticData.assumption()).or_else(
        TacticData.choose_right().then(TacticData.witness(ExprData.name("w"))).then(TacticData.assumption()))
    var forward = TacticData.intro("h").then(TacticData.obtain("h", "w", "hw")).then(
        TacticData.cases("hw", "hf", "hg")).then(pick)
    var dG = d.symbol("G", dag_arrow(dT, d.prop_type()))
    var new = dag_theorem(d, "exists_or_data")
    var dx = d.bound_var("x", dT)
    var dx2 = d.bound_var("x2", dT)
    new.goal(implies(dag_exists(dx, dR(dx) | dG(dx)), dag_exists(dx2, dR(dx2)) | dag_exists(dx2, dG(dx2))))
    assert_equal(_report(new.by(new.compile(forward))), "solved, changed, goals []", "a data program by names")
    assert_equal(new.finish().format(), "⊢ (∃x:T. R(x) ∨ G(x)) → (∃x2:T. R(x2)) ∨ (∃x2:T. G(x2))",
                 "the data program's theorem")

    # A claim stated as data, resolved and used.
    var claim = ExprData.exists("y", TypeData.name("T"), ExprData.app(ExprData.name("R"), [ExprData.name("y")]))
    var steps = TacticData.intro("p").then(TacticData.have("c", claim)).then(
        TacticData.witness(ExprData.name("a")).then(TacticData.exact("ra")).or_else(
            TacticData.split().then(TacticData.assumption())))
    var dstated = dag_theorem(d, "forall_claim")
    _ = dstated.given("ra", dR(da))
    var dz = d.bound_var("z", dT)
    dstated.goal(implies(dP, dP & dag_exists(dz, dR(dz))))
    var dreport = dstated.by(dstated.compile(steps))
    assert_equal(_report(dreport), "solved, changed, goals []", "a claim stated as data")
    assert_true(dreport.work_spent() > 0, "the data attempt reports its work")
    assert_equal(dstated.finish().format(), "⊢ R(a) → P → P ∧ (∃z:T. R(z))", "the theorem by a data claim")

    # A binder name in data shadows a proof variable's: ∀k:T. R k, after intro_var named k.
    var dshadow = dag_theorem(d, "shadowed")
    _ = dshadow.given("all", forall(dz, dR(dz)))
    dshadow.goal(forall(dz, dR(dz)))
    var dk = dshadow.intro_var("k")
    var bound = TacticData.have("again", ExprData.forall("k", TypeData.name("T"),
                                                          ExprData.app(ExprData.name("R"), [ExprData.name("k")])))
    assert_equal(_report(dshadow.by(dshadow.compile(bound))), "progress, changed, goals [/claim/again; /]",
                 "a shadowing binder")
    var dclaimed = dshadow.select(["claim", "again"])
    assert_equal(dclaimed.target().format(), "∀k:T. R(k)", "the binder, not the variable")
    dclaimed.exact(dclaimed.fact("all"))
    var drest = dshadow.select(List[String]())
    drest.exact(drest.use(drest.fact("again"), terms=[dk]))
    assert_equal(dshadow.finish().format(), "⊢ (∀z:T. R(z)) → (∀z:T. R(z))", "the shadowing theorem")
    # A binder named as a global constant shadows it in the claim.
    var dglobal_name = dag_theorem(d, "global_binder", dP)
    var shadows = TacticData.have("c", ExprData.forall("a", TypeData.name("T"),
                                                        ExprData.app(ExprData.name("R"), [ExprData.name("a")])))
    var n = String()
    var rows = _rows(d)
    try:
        _ = dglobal_name.by(dglobal_name.compile(shadows))
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: binder name now shadows a global declaration; create a fresh bound_var",
                 "a binder named as a global declaration")
    assert_equal(Int(rows), Int(_rows(d)), "the refused binder leaves no row")
    var drepeated = dag_theorem(d, "repeated", dP)
    var body = ExprData.app(ExprData.name("R"), [ExprData.name("z")])
    var again = TacticData.have("z_again", ExprData.exists("z", TypeData.name("T"), body))
    assert_equal(_report(drepeated.by(drepeated.compile(again))), "progress, changed, goals [/claim/z_again; /]",
                 "a binder named as a session variable")
    assert_equal(drepeated.format(),
                 "repeated: 2 obligations\n\ngoal 1 [open] z_again [claim / z_again]\n  ⊢ ∃z:T. R(z)\n\n"
                 "goal 2 [open] repeated\n  z_again: [claim] [local] ⊢ ∃z:T. R(z)\n  ⊢ P",
                 "the repeated binder's claim")

    # Absent names do not match; or_else tries the alternative; a registered theorem is cited by name.
    var dabsent = dag_theorem(d, "absent_names", implies(dP, dP))
    var missing = TacticData.intro("p").then(TacticData.exact("nothing"))
    assert_equal(_report(dabsent.by(dabsent.compile(missing))), "no_match, unchanged, goals []", "an absent premise")
    var ghost = TacticData.intro("p").then(TacticData.witness(ExprData.name("ghost")))
    assert_equal(_report(dabsent.by(dabsent.compile(ghost))), "no_match, unchanged, goals []",
                 "an absent expression name")
    var fallback = missing.or_else(TacticData.intro("p").then(TacticData.assumption()))
    assert_equal(_report(dabsent.by(dabsent.compile(fallback))), "solved, changed, goals []", "or_else")
    assert_equal(dabsent.finish().format(), "⊢ P → P", "the alternative's theorem")
    var dcite = dag_theorem(d, "cite", implies(dP, dP))
    assert_equal(_report(dcite.by(dcite.compile(TacticData.exact("absent_names")))), "solved, changed, goals []",
                 "a registered theorem by name")
    assert_equal(dcite.finish().format(), "⊢ P → P", "the citing theorem")

    # Goal data describes the goal; its target resolves back to the same expression.
    var ddescribed = dag_theorem(d, "described")
    _ = ddescribed.given("rd", dR(db))
    var dv = d.bound_var("v", dT)
    ddescribed.goal(dag_exists(dv, dR(dv)) & dR(db))
    var ddata = ddescribed.current_goal().data()
    assert_equal(_names(ddata.path()), "[]", "goal data's path")
    assert_equal(ddata.status(), "open", "goal data's status")
    assert_equal(ddata.target().format(), "(∃v:T. R(v) ∧ R(b))", "goal data's target")
    assert_equal(_names(ddata.premises()), "[rd]", "goal data's premises")
    assert_equal(_names(ddata.variables()), "[]", "goal data's variables")
    assert_equal(_names(ddata.type_params()), "[]", "goal data's type parameters")
    var statements = String()
    for i in range(len(ddata.statements())):
        statements += ddata.statements()[i].format() + "\n"
    assert_equal(statements, "R(b)\n", "goal data's statements")
    var restated = TacticData.have("same", ddata.target())
    assert_equal(_report(ddescribed.by(ddescribed.compile(restated))), "progress, changed, goals [/claim/same; /]",
                 "the described target restated")
    assert_equal(ddescribed.select(["claim", "same"]).target().format(), "(∃v:T. R(v)) ∧ R(b)",
                 "the target resolves back")
    var dmain = ddescribed.select(List[String]())
    dmain.exact(dmain.fact("same"))

    # Candidates and trials.
    var dtarget = ddescribed.select(["claim", "same"])
    var dgoal = dtarget.current_goal().data()
    var plan = TacticData.split().then(
        TacticData.witness(ExprData.name("b")).then(TacticData.exact("rd")).or_else(TacticData.exact("rd")))
    var before = ddescribed.format()
    rows = _rows(d)
    assert_equal(_report(dtarget.trial(dtarget.compile(plan))), "solved, unchanged, goals []", "a trial")
    assert_equal(ddescribed.format(), before, "a trial changes nothing")
    assert_equal(Int(rows), Int(_rows(d)), "a trial leaves no row")
    n = String()
    try:
        _ = ddescribed.by(Candidate(dgoal.path(), dgoal.revision() + 1, plan))
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: the candidate was made for an earlier revision of its goal",
                 "a candidate for another revision")
    n = String()
    try:
        _ = ddescribed.by(Candidate(["nowhere"], dgoal.revision(), plan))
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: no outstanding goal has this name or path", "a candidate for an absent path")
    var twin = dag_theorem(d, "twin", implies(dP, dP))
    n = String()
    try:
        var source = dag_theorem(d, "twin_source", implies(dP, dP)).current_goal().data()
        _ = twin.by(Candidate(source.path(), source.revision(), TacticData.intro("p")))
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: the candidate was made for an earlier revision of its goal", "another proof's token")
    assert_equal(_report(ddescribed.by(Candidate(dgoal.path(), dgoal.revision(), plan))), "solved, changed, goals []",
                 "a current candidate")
    n = String()
    try:
        _ = ddescribed.by(Candidate(dgoal.path(), dgoal.revision(), plan))
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: no outstanding goal has this name or path", "a candidate for a goal that has changed")
    assert_equal(ddescribed.finish().format(), "⊢ R(b) → (∃v:T. R(v)) ∧ R(b)", "the candidate's theorem")

    # Reports name the goals left; a capped attempt stops within its cap and changes nothing.
    var dhalves = dag_theorem(d, "halves", implies(dP, dP & dP))
    var split = TacticData.intro("p").then(TacticData.split())
    assert_equal(_report(dhalves.by(dhalves.compile(split))), "progress, changed, goals [/left; /right]",
                 "the goals left")
    before = dhalves.format()
    rows = _rows(d)
    var start = d._state[].budget.remaining
    var close = TacticData.assumption().all_goals()
    var dcapped = dhalves.by(dhalves.compile(close), work=3)
    var spent = start - d._state[].budget.remaining
    assert_equal(_report(dcapped), "resource_exhausted, unchanged, goals []", "a capped attempt")
    assert_true(dcapped.work_spent() <= 3, "a capped attempt spends at most its cap")
    assert_equal(dhalves.format(), before, "a capped attempt changes nothing")
    assert_equal(Int(rows), Int(_rows(d)), "a capped attempt leaves no row")
    assert_true(spent >= dcapped.work_spent(), "compile and the attempt are charged")
    assert_equal(_report(dhalves.by(dhalves.compile(close))), "solved, changed, goals []", "the uncapped attempt")
    assert_equal(dhalves.finish().format(), "⊢ P → P ∧ P", "the halves theorem")
    _ = bank.committed()


def test_data_failures() raises:
    """Ill-typed, ambiguous, unsupported or obsolete data refuses with fixed kinds and changes nothing (G9)."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dT = d.declare_type("T")
    _ = d.symbol("R", dag_arrow(dT, d.prop_type()))
    var new = dag_theorem(d, "failures", implies(dP, dP | dP))
    _ = new.intro("p")
    var R_of_P = ExprData.app(ExprData.name("R"), [ExprData.name("P")])
    var programs: List[TacticData] = [
        TacticData.have("c", R_of_P),
        TacticData.have("c", ExprData.infix("⊕", ExprData.name("P"), ExprData.name("P"))),
        TacticData.have("c", ExprData.infix("=", ExprData.integer(1), ExprData.integer(2))),
        TacticData.have("c", ExprData.infix("=", ExprData.name("P"), ExprData.rational(1, 2))),
        TacticData.have("c", ExprData.forall("x", TypeData.name("R"), ExprData.name("P"))),
        TacticData.have("c", ExprData.name("T")),
        TacticData.cases("p"),
        TacticData.exact(""),
        TacticData.choose_left().then(TacticData.have("c", R_of_P)),
        TacticData.have("c", ExprData.forall("", TypeData.name("T"), ExprData.name("P"))),
        TacticData.have("c", ExprData.prefix("~", ExprData.name("P"))),
    ]
    var refusals: List[String] = [
        "KERNEL",
        "SHAPE: a data program uses an unknown infix symbol",
        "SHAPE: a numeral in a data program needs an operand of known type",
        "UNSUPPORTED: rational numerals in data programs are not supported yet",
        "SHAPE: a type name in a data program names something else",
        "SHAPE: a name in a data program names something other than a constant",
        "SHAPE: cases requires evidence of a disjunction",
        "SHAPE: a data program's evidence name is not empty",
        "KERNEL",
        "SHAPE: a bound variable in a data program has a name",
        "SHAPE: a data program uses an unknown prefix symbol",
    ]
    for i in range(len(programs)):
        var before = new.format()
        var rows = _rows(d)
        var n = String()
        try:
            _ = new.by(new.compile(programs[i]))
        except e:
            n = _err(e)
        _refused(n, refusals[i], String("data refusal ", i))
        assert_equal(new.format(), before, "a refused data program changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), "a refused data program leaves no row (G9)")
    # Arithmetic and numerals with a typed partner: refused when no arithmetic profile is bound.
    var n = String()
    try:
        _ = new.by(new.compile(TacticData.have("c", ExprData.infix("=", ExprData.name("P"), ExprData.integer(1)))))
    except e:
        n = _err(e)
    assert_equal(n, "UNSUPPORTED: this type has no arithmetic profile; bind its operations explicitly",
                 "a numeral without an arithmetic profile")
    n = String()
    try:
        _ = new.by(new.compile(TacticData.have("c", ExprData.prefix("-", ExprData.name("P")))))
    except e:
        n = _err(e)
    assert_equal(n, "UNSUPPORTED: this type has no arithmetic profile; bind its operations explicitly",
                 "arithmetic without an arithmetic profile")
    assert_equal(_report(new.by(new.compile(TacticData.sorry()))), "progress, changed, goals []",
                 "a data step defers without evidence")
    assert_equal(new.current_goal().status(), "deferred", "the data goal is deferred")
    new.resume()
    assert_equal(_report(new.by(new.compile(TacticData.choose_left().then(TacticData.exact("p"))))),
                 "solved, changed, goals []", "the valid program")
    assert_equal(new.finish().format(), "⊢ P → P ∨ P", "the theorem after refusals")

    # Names of the wrong kind: a type parameter as an expression, a variable as a type.
    var dkinds = dag_theorem(d, "kinds")
    var dB = dkinds.type_var("B")
    var du = d.bound_var("u", dB)
    dkinds.goal(forall(du, du == du))
    _ = dkinds.intro_var("w")
    var wrong: List[TacticData] = [
        TacticData.have("c", ExprData.infix("=", ExprData.name("B"), ExprData.name("B"))),
        TacticData.have("c", ExprData.forall("x", TypeData.name("w"), ExprData.name("P"))),
    ]
    var wrong_refusals: List[String] = [
        "SHAPE: a data program uses a type parameter's name as an expression",
        "SHAPE: a data program uses a variable's name as a type",
    ]
    for i in range(len(wrong)):
        n = String()
        try:
            _ = dkinds.by(dkinds.compile(wrong[i]))
        except e:
            n = _err(e)
        assert_equal(n, wrong_refusals[i], String("a name of the wrong kind ", i))
    var typed = TacticData.have("c", ExprData.forall("x", TypeData.name("B"), ExprData.infix(
        "=", ExprData.name("x"), ExprData.name("w"))))
    assert_equal(_report(dkinds.by(dkinds.compile(typed))), "progress, changed, goals [/claim/c; /]",
                 "a type parameter as a type")
    assert_equal(dkinds.format(),
                 "kinds: 2 obligations\n\ngoal 2 [open] c [claim / c]\n  type B\n  w: B\n  ⊢ ∀x:B. x = w\n\n"
                 "goal 3 [open] kinds\n  type B\n  w: B\n  c: [claim] [local] ⊢ ∀x:B. x = w\n  ⊢ w = w",
                 "the claim over the type parameter")

    # Data from another session's names is resolved here, never carried over.
    var foreign = dag_theorem(d, "foreign", implies(dP, dP))
    assert_equal(foreign.by(foreign.compile(TacticData.intro("p").then(TacticData.exact("S")))).status(), "no_match",
                 "a name absent from this session does not match")
    _ = bank.committed()


def test_limits() raises:
    """Every allowance of a data attempt, uncapped and capped, either succeeds or changes nothing."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dT = d.declare_type("T")
    var dR = d.symbol("R", dag_arrow(dT, d.prop_type()))
    var da = d.symbol("a", dT)
    var claim = ExprData.exists("y", TypeData.name("T"), ExprData.app(ExprData.name("R"), [ExprData.name("y")]))
    var program = TacticData.intro("p").then(TacticData.have("c", claim)).then(
        TacticData.witness(ExprData.name("a")).then(TacticData.exact("ra")).or_else(
            TacticData.split().then(TacticData.assumption())))
    var names: List[String] = ["uncapped", "capped"]
    for mode in range(2):
        var proof = dag_theorem(d, names[mode])
        _ = proof.given("ra", dR(da))
        var dz = d.bound_var(String("z", mode), dT)
        proof.goal(implies(dP, dP & dag_exists(dz, dR(dz))))
        var tactic = proof.compile(program)
        var before = proof.format()
        var rows = _rows(d)
        # The cost: a trial spends what the attempt spends.
        var cost = proof.trial(tactic).work_spent()
        assert_true(cost > 0, "the program costs work")
        var allowance = UInt64(0)
        while allowance < cost:
            # The engine's own row allowance is not the authoring budget; keep it ample.
            d._state[].work.remaining = UInt64(1) << 40
            var report: TacticReport
            var start: UInt64
            if mode == 0:
                d._state[].budget.remaining = allowance
                start = allowance
                report = proof.by(tactic)
            else:
                d._state[].budget.remaining = 1000000
                start = 1000000
                report = proof.by(tactic, work=allowance)
                assert_true(report.work_spent() <= allowance, "a capped attempt spends at most its cap")
            assert_equal(report.status(), "resource_exhausted", "less than the cost exhausts the attempt")
            assert_equal(Int(start - d._state[].budget.remaining), Int(report.work_spent()),
                         "the attempt keeps the rest of the allowance")
            d._state[].budget.remaining = 1000000
            assert_equal(proof.format(), before, "exhaustion changes nothing")
            assert_equal(Int(rows), Int(_rows(d)), "exhaustion leaves no row (G9)")
            allowance += 1 if allowance < 64 or cost - allowance < 64 else (cost - allowance) // 2
        d._state[].budget.remaining = 1000000
        d._state[].work.remaining = UInt64(1) << 40
        # Installing the draft costs a little more than the trial: the least sufficient cap is just above it.
        var cap = cost
        var report = proof.by(tactic) if mode == 0 else proof.by(tactic, work=cap)
        while report.status() == "resource_exhausted" and cap < cost + 256:
            assert_equal(proof.format(), before, "exhaustion changes nothing")
            cap += 1
            report = proof.by(tactic, work=cap)
        assert_equal(report.status(), "solved", "the cost suffices")
        assert_true(mode == 0 or report.work_spent() <= cap, "the successful attempt spends at most its cap")
        _ = proof.finish()
    _ = bank.committed()


def test_apply() raises:
    """Application in tactics: inferred and supplied premises, residual implications, negation, rollback, mismatch."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dL = d.bound_var("L", d.prop_type())
    var dRt = d.bound_var("Rt", d.prop_type())
    var djoined = forall(dL, forall(dRt, implies(dL, implies(dRt, dL & dRt))))
    var djoin = d.axiom("conjunction", djoined)
    var new = dag_theorem(d, "joined", implies(dP, implies(dQ, dP & dQ)))
    var dt = new.tactics()
    assert_equal(_report(new.by(dt.intro("p").then(dt.intro("q")).then(dt.apply(djoin)).then(dt.assumption())
                                .require_closed())),
                 "solved, changed, goals []", "then visits every inferred premise")
    assert_equal(new.finish().format(), "[assuming 1 axiom] ⊢ P → Q → P ∧ Q\n  axioms: conjunction",
                 "the theorem by application")

    var dprefix = dag_theorem(d, "prefix", implies(dP, implies(dQ, dP & dQ)))
    var dp = dprefix.intro("p")
    _ = dprefix.intro("q")
    assert_equal(_report(dprefix.by(dt.apply(djoin, using=[dp]))), "progress, changed, goals [/premise_2]",
                 "a supplied prefix")
    assert_equal(_names(dprefix.current_goal().path()), "[premise_2]", "the remaining premise is selected")
    assert_equal(dprefix.format(),
                 "prefix: 1 obligation\n\ngoal 3 [open] prefix [premise_2]\n  p: [local] ⊢ P\n  q: [local] ⊢ Q\n  ⊢ Q",
                 "the remaining premise")
    assert_equal(_report(dprefix.by(dt.assumption())), "solved, changed, goals []", "the selected root finishes")
    assert_equal(dprefix.finish().format(), "[assuming 1 axiom] ⊢ P → Q → P ∧ Q\n  axioms: conjunction",
                 "the theorem with a supplied prefix")

    var dsupplied = dag_theorem(d, "supplied", implies(dP, implies(dQ, dP & dQ)))
    dp = dsupplied.intro("p")
    var dq = dsupplied.intro("q")
    assert_equal(_report(dsupplied.by(dt.apply(djoin, using=[dp, dq]).then(dt.intro("never")))),
                 "solved, changed, goals []", "no children skip a following tactic")
    assert_equal(dsupplied.finish().format(), "[assuming 1 axiom] ⊢ P → Q → P ∧ Q\n  axioms: conjunction",
                 "the fully supplied theorem")

    var dresidual = dag_theorem(d, "residual")
    var drule = dresidual.given("rule", implies(dP, implies(dQ, dP)))
    _ = dresidual.given("p", dP)
    dresidual.goal(implies(dQ, dP))
    assert_equal(_report(dresidual.by(dt.apply(drule).then(dt.assumption()))), "solved, changed, goals []",
                 "application stops at a matching residual implication")
    assert_equal(dresidual.finish().format(), "⊢ (P → Q → P) → P → Q → P", "the residual theorem")
    var dwhole = dag_theorem(d, "whole", djoined)
    assert_equal(_report(dwhole.by(dt.apply(djoin))), "solved, changed, goals []", "a matching universal target")
    assert_equal(dwhole.finish().format(),
                 "[assuming 1 axiom] ⊢ ∀L:Prop. ∀Rt:Prop. L → Rt → L ∧ Rt\n  axioms: conjunction", "the whole theorem")
    var dnegative = dag_theorem(d, "negative")
    var dno = dnegative.given("no", ~dP)
    _ = dnegative.given("yes", dP)
    dnegative.goal(d.false_())
    assert_equal(_report(dnegative.by(dt.apply(dno).then(dt.assumption()))), "solved, changed, goals []",
                 "a terminal negation exposes its positive premise")
    assert_equal(dnegative.finish().format(), "⊢ ¬P → P → False", "the theorem by negation")

    # A later failure rolls the application back; an alternative starts from the original goal.
    var dfailed = dag_theorem(d, "failed", implies(dP, dP & dQ))
    _ = dfailed.intro("p")
    var before = dfailed.format()
    var rows = _rows(d)
    assert_equal(_report(dfailed.by(dt.apply(djoin).then(dt.assumption()).require_closed())),
                 "no_match, unchanged, goals []", "a later premise fails")
    assert_equal(_report(dfailed.by(dt.apply(djoin).then(dt.assumption()).or_else(dt.skip()))),
                 "no_change, unchanged, goals []", "the fallback")
    assert_equal(dfailed.format(), before, "the rolled-back draft")
    assert_equal(Int(rows), Int(_rows(d)), "the rolled-back attempts leave no row")
    var dmismatch = dag_theorem(d, "mismatch", dQ == dQ)
    assert_equal(_report(dmismatch.by(dt.apply(dmismatch.refl(dP)).or_else(dt.rfl()))), "solved, changed, goals []",
                 "a checked mismatch allows an alternative")
    assert_equal(dmismatch.finish().format(), "⊢ Q = Q", "the alternative's theorem")

    # An open claim's premise is visible to the continuation, but closure sees the claim.
    var dclaims = dag_theorem(d, "claims", dP == dP)
    var dclaim = dclaims.have("deferred", dP == dP)
    assert_equal(_report(dclaims.by(dt.apply(dclaim.fact()).require_closed())), "no_match, unchanged, goals []",
                 "closure cannot hide the open claim")
    assert_equal(_report(dclaims.by(dt.apply(dclaim.fact()))), "progress, changed, goals []",
                 "the claim closes the continuation")
    var n = String()
    try:
        _ = dclaim.by(dt.apply(dclaim.fact()).or_else(dt.rfl()))
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: the target must extend the premise's context",
                 "a claim cannot justify itself through a tactic")
    dclaim.rfl()
    assert_equal(dclaims.finish().format(), "⊢ P = P", "the theorem through the claim")

    # Bounded self-application is honest progress.
    var dcycle = dag_theorem(d, "cycle")
    var dself_rule = dcycle.given("self_rule", implies(dP, dP))
    dcycle.goal(dP)
    assert_equal(_report(dcycle.by(dt.apply(dself_rule).repeat(3))),
                 "progress, changed, goals [/premise_1/premise_1/premise_1]", "repeat obeys its bound")
    assert_equal(_names(dcycle.current_goal().path()), "[premise_1, premise_1, premise_1]",
                 "the third premise is selected")
    assert_equal(dcycle.format(),
                 "cycle: 1 obligation\n\ngoal 3 [open] cycle [premise_1 / premise_1 / premise_1]\n"
                 "  self_rule: [local] ⊢ P → P\n  ⊢ P", "the self-application")

    # Invalid inputs are errors of the direct rule's kind, never alternatives; a checked mismatch is recoverable.
    var dT = d.declare_type("T")
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)
    var dD = d.symbol("D", dag_arrow(dT, d.prop_type()))
    var df = d.symbol("f", dag_arrow(dT, dT))
    var dconditions = dag_theorem(d, "conditions")
    var dx = d.bound_var("x", dT)
    var dcrule = dconditions.given("rule", forall(dx, implies(dD(dx), df(dx) == dx)))
    var ddacond = dconditions.given("da", dD(da))
    var ddbcond = dconditions.given("db", dD(db))
    dconditions.goal(df(da) == da)
    var input_refusals: List[String] = [
        "NO_MATCH: apply premise 1: expected D(a); supplied D(b)",
        "KERNEL",
        "SHAPE: apply accepts at most 1 premise facts; supplied 2",
    ]
    for which in range(3):
        n = String()
        before = dconditions.format()
        rows = _rows(d)
        try:
            if which == 0:
                _ = dconditions.by(dt.apply(dcrule, using=[ddbcond]).or_else(dt.skip()))
            elif which == 1:
                _ = dconditions.by(dt.apply(dcrule, terms=[db], using=[ddacond]).or_else(dt.skip()))
            else:
                _ = dconditions.by(dt.apply(dcrule, using=[ddacond, ddacond]).or_else(dt.skip()))
        except e:
            n = _err(e)
        _refused(n, input_refusals[which], String("invalid application input ", which))
        assert_equal(dconditions.format(), before, "a refused application changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), "a refused application leaves no row")
    assert_equal(_report(dconditions.by(dt.apply(dcrule, terms=[db], using=[ddbcond]))),
                 "no_match, unchanged, goals []", "a valid specialization mismatches")
    assert_equal(_report(dconditions.by(dt.apply(dcrule, terms=[db], using=[ddbcond]).or_else(
                     dt.apply(dcrule, using=[ddacond])))),
                 "solved, changed, goals []", "only a checked mismatch enables the alternative")
    assert_equal(dconditions.finish().format(), "⊢ (∀x:T. D(x) → f(x) = x) → D(a) → D(b) → f(a) = a",
                 "the conditional theorem")

    # Sibling evidence is validated before the target is compared.
    var dsibling = dag_theorem(d, "sibling", implies(dP, dP) & implies(dQ, dQ))
    var dbranches = dsibling.split()
    var dbp = dbranches[0].intro("p")
    _ = dbranches[1].intro("q")
    n = String()
    try:
        _ = dbranches[1].by(dt.apply(dbp).or_else(dt.assumption()))
    except e:
        n = _err(e)
    assert_equal(String(n.split(":")[0]), "SHAPE", "sibling evidence is not visible")
    assert_equal(dsibling.format(),
                 "sibling: 2 obligations\n\ngoal 3 [open] sibling [left]\n  p: [local] ⊢ P\n  ⊢ P\n\n"
                 "goal 4 [open] sibling [right]\n  q: [local] ⊢ Q\n  ⊢ Q", "the sibling refusal keeps both branches")
    _ = bank.committed()


def test_rfl_decision() raises:
    """Rfl decides convertibility first: sides that do not convert are no match and leave no row (G9); a refusal of
    the step itself raises, also under `or_else`, never a no match."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var new = dag_theorem(d, "distinct", dP == dQ)
    var dt = new.tactics()
    var before = new.format()
    var rows = _rows(d)
    assert_equal(_report(new.by(dt.rfl())), "no_match, unchanged, goals []", "sides that do not convert are no match")
    assert_equal(_report(new.by(dt.rfl().or_else(dt.skip()))), "no_change, unchanged, goals []",
                 "no match lets the alternative run")
    assert_equal(new.format(), before, "no match keeps the draft")
    assert_equal(Int(rows), Int(_rows(d)), "no match leaves no row (G9)")

    # A goal authored while `add` is an ordinary constant, its sides one node once `add` is ACU: they convert, so rfl
    # is not a no match, and the step's own refusal raises.
    var T = d.declare_type("T")
    var add = d.symbol("add", dag_arrow(T, dag_arrow(T, T)))
    var zero = d.symbol("zero", T)
    var a = d.symbol("a", T)
    var b = d.symbol("b", T)
    var x = d.bound_var("x", T)
    var y = d.bound_var("y", T)
    var z = d.bound_var("z", T)
    var assoc = d.axiom("assoc", forall(x, forall(y, forall(z, add(add(x, y), z) == add(x, add(y, z))))))
    var comm = d.axiom("comm", forall(x, forall(y, add(x, y) == add(y, x))))
    var unit = d.axiom("unit", forall(x, add(zero, x) == x))
    var swapped = dag_theorem(d, "swapped", add(a, b) == add(b, a))
    var st = swapped.tactics()
    assert_equal(swapped.by(st.rfl()).status(), "no_match", "an ordinary constant's swapped arguments do not convert")
    _ = d.acu_operator(add, zero, assoc, comm, unit)
    before = swapped.format()
    rows = _rows(d)
    for alternative in range(2):
        var failure: String
        try:
            var report = swapped.by(st.rfl().or_else(st.skip())) if alternative else swapped.by(st.rfl())
            failure = String("reported ", report.status())
        except e:
            assert_true(e.kind != LibErrorKind.NO_MATCH, "the step's refusal is not a no match")
            failure = _err(e)
        print("rfl after the ACU declaration:", failure)
        assert_true(not failure.startswith("reported"), "the step's refusal raises, also under or_else")
        assert_equal(swapped.format(), before, "the refusal keeps the draft")
        assert_equal(Int(rows), Int(_rows(d)), "the refusal leaves no row (G9)")
    _ = bank.committed()


def test_exhaustion_kind() raises:
    """A wrapped exhausted allowance carries the kernel kind `LIMIT`, the message unchanged; exhaustion is told by
    kind, never by message."""
    var limit = _kernel_error("reading the bank: ", BankError(BankErrorKind.LIMIT, "3 steps, 2 left"))
    assert_true(limit.kind == LibErrorKind.KERNEL, "a wrapped exhaustion is a kernel error")
    assert_true(limit.kernel_kind == ErrorKind.LIMIT, "its kernel kind is LIMIT")
    assert_equal(limit.message, "reading the bank: LIMIT: 3 steps, 2 left", "the message is unchanged")
    assert_true(_exhausted(limit), "exhaustion by kind")
    var other = _kernel_error("reading the bank: ", BankError(BankErrorKind.UNKNOWN_ID, "row 7 (says LIMIT)"))
    assert_true(other.kernel_kind == ErrorKind.INTERNAL, "another bank failure is not LIMIT")
    assert_equal(other.message, "reading the bank: UNKNOWN_ID: row 7 (says LIMIT)", "its message is unchanged")
    assert_true(not _exhausted(other), "another failure is not exhaustion")
    assert_true(not _exhausted(LibError(LibErrorKind.KERNEL, "a: LIMIT")), "a message alone is not exhaustion")
    assert_true(_exhausted(LibError(LibErrorKind.LIMIT, "out of work")), "the library's own LIMIT")


def run() raises:
    """Run the test's checks."""
    test_combinators()
    test_steps()
    test_data()
    test_data_failures()
    test_limits()
    test_apply()
    test_rfl_decision()
    test_exhaustion_kind()
    print("test_dag_proof_tactics: ok")


def main() raises:
    run()
