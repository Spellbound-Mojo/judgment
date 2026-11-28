"""Rewriting and conversion in place over the bank session.

Each script runs through `_DagProof` and checks the goals, focused expressions and finished statements it prints, the
statuses its tactics report, and its refusals (a library refusal by its message, a kernel's by its kind). Covered: a
focus's `to` by evidence and by a theorem its endpoints instantiate, `rw` (inferred arguments, `reverse`, conditions,
successive rewrites joined to the goal's transport), `change` with and without an unfolding set, `unfold` by a
definition (at the root, nested, applied) and by a local symbol, the proof's `change` and `unfold`, and the tactic steps
`rw` (by evidence, by a declared fact, by premise name), `change` and `unfold` and their `TacticData` forms. A refused
step leaves the goal and the session's rows as they were (G9). Also: `rw` with type arguments and with terms, `to` with
premises, the unfolding of a polymorphic definition (its type arguments by matching), each of these in the first of two
branches after the second was worked, every allowance below each operation's cost refused as exhaustion with nothing
changed, and a tactic whose stored expression a checkout made stale refused as `KERNEL`.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import ExprData, LibError, Session, TacticData, TacticReport
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Definition, Expr, Fact, Step, dag_arrow, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import _DagProof, dag_theorem
from judgment_shell._dag_proof_rules import Focus, _exhausted
from judgment_shell._dag_proof_tactics import Tactic, TacticReport
from library.support.dag_identity import checked_bank


def _err(e: LibError) -> String:
    return String(e.kind, ": ", e.message)


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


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


def test_focus_to_and_rw() raises:
    """A focus's to and rw: evidence, theorems, reverse, conditions, successive rewrites, and refusals."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)
    var dc = d.symbol("c", dT)
    var df = d.symbol("f", dag_arrow(dT, dT))
    var dg = d.symbol("g", dag_arrow(dT, dag_arrow(dT, dT)))
    var dP = d.symbol("P", dag_arrow(dT, d.prop_type()))
    var dab = d.axiom("ab", da == db)
    var dx = d.bound_var("x", dT)
    var dy = d.bound_var("y", dT)
    var dcomm = d.axiom("comm", forall(dx, forall(dy, dg(dx, dy) == dg(dy, dx))))
    var dz = d.bound_var("z", dT)
    var dfixed = d.axiom("fixed", forall(dz, implies(dP(dz), df(dz) == dz)))
    var dpa = d.axiom("pa", dP(da))

    # To by evidence, at a nested occurrence.
    var dby_to = dag_theorem(d, "by_to", df(da) == df(db))
    var dfocus = dby_to.lhs().at(da).to(db, using=dab)
    assert_equal(dfocus.expression().format(), "b", "the refreshed focus")
    assert_equal(dby_to.format(), "by_to: 1 obligation\n\ngoal 0 [open] by_to\n  ⊢ f(b) = f(b)", "the goal after to")
    dby_to.rfl()
    assert_equal(dby_to.finish().format(), "[assuming 1 axiom] ⊢ f(a) = f(b)\n  axioms: ab", "the theorem by to")

    # To by a theorem whose universals both endpoints determine.
    var dswapped = dag_theorem(d, "swapped", dg(da, db) == dg(db, da))
    _ = dswapped.lhs().to(dg(db, da), using=dcomm)
    assert_equal(dswapped.format(), "swapped: 1 obligation\n\n"
                                    "goal 0 [open] swapped\n"
                                    "  ⊢ g(b, a) = g(b, a)", "the goal after to by a theorem")
    dswapped.rfl()
    assert_equal(dswapped.finish().format(), "[assuming 1 axiom] ⊢ g(a, b) = g(b, a)\n"
                                             "  axioms: comm", "the theorem by to by a theorem")

    # Rw with inferred arguments, inside an application.
    var dinner = dag_theorem(d, "inner", df(dg(da, db)) == df(dg(db, da)))
    _ = dinner.lhs().at(dg(da, db)).rw(dcomm)
    assert_equal(dinner.format(), "inner: 1 obligation\n\n"
                                  "goal 0 [open] inner\n"
                                  "  ⊢ f(g(b, a)) = f(g(b, a))", "the goal after rw")
    dinner.rfl()
    assert_equal(dinner.finish().format(), "[assuming 1 axiom] ⊢ f(g(a, b)) = f(g(b, a))\n"
                                           "  axioms: comm", "the theorem by rw")

    # Rw reversed, by a proof-local step.
    var dback = dag_theorem(d, "back", df(db) == df(da))
    _ = dback.lhs().at(db).rw(dback.use(dab), reverse=True)
    assert_equal(dback.format(), "back: 1 obligation\n\n"
                                 "goal 0 [open] back\n"
                                 "  ⊢ f(a) = f(a)", "the goal after a reversed rw")
    dback.rfl()
    assert_equal(dback.finish().format(), "[assuming 1 axiom] ⊢ f(b) = f(a)\n"
                                          "  axioms: ab", "the theorem by a reversed rw")

    # Rw by a conditional theorem with its premise's evidence.
    var dcond = dag_theorem(d, "cond", df(da) == da)
    _ = dcond.lhs().rw(dfixed, using=[dcond.use(dpa)])
    assert_equal(dcond.format(), "cond: 1 obligation\n\n"
                                 "goal 0 [open] cond\n"
                                 "  ⊢ a = a", "the goal after a conditional rw")
    dcond.rfl()
    assert_equal(dcond.finish().format(), "[assuming 2 axioms] ⊢ f(a) = a\n"
                                          "  axioms: fixed, pa", "the theorem by a conditional rw")

    # Successive rewrites: the second joins the first's transport.
    var dtwice = dag_theorem(d, "twice", dg(da, da) == dg(db, db))
    var dfirst = dtwice.lhs().at(da, occurrence=1)
    _ = dfirst.rw(dab)
    var n = String()
    var rows = _rows(d)
    try:
        _ = dfirst.rw(dab)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: stale focus: select the occurrence again", "a stale focus")
    assert_equal(Int(rows), Int(_rows(d)), "a stale focus leaves no row")
    _ = dtwice.lhs().at(da).rw(dab)
    assert_equal(dtwice.format(), "twice: 1 obligation\n\n"
                                  "goal 0 [open] twice\n"
                                  "  ⊢ g(b, b) = g(b, b)", "the goal after two rewrites")
    dtwice.rfl()
    assert_equal(dtwice.finish().format(), "[assuming 1 axiom] ⊢ g(a, a) = g(b, b)\n"
                                           "  axioms: ab", "the theorem by two rewrites")

    # Refusals change neither the goal nor the session's rows.
    var drefused = dag_theorem(d, "refused", df(da) == df(dc))
    var dpa_used = drefused.use(dpa)
    var before = drefused.format()
    var refusals: List[String] = [
        "SHAPE: rewrite evidence has different equality endpoints",
        "SHAPE: rewrite evidence has different equality endpoints",
        "SHAPE: rw premise 1: expected P(a); missing evidence",
        "NO_MATCH: authored expression shapes do not match",
        "SHAPE: rw requires an equality or a theorem concluding equality",
        "NO_MATCH: authored expression shapes do not match",
        "SHAPE: rw requires 1 premise facts; supplied 2",
    ]
    for which in range(7):
        n = String()
        rows = _rows(d)
        try:
            if which == 0:
                _ = drefused.lhs().at(da).to(dc, using=dab)
            elif which == 1:
                _ = drefused.lhs().rw(dab)
            elif which == 2:
                _ = drefused.lhs().rw(dfixed)
            elif which == 3:
                _ = drefused.lhs().rw(dcomm)
            elif which == 4:
                _ = drefused.lhs().at(da).rw(dpa_used)
            elif which == 5:
                _ = drefused.lhs().at(da).to(dc, using=dcomm)
            else:
                _ = drefused.lhs().rw(dfixed, using=[dpa_used, dpa_used])
        except e:
            n = _err(e)
        assert_equal(n, refusals[which], String("a refused rewrite ", which))
        assert_equal(drefused.format(), before, "a refused rewrite changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), String("a refused rewrite leaves no row ", which))
    _ = bank.committed()


def test_change_and_unfold() raises:
    """Change with and without unfolding, unfold by a definition and by a local symbol, and their refusals."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var da = d.symbol("a", dT)
    _ = d.symbol("b", dT)
    var df = d.symbol("f", dag_arrow(dT, dT))
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dvisible = d.define("Visible", dP)
    var dhidden = d.define("Hidden", dP, transparent=False)
    var dp = d.bound_var("p", d.prop_type())
    var dduplicate = d.define("duplicate", dag_lambda(dp, dp & dp))

    # Change with an unfolding set, then rfl.
    var dconversion = dag_theorem(d, "conversion", dvisible.symbol() == dP)
    dconversion.change(dP == dP, unfold=[dvisible])
    assert_equal(dconversion.format(), "conversion: 1 obligation\n\n"
                                       "goal 0 [open] conversion\n"
                                       "  ⊢ P = P", "the goal after change with unfolding")
    dconversion.rfl()
    assert_equal(dconversion.finish().format(), "⊢ Visible = P", "the theorem by change")

    # Change by β alone.
    var dbeta = dag_theorem(d, "beta")
    var dx = d.bound_var("x", dT)
    dbeta.goal(dag_lambda(dx, df(dx))(da) == df(da))
    dbeta.change(df(da) == df(da))
    assert_equal(dbeta.format(), "beta: 1 obligation\n\n"
                                 "goal 0 [open] beta\n"
                                 "  ⊢ f(a) = f(a)", "the goal after change by β")
    dbeta.rfl()
    assert_equal(dbeta.finish().format(), "⊢ (λx:T. f(x))(a) = f(a)", "the theorem by change by β")

    # Refused changes: no conversion, an opaque definition, a focus's change that does not convert.
    var drefused = dag_theorem(d, "refused", dvisible.symbol() == dP)
    var dPP = dP == dP
    var before = drefused.format()
    for which in range(4):
        var n = String()
        var rows = _rows(d)
        try:
            if which == 0:
                drefused.change(dPP)
            elif which == 1:
                drefused.change(dPP, unfold=[dhidden])
            elif which == 2:
                _ = drefused.lhs().change(dQ)
            else:
                drefused.change(dQ)
        except e:
            n = _err(e)
        assert_equal(String(n.split(":")[0]), "KERNEL", String("a refused change ", which))
        assert_equal(drefused.format(), before, "a refused change changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), String("a refused change leaves no row ", which))
    # A focus's change with unfolding.
    _ = drefused.lhs().change(dP, unfold=[dvisible])
    assert_equal(drefused.format(), "refused: 1 obligation\n\n"
                                    "goal 0 [open] refused\n"
                                    "  ⊢ P = P", "the goal after a focus's change")
    drefused.rfl()
    assert_equal(drefused.finish().format(), "⊢ Visible = P", "the theorem by a focus's change")

    # Unfold by a definition: at the root, then nested occurrences.
    var droot = dag_theorem(d, "root")
    var dpremise = droot.given("premise", dP)
    droot.goal(dduplicate.symbol()(dP))
    droot.unfold(dduplicate)
    assert_equal(droot.format(), "root: 1 obligation\n\n"
                                 "goal 0 [open] root\n"
                                 "  premise: [local] ⊢ P\n"
                                 "  ⊢ P ∧ P", "the goal after unfold")
    droot.exact(droot.conjoin(dpremise, dpremise))
    assert_equal(droot.finish().format(), "⊢ P → duplicate(P)", "the theorem by unfold")
    var dup = dduplicate.symbol()
    var dnested = dag_theorem(d, "nested", dup(dup(dP)) == ((dP & dP) & (dP & dP)))
    var dfocus = dnested.lhs().unfold(dduplicate)
    assert_equal(dfocus.expression().format(), "duplicate(P) ∧ duplicate(P)", "one unfold does not expand nested calls")
    _ = dfocus.at(dup(dP), occurrence=1).unfold(dduplicate)
    _ = dnested.lhs().at(dup(dP)).unfold(dduplicate)
    assert_equal(dnested.format(), "nested: 1 obligation\n\n"
                                   "goal 0 [open] nested\n"
                                   "  ⊢ (P ∧ P ∧ (P ∧ P)) = (P ∧ P ∧ (P ∧ P))", "the goal after nested unfolds")
    dnested.rfl()
    assert_equal(dnested.finish().format(),
                 "⊢ duplicate(duplicate(P)) = (P ∧ P ∧ (P ∧ P))", "the theorem by nested unfolds")

    # Unfold by a local symbol: at a focus, and at the root of a claim.
    var dlocal = dag_theorem(d, "local", implies(dP, df(da) == df(da)))
    _ = dlocal.intro("hp")
    var dk = dlocal.define("k", df(da))
    var dq = dlocal.define("q", dP)
    var dclaim = dlocal.have("kk", dk == df(da))
    _ = dclaim.lhs().unfold(dk)
    assert_equal(dlocal.format(), "local: 2 obligations\n\n"
                                  "goal 4 [open] kk [claim / kk]\n"
                                  "  hp: [local] ⊢ P\n"
                                  "  k: T\n"
                                  "  [local] ⊢ k = f(a)\n"
                                  "  q: Prop\n"
                                  "  [local] ⊢ q = P\n"
                                  "  ⊢ f(a) = f(a)\n\n"
                                  "goal 5 [open] local\n"
                                  "  hp: [local] ⊢ P\n"
                                  "  k: T\n"
                                  "  [local] ⊢ k = f(a)\n"
                                  "  q: Prop\n"
                                  "  [local] ⊢ q = P\n"
                                  "  kk: [claim] [local] ⊢ k = f(a)\n"
                                  "  ⊢ f(a) = f(a)", "the claim after a focus's unfold")
    dclaim.rfl()
    var dheld = dlocal.have("hq", dq)
    dheld.unfold(dq)
    assert_equal(dlocal.format(), "local: 2 obligations\n\n"
                                  "goal 6 [open] hq [claim / hq]\n"
                                  "  hp: [local] ⊢ P\n"
                                  "  k: T\n"
                                  "  [local] ⊢ k = f(a)\n"
                                  "  q: Prop\n"
                                  "  [local] ⊢ q = P\n"
                                  "  kk: [claim] [local] ⊢ k = f(a)\n"
                                  "  ⊢ P\n\n"
                                  "goal 7 [open] local\n"
                                  "  hp: [local] ⊢ P\n"
                                  "  k: T\n"
                                  "  [local] ⊢ k = f(a)\n"
                                  "  q: Prop\n"
                                  "  [local] ⊢ q = P\n"
                                  "  kk: [claim] [local] ⊢ k = f(a)\n"
                                  "  hq: [claim] [local] ⊢ q\n"
                                  "  ⊢ f(a) = f(a)", "the claim after the proof's unfold")
    dheld.exact(dheld.fact("hp"))
    dlocal.rfl()
    assert_equal(dlocal.finish().format(), "⊢ P → f(a) = f(a)", "the theorem by local unfolds")

    # Refused unfolds.
    var dother = dag_theorem(d, "other", dup(dP) == (dP & dP))
    before = dother.format()
    var refusals: List[String] = [
        "NO_MATCH: the selected expression has a different definition as its head",
        "NO_MATCH: the selected expression does not have this definition as its head",
        "NO_MATCH: the selected expression does not have this definition as its head",
        "NO_MATCH: the selected expression does not have this definition as its head",
    ]
    for which in range(4):
        var n = String()
        var rows = _rows(d)
        try:
            if which == 0:
                _ = dother.lhs().unfold(dvisible)
            elif which == 1:
                _ = dother.rhs().unfold(dduplicate)
            elif which == 2:
                dother.unfold(dduplicate)
            else:
                _ = dother.lhs().at(dP).unfold(dduplicate)
        except e:
            n = _err(e)
        assert_equal(n, refusals[which], String("a refused unfold ", which))
        assert_equal(dother.format(), before, "a refused unfold changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), String("a refused unfold leaves no row ", which))
    var dsymbols = dag_theorem(d, "symbols", implies(dP, df(da) == df(da)))
    _ = dsymbols.intro("hp")
    var dj = dsymbols.define("j", df(da))
    before = dsymbols.format()
    refusals = [
        "NO_MATCH: selected expression has a different local definition as its head",
        "SHAPE: symbol is not a definition in this proof",
    ]
    for which in range(2):
        var n = String()
        var rows = _rows(d)
        try:
            if which == 0:
                _ = dsymbols.lhs().unfold(dj)
            else:
                _ = dsymbols.lhs().unfold(da)
        except e:
            n = _err(e)
        assert_equal(n, refusals[which], String("a refused symbol unfold ", which))
        assert_equal(dsymbols.format(), before, "a refused symbol unfold changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), String("a refused symbol unfold leaves no row ", which))
    _ = bank.committed()


def test_tactics() raises:
    """The rw, change and unfold steps, by value, by name and as data, with their outcomes and refusals."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)
    var df = d.symbol("f", dag_arrow(dT, dT))
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dab = d.axiom("ab", da == db)
    var dvisible = d.define("Visible", dP)
    var dhidden = d.define("Hidden", dP, transparent=False)
    var dp = d.bound_var("p", d.prop_type())
    var dduplicate = d.define("duplicate", dag_lambda(dp, dp & dp))
    var dup = dduplicate.symbol()

    # Rw by a declared fact, by a step, and by premise name; a left side that differs is no match.
    var dby_fact = dag_theorem(d, "by_fact", da == db)
    var dt = dby_fact.tactics()
    assert_equal(_report(dby_fact.by(dt.rw(dab).then(dt.rfl()))), "solved, changed, goals []", "rw by a fact")
    assert_equal(dby_fact.finish().format(), "[assuming 1 axiom] ⊢ a = b\n  axioms: ab", "the theorem by rw by a fact")
    var dby_step = dag_theorem(d, "by_step", df(da) == df(db))
    dt = dby_step.tactics()
    var dab_used = dby_step.use(dab)
    var rows = _rows(d)
    assert_equal(_report(dby_step.by(dt.rw(dab_used))), "no_match, unchanged, goals []", "rw of another side")
    assert_equal(Int(rows), Int(_rows(d)), "no match leaves no row")
    var dby_name = dag_theorem(d, "by_name", implies(df(da) == df(db), df(da) == df(db)))
    dt = dby_name.tactics()
    assert_equal(_report(dby_name.by(dt.intro("e").then(dt.rw("absent")))),
                 "no_match, unchanged, goals []", "rw by an absent name")
    assert_equal(_report(dby_name.by(dt.intro("e").then(dt.rw("e")).then(dt.rfl()))),
                 "solved, changed, goals []", "rw by premise name")
    assert_equal(dby_name.finish().format(), "⊢ f(a) = f(b) → f(a) = f(b)", "the theorem by rw by name")
    # Evidence that is no equation is an error.
    var dnot_eq = dag_theorem(d, "not_eq", implies(dP, da == db))
    dt = dnot_eq.tactics()
    var before = dnot_eq.format()
    var n = String()
    rows = _rows(d)
    try:
        _ = dnot_eq.by(dt.intro("h").then(dt.rw("h")))
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: rewrite tactic requires equality evidence", "rw by a premise that is no equation")
    assert_equal(dnot_eq.format(), before, "a refused rw changes nothing")
    assert_equal(Int(rows), Int(_rows(d)), "a refused rw leaves no row")

    # Change: applied, no change, no match, and an invalid unfolding set.
    var dconversion = dag_theorem(d, "conversion", dvisible.symbol() == dP)
    dt = dconversion.tactics()
    assert_equal(_report(dconversion.by(dt.change(dvisible.symbol() == dP))),
                 "no_change, unchanged, goals []", "change to the target itself")
    assert_equal(_report(dconversion.by(dt.change(dQ == dP))),
                 "no_match, unchanged, goals []", "change without conversion")
    assert_equal(_report(dconversion.by(dt.change(dP == dP))),
                 "no_match, unchanged, goals []", "change without unfolding")
    assert_equal(_report(dconversion.by(dt.change(dQ == dP, unfold=[dvisible]))), "no_match, unchanged, goals []",
                 "change with unfolding, no conversion")
    before = dconversion.format()
    n = String()
    var opaque = dt.change(dP == dP, unfold=[dhidden])
    rows = _rows(d)
    try:
        _ = dconversion.by(opaque)
    except e:
        n = _err(e)
    assert_equal(String(n.split(":")[0]), "KERNEL", "change with an opaque definition")
    assert_equal(dconversion.format(), before, "a refused change changes nothing")
    assert_equal(Int(rows), Int(_rows(d)), "a refused change leaves no row")
    assert_equal(_report(dconversion.by(dt.change(dP == dP, unfold=[dvisible]).then(dt.rfl()))),
                 "solved, changed, goals []", "change with unfolding")
    assert_equal(dconversion.finish().format(), "⊢ Visible = P", "the theorem by the change step")

    # Unfold by a definition and by a local symbol; another head is no match.
    var droot = dag_theorem(d, "root", implies(dP, dup(dP)))
    dt = droot.tactics()
    assert_equal(_report(droot.by(dt.intro("h").then(dt.unfold(dvisible)))),
                 "no_match, unchanged, goals []", "unfold of another definition")
    assert_equal(_report(droot.by(dt.intro("h").then(dt.unfold(dduplicate)))),
                 "progress, changed, goals [/]", "unfold of the head's definition")
    assert_equal(droot.format(), "root: 1 obligation\n\n"
                                 "goal 1 [open] root\n"
                                 "  h: [local] ⊢ P\n"
                                 "  ⊢ P ∧ P", "the goal after the unfold step")
    assert_equal(_report(droot.by(dt.split().then(dt.assumption().all_goals()))),
                 "solved, changed, goals []", "the unfolded goal closed")
    assert_equal(droot.finish().format(), "⊢ P → duplicate(P)", "the theorem by the unfold step")
    var dlocal = dag_theorem(d, "local", implies(dP, dP))
    _ = dlocal.intro("hp")
    var dq = dlocal.define("q", dP)
    var dheld = dlocal.have("hq", dq)
    dt = dheld.tactics()
    assert_equal(_report(dheld.by(dt.unfold(dvisible))),
                 "no_match, unchanged, goals []", "unfold of a definition at a symbol")
    assert_equal(_report(dheld.by(dt.unfold(dq).then(dt.exact("hp")))),
                 "progress, changed, goals []", "unfold of a local symbol")
    dlocal.exact(dlocal.fact("hp"))
    assert_equal(dlocal.finish().format(), "⊢ P → P", "the theorem by a local unfold step")

    # The data forms.
    var ddata = dag_theorem(d, "data", implies(da == db, implies(dP, da == db)))
    var program = TacticData.intro("e").then(TacticData.intro("hp")).then(TacticData.rw("absent"))
    assert_equal(_report(ddata.by(ddata.compile(program))),
                 "no_match, unchanged, goals []", "rw as data by an absent name")
    program = TacticData.intro("e").then(TacticData.intro("hp")).then(TacticData.rw("e"))
    assert_equal(_report(ddata.by(ddata.compile(program))), "progress, changed, goals [/]", "rw as data by premise name")
    assert_equal(ddata.format(), "data: 1 obligation\n\n"
                                 "goal 2 [open] data\n"
                                 "  e: [local] ⊢ a = b\n"
                                 "  hp: [local] ⊢ P\n"
                                 "  ⊢ b = b", "the goal after rw as data")
    assert_equal(_report(ddata.by(ddata.compile(TacticData.rfl()))), "solved, changed, goals []", "rfl as data")
    assert_equal(ddata.finish().format(), "⊢ a = b → P → a = b", "the theorem by data")
    var dcited = dag_theorem(d, "cited", da == db)
    program = TacticData.rw("ab").then(TacticData.rfl())
    assert_equal(_report(dcited.by(dcited.compile(program))),
                 "solved, changed, goals []", "rw as data by a fact's name")
    assert_equal(dcited.finish().format(), "[assuming 1 axiom] ⊢ a = b\n"
                                           "  axioms: ab", "the theorem by rw as data by a fact's name")
    var dnamed = dag_theorem(d, "named", implies(dP, dup(dP)))
    var unfolding = TacticData.intro("h").then(TacticData.unfold("duplicate")).then(TacticData.split()).then(
        TacticData.assumption().all_goals())
    assert_equal(_report(dnamed.by(dnamed.compile(unfolding))), "solved, changed, goals []", "unfold as data")
    assert_equal(dnamed.finish().format(), "⊢ P → duplicate(P)", "the theorem by unfold as data")
    var daliased = dag_theorem(d, "aliased", dvisible.symbol() == dP)
    var same_p = ExprData.infix("=", ExprData.name("P"), ExprData.name("P"))
    assert_equal(_report(daliased.by(daliased.compile(TacticData.change(same_p, ["Absent"])))),
                 "no_match, unchanged, goals []", "an absent definition name")
    assert_equal(_report(daliased.by(daliased.compile(TacticData.change(same_p, ["Visible"]).then(TacticData.rfl())))),
                 "solved, changed, goals []", "change as data with unfolding")
    assert_equal(daliased.finish().format(), "⊢ Visible = P", "the theorem by change as data")
    var dsymbol = dag_theorem(d, "symbol", implies(dP, dP))
    _ = dsymbol.intro("hp")
    var dr = dsymbol.define("r", dP)
    var dheld_r = dsymbol.have("hr", dr)
    var r_steps = TacticData.unfold("r").then(TacticData.exact("hp"))
    assert_equal(_report(dheld_r.by(dheld_r.compile(r_steps))),
                 "progress, changed, goals []", "unfold of a symbol as data")
    assert_equal(dsymbol.format(), "symbol: 1 obligation\n\n"
                                   "goal 4 [open] symbol\n"
                                   "  hp: [local] ⊢ P\n"
                                   "  r: Prop\n"
                                   "  [local] ⊢ r = P\n"
                                   "  hr: [claim] [local] ⊢ r\n"
                                   "  ⊢ P", "the goal after unfold of a symbol as data")
    # Data that names no definition: refused or reported, nothing changed.
    var dfailing = dag_theorem(d, "failing", dvisible.symbol() == dP)
    before = dfailing.format()
    var refusals: List[TacticData] = [
        TacticData.unfold("P"),
        TacticData.change(same_p, ["P"]),
        TacticData.change(same_p, ["ab"]),
        TacticData.unfold("Absent"),
    ]
    var outcomes: List[String] = [
        "SHAPE: the name is not a definition",
        "SHAPE: the name is not a definition",
        "SHAPE: the name is not a definition",
        "reported no_match",
    ]
    for i in range(len(refusals)):
        rows = _rows(d)
        try:
            n = String("reported ", dfailing.by(dfailing.compile(refusals[i])).status())
        except e:
            n = _err(e)
        assert_equal(n, outcomes[i], String("refused data ", i))
        assert_equal(dfailing.format(), before, "refused data changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), String("refused data leaves no row ", i))
    _ = bank.committed()


def _sweep_focus(d: Session, mut proof: _DagProof, focus: Optional[Focus], op: Int, what: String,
                 e: Optional[Expr] = None, fact: Optional[Fact] = None,
                 definition: Optional[Definition] = None, kind: Optional[TypeExpr] = None,
                 step: Optional[Step] = None) raises:
    # Every allowance below the operation's cost refuses it as exhaustion (LIMIT, or KERNEL of kernel kind LIMIT),
    # leaving the draft's text and the session's rows; the first allowance that suffices runs it.
    var text = proof.format()
    var rows = _rows(d)
    var allowance = UInt64(0)
    while True:
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = allowance
        var failure = String()
        var exhausted = False
        try:
            if op == 0:
                _ = focus.value().to(e.value(), using=fact.value())
            elif op == 1:
                _ = focus.value().to(e.value(), using=fact.value(), premises=[step.value()])
            elif op == 2:
                _ = focus.value().rw(fact.value())
            elif op == 3:
                _ = focus.value().rw(fact.value(), type_args=[kind.value()])
            elif op == 4:
                _ = focus.value().rw(fact.value(), terms=[e.value()])
            elif op == 5:
                _ = focus.value().change(e.value(), unfold=[definition.value()])
            elif op == 6:
                _ = focus.value().unfold(definition.value())
            elif op == 7:
                _ = focus.value().unfold(e.value())
            elif op == 8:
                proof.change(e.value(), unfold=[definition.value()])
            else:
                proof.unfold(definition.value())
        except err:
            failure = _err(err)
            exhausted = _exhausted(err)
        d._state[].budget.remaining = 1000000
        if failure.byte_length() == 0:
            break
        assert_true(exhausted, String(what, ": exhaustion at ", allowance, ": ", failure))
        assert_equal(proof.format(), text, String(what, ": exhaustion changes nothing"))
        assert_equal(Int(rows), Int(_rows(d)), String(what, ": exhaustion leaves no row (G9)"))
        allowance += 1
    assert_true(allowance > 0, String(what, ": the operation costs work"))


def _sweep_tactic(d: Session, mut proof: _DagProof, tactic: Tactic, what: String) raises -> String:
    # Every allowance below the attempt's cost reports resource_exhausted, changing nothing; the first that suffices
    # reports the attempt's status. Below the trial's cost the allowance steps; from it on, one unit at a time.
    var text = proof.format()
    var rows = _rows(d)
    d._state[].work.remaining = UInt64(1) << 40
    var cost = proof.trial(tactic).work_spent()
    assert_true(cost > 0, String(what, ": the attempt costs work"))
    var allowance = UInt64(0)
    while True:
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = allowance
        var report = proof.by(tactic)
        d._state[].budget.remaining = 1000000
        if report.status() != "resource_exhausted":
            assert_true(allowance >= cost, String(what, ": less than the trial's cost exhausts the attempt"))
            return report.status()
        assert_true(not report.changed(), String(what, ": exhaustion changes nothing"))
        assert_equal(proof.format(), text, String(what, ": exhaustion leaves the draft"))
        assert_equal(Int(rows), Int(_rows(d)), String(what, ": exhaustion leaves no row (G9)"))
        allowance += 1 if allowance < 64 or allowance + 64 >= cost else (cost - allowance) // 2


def test_arguments_and_generic() raises:
    """Rw with type arguments and with terms, to with premises, and the unfolding of a polymorphic definition by a
    focus, by the proof and by the tactic step."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)
    var df = d.symbol("f", dag_arrow(dT, dT))
    var dg = d.symbol("g", dag_arrow(dT, dag_arrow(dT, dT)))
    var dP = d.symbol("P", dag_arrow(dT, d.prop_type()))
    var dQ = d.symbol("Q", d.prop_type())
    var dR = d.symbol("R", d.prop_type())
    var dA = d.type_var("A")
    var dop = d.bound_var("op", dag_arrow(dA, dag_arrow(dA, dA)))
    var dx = d.bound_var("x", dA)
    var dy = d.bound_var("y", dA)
    var dpcomm = d.axiom("pcomm", forall(dop, forall(dx, forall(dy, dop(dx, dy) == dop(dy, dx)))))
    var dz = d.bound_var("z", dT)
    var dfixed = d.axiom("fixed", forall(dz, implies(dP(dz), df(dz) == dz)))
    var dpa = d.axiom("pa", dP(da))
    var dB = d.type_var("B")
    var du = d.bound_var("u", dB)
    var dv = d.bound_var("v", dB)
    var dfirst = d.define("first", dag_lambda(du, dag_lambda(dv, du)))
    var dchoose = dfirst.symbol([dT])
    var dpick = dfirst.symbol([d.prop_type()])

    # Rw with type arguments, with a term, and with both and every term.
    var dtyped = dag_theorem(d, "typed", df(dg(da, db)) == df(dg(db, da)))
    _ = dtyped.lhs().at(dg(da, db)).rw(dpcomm, type_args=[dT])
    assert_equal(dtyped.format(), "typed: 1 obligation\n\n"
                                  "goal 0 [open] typed\n"
                                  "  ⊢ f(g(b, a)) = f(g(b, a))", "the goal after rw with type arguments")
    dtyped.rfl()
    assert_equal(dtyped.finish().format(), "[assuming 1 axiom] ⊢ f(g(a, b)) = f(g(b, a))\n"
                                           "  axioms: pcomm", "the theorem by rw with type arguments")
    var dtermed = dag_theorem(d, "termed", dg(da, db) == dg(db, da))
    _ = dtermed.lhs().rw(dpcomm, terms=[dg])
    assert_equal(dtermed.format(), "termed: 1 obligation\n\n"
                                   "goal 0 [open] termed\n"
                                   "  ⊢ g(b, a) = g(b, a)", "the goal after rw with a term")
    dtermed.rfl()
    assert_equal(dtermed.finish().format(), "[assuming 1 axiom] ⊢ g(a, b) = g(b, a)\n"
                                            "  axioms: pcomm", "the theorem by rw with a term")
    var dfull = dag_theorem(d, "full", dg(da, db) == dg(db, da))
    _ = dfull.lhs().rw(dpcomm, type_args=[dT], terms=[dg, da, db])
    assert_equal(dfull.format(), "full: 1 obligation\n\n"
                                 "goal 0 [open] full\n"
                                 "  ⊢ g(b, a) = g(b, a)", "the goal after rw with every argument")
    dfull.rfl()
    assert_equal(dfull.finish().format(), "[assuming 1 axiom] ⊢ g(a, b) = g(b, a)\n"
                                          "  axioms: pcomm", "the theorem by rw with every argument")
    # Arguments that do not fit: refused, nothing changed.
    var dmisfit = dag_theorem(d, "misfit", dg(da, db) == dg(db, da))
    var before = dmisfit.format()
    var refusals: List[String] = [
        "NO_MATCH: rw: conflicting type parameter A",
        "NO_MATCH: rw: conflicting term parameter x",
        "SHAPE: too many supplied inference arguments",
    ]
    for which in range(3):
        var n = String()
        var rows = _rows(d)
        try:
            if which == 0:
                _ = dmisfit.lhs().rw(dpcomm, type_args=[d.prop_type()])
            elif which == 1:
                _ = dmisfit.lhs().rw(dpcomm, terms=[dg, db])
            else:
                _ = dmisfit.lhs().rw(dpcomm, terms=[dg, da, db, da])
        except e:
            n = _err(e)
        assert_equal(n, refusals[which], String("a refused rw with arguments ", which))
        assert_equal(dmisfit.format(), before, "a refused rw with arguments changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), String("a refused rw with arguments leaves no row ", which))

    # To by a conditional theorem with its premise; without it, or with a wrong one, refused.
    var dpremised = dag_theorem(d, "premised", dg(df(da), db) == dg(da, db))
    var dpa_used = dpremised.use(dpa)
    var dwrong = dpremised.refl(da)
    before = dpremised.format()
    refusals = [
        "SHAPE: to premise 1: expected P(a); missing evidence",
        "NO_MATCH: to premise 1: expected P(a); supplied a = a",
    ]
    for which in range(2):
        var n = String()
        var rows = _rows(d)
        try:
            if which == 0:
                _ = dpremised.lhs().at(df(da)).to(da, using=dfixed)
            else:
                _ = dpremised.lhs().at(df(da)).to(da, using=dfixed, premises=[dwrong])
        except e:
            n = _err(e)
        assert_equal(n, refusals[which], String("a refused to with premises ", which))
        assert_equal(dpremised.format(), before, "a refused to with premises changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), String("a refused to with premises leaves no row ", which))
    _ = dpremised.lhs().at(df(da)).to(da, using=dfixed, premises=[dpa_used])
    assert_equal(dpremised.format(), "premised: 1 obligation\n\n"
                                     "goal 0 [open] premised\n"
                                     "  ⊢ g(a, b) = g(a, b)", "the goal after to with premises")
    dpremised.rfl()
    assert_equal(dpremised.finish().format(), "[assuming 2 axioms] ⊢ g(f(a), b) = g(a, b)\n"
                                              "  axioms: fixed, pa", "the theorem by to with premises")

    # A polymorphic definition unfolded at the type arguments its instance has: by a focus, by the proof, by a step.
    var dgeneric = dag_theorem(d, "generic", dchoose(da)(db) == da)
    var dfocus = dgeneric.lhs().unfold(dfirst)
    assert_equal(dfocus.expression().format(), "a", "the unfolded polymorphic application")
    assert_equal(dgeneric.format(), "generic: 1 obligation\n\n"
                                    "goal 0 [open] generic\n"
                                    "  ⊢ a = a", "the goal after a polymorphic unfold")
    dgeneric.rfl()
    assert_equal(dgeneric.finish().format(), "⊢ first(a)(b) = a", "the theorem by a polymorphic unfold")
    var dpartial = dag_theorem(d, "partial", dchoose(da) == dchoose(da))
    _ = dpartial.lhs().unfold(dfirst)
    assert_equal(dpartial.format(), "partial: 1 obligation\n\n"
                                    "goal 0 [open] partial\n"
                                    "  ⊢ (λv:T. a) = first(a)", "a partial polymorphic unfold")
    _ = dpartial.rhs().unfold(dfirst)
    dpartial.rfl()
    assert_equal(dpartial.finish().format(), "⊢ first(a) = first(a)", "the theorem by partial polymorphic unfolds")
    var dwhole = dag_theorem(d, "whole")
    var dq = dwhole.given("q", dQ)
    dwhole.goal(dpick(dQ)(dR))
    dwhole.unfold(dfirst)
    assert_equal(dwhole.format(), "whole: 1 obligation\n\n"
                                  "goal 0 [open] whole\n"
                                  "  q: [local] ⊢ Q\n"
                                  "  ⊢ Q", "the goal after the proof's polymorphic unfold")
    dwhole.exact(dq)
    assert_equal(dwhole.finish().format(), "⊢ Q → first(Q)(R)", "the theorem by the proof's polymorphic unfold")
    var dstepped = dag_theorem(d, "stepped", implies(dQ, dpick(dQ)(dR)))
    var dt = dstepped.tactics()
    assert_equal(_report(dstepped.by(dt.intro("h").then(dt.unfold(dfirst)).then(dt.exact("h")))),
                 "solved, changed, goals []", "a polymorphic unfold step")
    assert_equal(dstepped.finish().format(), "⊢ Q → first(Q)(R)", "the theorem by a polymorphic unfold step")
    _ = bank.committed()


def test_branches() raises:
    """To, rw, change and unfold, by focus, proof and step, in the first of two cases after the second was worked: a
    goal whose frame is not the latest one."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)
    var df = d.symbol("f", dag_arrow(dT, dT))
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dab = d.axiom("ab", da == db)
    var dvisible = d.define("Visible", dP)
    var dp = d.bound_var("p", d.prop_type())
    var dduplicate = d.define("duplicate", dag_lambda(dp, dp & dp))
    var dup = dduplicate.symbol()
    var names: List[String] = ["to", "rw", "change", "unfold", "symbol", "rw_step", "unfold_step", "change_step"]
    # The goals after each focus or proof step, in the first branch (index 0) and the second (index 1).
    var goals: List[List[String]] = [
        [
            "branch_to: 1 obligation\n\n"
            "goal 2 [open] branch_to [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  ⊢ f(b) = f(b)",
            "branch_to: 2 obligations\n\n"
            "goal 2 [open] branch_to [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  ⊢ f(a) = f(b)\n\n"
            "goal 3 [open] branch_to [right]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hq: [local] ⊢ Q\n"
            "  ⊢ f(b) = f(b)",
        ],
        [
            "branch_rw: 1 obligation\n\n"
            "goal 2 [open] branch_rw [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  ⊢ f(b) = f(b)",
            "branch_rw: 2 obligations\n\n"
            "goal 2 [open] branch_rw [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  ⊢ f(a) = f(b)\n\n"
            "goal 3 [open] branch_rw [right]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hq: [local] ⊢ Q\n"
            "  ⊢ f(b) = f(b)",
        ],
        [
            "branch_change: 1 obligation\n\n"
            "goal 2 [open] branch_change [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  ⊢ P = P",
            "branch_change: 2 obligations\n\n"
            "goal 2 [open] branch_change [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  ⊢ Visible = P\n\n"
            "goal 3 [open] branch_change [right]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hq: [local] ⊢ Q\n"
            "  ⊢ P = P",
        ],
        [
            "branch_unfold: 1 obligation\n\n"
            "goal 2 [open] branch_unfold [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  ⊢ (P ∧ P) = (P ∧ P)",
            "branch_unfold: 2 obligations\n\n"
            "goal 2 [open] branch_unfold [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  ⊢ duplicate(P) = (P ∧ P)\n\n"
            "goal 3 [open] branch_unfold [right]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hq: [local] ⊢ Q\n"
            "  ⊢ (P ∧ P) = (P ∧ P)",
        ],
        [
            "branch_symbol: 1 obligation\n\n"
            "goal 9 [open] branch_symbol [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  k0: T\n"
            "  [local] ⊢ k0 = f(a)\n"
            "  c0: [claim] [local] ⊢ k0 = f(a)\n"
            "  ⊢ f(a) = f(a)",
            "branch_symbol: 2 obligations\n\n"
            "goal 2 [open] branch_symbol [left]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hp: [local] ⊢ P\n"
            "  ⊢ f(a) = f(a)\n\n"
            "goal 6 [open] branch_symbol [right]\n"
            "  h: [local] ⊢ P ∨ Q\n"
            "  hq: [local] ⊢ Q\n"
            "  k1: T\n"
            "  [local] ⊢ k1 = f(a)\n"
            "  c1: [claim] [local] ⊢ k1 = f(a)\n"
            "  ⊢ f(a) = f(a)",
        ],
    ]
    # The claims after a symbol's unfold, in the first branch and the second.
    var claims: List[String] = [
        "branch_symbol: 2 obligations\n\n"
        "goal 8 [open] c0 [left / claim / c0]\n"
        "  h: [local] ⊢ P ∨ Q\n"
        "  hp: [local] ⊢ P\n"
        "  k0: T\n"
        "  [local] ⊢ k0 = f(a)\n"
        "  ⊢ f(a) = f(a)\n\n"
        "goal 9 [open] branch_symbol [left]\n"
        "  h: [local] ⊢ P ∨ Q\n"
        "  hp: [local] ⊢ P\n"
        "  k0: T\n"
        "  [local] ⊢ k0 = f(a)\n"
        "  c0: [claim] [local] ⊢ k0 = f(a)\n"
        "  ⊢ f(a) = f(a)",
        "branch_symbol: 3 obligations\n\n"
        "goal 2 [open] branch_symbol [left]\n"
        "  h: [local] ⊢ P ∨ Q\n"
        "  hp: [local] ⊢ P\n"
        "  ⊢ f(a) = f(a)\n\n"
        "goal 5 [open] c1 [right / claim / c1]\n"
        "  h: [local] ⊢ P ∨ Q\n"
        "  hq: [local] ⊢ Q\n"
        "  k1: T\n"
        "  [local] ⊢ k1 = f(a)\n"
        "  ⊢ f(a) = f(a)\n\n"
        "goal 6 [open] branch_symbol [right]\n"
        "  h: [local] ⊢ P ∨ Q\n"
        "  hq: [local] ⊢ Q\n"
        "  k1: T\n"
        "  [local] ⊢ k1 = f(a)\n"
        "  c1: [claim] [local] ⊢ k1 = f(a)\n"
        "  ⊢ f(a) = f(a)",
    ]
    var theorems: List[String] = [
        "[assuming 1 axiom] ⊢ P ∨ Q → f(a) = f(b)\n  axioms: ab",
        "[assuming 1 axiom] ⊢ P ∨ Q → f(a) = f(b)\n  axioms: ab",
        "⊢ P ∨ Q → Visible = P",
        "⊢ P ∨ Q → duplicate(P) = (P ∧ P)",
        "⊢ P ∨ Q → f(a) = f(a)",
        "[assuming 1 axiom] ⊢ P ∨ Q → a = b\n  axioms: ab",
        "⊢ P ∨ Q → P → duplicate(P)",
        "⊢ P ∨ Q → Visible = P",
    ]
    for which in range(len(names)):
        var dbody = df(da) == df(db)
        if which == 2 or which == 7:
            dbody = dvisible.symbol() == dP
        elif which == 3:
            dbody = dup(dP) == (dP & dP)
        elif which == 4:
            dbody = df(da) == df(da)
        elif which == 5:
            dbody = da == db
        elif which == 6:
            dbody = implies(dP, dup(dP))
        var new = dag_theorem(d, String("branch_", names[which]), implies(dP | dQ, dbody))
        var dh = new.intro("h")
        var dbranches = new.cases(dh, "hp", "hq")
        var what = String("in the first branch: ", names[which])
        # The second branch first, by the same kind of step.
        for index in [1, 0]:
            if which == 0:
                _ = dbranches[index].lhs().at(da).to(db, using=dab)
            elif which == 1:
                _ = dbranches[index].lhs().at(da).rw(dab)
            elif which == 2:
                if index == 1:
                    dbranches[index].change(dP == dP, unfold=[dvisible])
                else:
                    _ = dbranches[index].lhs().change(dP, unfold=[dvisible])
            elif which == 3:
                _ = dbranches[index].lhs().unfold(dduplicate)
            elif which == 4:
                var dk = dbranches[index].define(String("k", index), df(da))
                var dclaim = dbranches[index].have(String("c", index), dk == df(da))
                _ = dclaim.lhs().unfold(dk)
                assert_equal(new.format(), claims[index], String(what, ": the claim after a symbol's unfold"))
                dclaim.rfl()
            else:
                var dt = dbranches[index].tactics()
                var report: String
                if which == 5:
                    report = _report(dbranches[index].by(dt.rw(dab).then(dt.rfl())))
                elif which == 6:
                    report = _report(dbranches[index].by(
                        dt.intro("x").then(dt.unfold(dduplicate)).then(dt.split()).then(dt.assumption())))
                else:
                    report = _report(dbranches[index].by(dt.change(dP == dP, unfold=[dvisible]).then(dt.rfl())))
                # The second branch's step leaves the first branch open; the first branch's closes the theorem.
                assert_equal(report, "progress, changed, goals []" if index == 1 else "solved, changed, goals []",
                             String(what, ": the step"))
                continue
            assert_equal(new.format(), goals[which][index], String(what, ": the goals after the branch's step ", index))
            dbranches[index].rfl()
        assert_equal(new.finish().format(), theorems[which], String(what, ": the theorem"))
    _ = bank.committed()


def test_limits() raises:
    """At every allowance below its cost each rewriting operation and step is refused as exhaustion, changing neither
    the draft nor the session's rows (G9); at its cost it succeeds."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)
    var df = d.symbol("f", dag_arrow(dT, dT))
    var dg = d.symbol("g", dag_arrow(dT, dag_arrow(dT, dT)))
    var dP = d.symbol("P", d.prop_type())
    var dR = d.symbol("R", dag_arrow(dT, d.prop_type()))
    var dab = d.axiom("ab", da == db)
    var dA = d.type_var("A")
    var dop = d.bound_var("op", dag_arrow(dA, dag_arrow(dA, dA)))
    var dx = d.bound_var("x", dA)
    var dy = d.bound_var("y", dA)
    var dpcomm = d.axiom("pcomm", forall(dop, forall(dx, forall(dy, dop(dx, dy) == dop(dy, dx)))))
    var dz = d.bound_var("z", dT)
    var dfixed = d.axiom("fixed", forall(dz, implies(dR(dz), df(dz) == dz)))
    var dra = d.axiom("ra", dR(da))
    var dvisible = d.define("Visible", dP)
    var dp = d.bound_var("p", d.prop_type())
    var dduplicate = d.define("duplicate", dag_lambda(dp, dp & dp))
    var dup = dduplicate.symbol()
    var dB = d.type_var("B")
    var du = d.bound_var("u", dB)
    var dv = d.bound_var("v", dB)
    var dfirst = d.define("first", dag_lambda(du, dag_lambda(dv, du)))
    var dchoose = dfirst.symbol([dT])

    var to = dag_theorem(d, "lim_to", df(da) == df(db))
    _sweep_focus(d, to, to.lhs().at(da), 0, "to", e=db, fact=dab)
    var premised = dag_theorem(d, "lim_premised", df(da) == da)
    var ra = premised.use(dra)
    _sweep_focus(d, premised, premised.lhs(), 1, "to with premises", e=da, fact=dfixed, step=ra)
    var rw = dag_theorem(d, "lim_rw", df(da) == df(db))
    _sweep_focus(d, rw, rw.lhs().at(da), 2, "rw", fact=dab)
    var typed = dag_theorem(d, "lim_typed", dg(da, db) == dg(db, da))
    _sweep_focus(d, typed, typed.lhs(), 3, "rw with type arguments", fact=dpcomm, kind=dT)
    var termed = dag_theorem(d, "lim_termed", dg(da, db) == dg(db, da))
    _sweep_focus(d, termed, termed.lhs(), 4, "rw with a term", e=dg, fact=dpcomm)
    var change = dag_theorem(d, "lim_change", dvisible.symbol() == dP)
    _sweep_focus(d, change, change.lhs(), 5, "change", e=dP, definition=dvisible)
    var unfold = dag_theorem(d, "lim_unfold", dup(dP) == (dP & dP))
    _sweep_focus(d, unfold, unfold.lhs(), 6, "unfold", definition=dduplicate)
    var generic = dag_theorem(d, "lim_generic", dchoose(da)(db) == da)
    _sweep_focus(d, generic, generic.lhs(), 6, "a polymorphic unfold", definition=dfirst)
    var symbol = dag_theorem(d, "lim_symbol", implies(dP, df(da) == df(da)))
    _ = symbol.intro("hp")
    var k = symbol.define("k", df(da))
    var claim = symbol.have("c", k == df(da))
    _sweep_focus(d, claim, claim.lhs(), 7, "a symbol's unfold", e=k)
    var proof_change = dag_theorem(d, "lim_proof_change", dvisible.symbol() == dP)
    _sweep_focus(d, proof_change, None, 8, "the proof's change", e=dP == dP, definition=dvisible)
    var proof_unfold = dag_theorem(d, "lim_proof_unfold", implies(dP, dup(dP)))
    _ = proof_unfold.intro("h")
    _sweep_focus(d, proof_unfold, None, 9, "the proof's unfold", definition=dduplicate)

    var steps = dag_theorem(d, "lim_rw_step", da == db)
    var t = steps.tactics()
    assert_equal(_sweep_tactic(d, steps, t.rw(dab).then(t.rfl()), "the rw step"), "solved", "the rw step's status")
    var change_step = dag_theorem(d, "lim_change_step", dvisible.symbol() == dP)
    t = change_step.tactics()
    assert_equal(_sweep_tactic(d, change_step, t.change(dP == dP, unfold=[dvisible]), "the change step"), "progress",
                 "the change step's status")
    var unfold_step = dag_theorem(d, "lim_unfold_step", implies(dP, dup(dP)))
    t = unfold_step.tactics()
    assert_equal(_sweep_tactic(d, unfold_step, t.intro("h").then(t.unfold(dduplicate)), "the unfold step"),
                 "progress", "the unfold step's status")
    _ = bank.committed()


def test_stale_tactic() raises:
    """A change or unfold step whose stored expression a checkout dropped is refused as a stale handle (G6), never
    compared as a truncated row; nothing changes."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var proof = dag_theorem(d, "stale")
    var dt = proof.tactics()
    var snapshot = d.snapshot()
    # Made after the snapshot: the checkout drops their nodes, and the goal made again may reuse the first one's.
    var target = dQ == dP
    var symbol = dP & dQ
    var tactics: List[Tactic] = [dt.change(target), dt.unfold(symbol), dt.change(target).then(dt.rfl())]
    d.checkout(snapshot)
    proof.goal(dQ == dP)
    var text = proof.format()
    for i in range(len(tactics)):
        var rows = _rows(d)
        var failure: String
        try:
            failure = String("reported ", proof.by(tactics[i]).status())
        except e:
            failure = _err(e)
        assert_true(failure.startswith("KERNEL: stale handle (G6)"), String("a stale step ", i, ": ", failure))
        assert_equal(proof.format(), text, "a stale step changes nothing")
        assert_equal(Int(rows), Int(_rows(d)), String("a stale step leaves no row ", i))
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_focus_to_and_rw()
    test_change_and_unfold()
    test_tactics()
    test_arguments_and_generic()
    test_branches()
    test_limits()
    test_stale_tactic()
    print("test_dag_proof_rewrite: ok")


def main() raises:
    run()
