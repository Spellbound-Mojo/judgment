"""Forks, stop requests, work accounting and checkpoints of a proof over the bank session: `fork`, `fork_cost`,
`work_remaining`, `spend`, `checkpoint` and `restore`, with the statuses, goal paths, printed drafts and refusals they
give on fixed scripts.

A fork copies the draft into a fork of its session: the same goal selected, the same goal paths and revision tokens, so
a candidate made from the parent's goal data runs there, and nothing the fork does reaches the parent. A stop request
makes the fork's next tactic step fail as exhaustion does: the attempt reports `resource_exhausted` and changes nothing
(G9). A candidate run on a fork pays its selection, compilation and attempt from the fork's allowance, as the search's
cap needs. Forking charges `fork_cost` (which counts the draft's handles, read to refuse a stale one) at once or
nothing, also when the session's fork refuses after its check, and refuses a draft holding a stale handle; `spend`
refuses an over-spend charging nothing. A checkpoint restores the draft's logical state, never refunding work, refusing
another proof's or session's checkpoint, one taken in a transaction that has closed, one below a later return and a
merged fork's; a checkpoint or restore the allowance cannot pay for charges nothing.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import (
    Candidate, ExprData, LibError, LibErrorKind, Session, StopSignal, TacticData, TacticReport, forall, implies,
)
from judgment_shell._ws_state import _DagState
from judgment_shell._ws_handles import dag_arrow, dag_exists, forall, implies
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import _DagProof, dag_theorem
from judgment_shell._dag_proof_tactics import TacticReport, _draft_handles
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


def _session(state: ArcPointer[_DagState]) -> Session:
    return Session(_state=state)


def test_fork() raises:
    """A fork runs the parent's candidate, shares nothing with it, charges fork_cost at once or nothing."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dproof = dag_theorem(d, "p_imp_p")
    _ = dproof.given("p", dP)
    dproof.goal(dP)
    # The fork's charge is fork_cost, taken at once.
    var dbefore = dproof.work_remaining()
    assert_equal(dbefore, d.work_remaining(), "a draft reads its session's allowance")
    var dcost = dproof.fork_cost()
    var dfork = dproof.fork(10000)
    assert_equal(dbefore - dproof.work_remaining(), dcost, "the fork charges fork_cost")
    # The session fork's engine adopts the parent's declarations on the fork's allowance.
    assert_true(dfork.work_remaining() > 0 and dfork.work_remaining() <= 10000, "the fork's own allowance")
    # The same goal, path and revision token.
    var dgoal = dproof.current_goal().data()
    var dforked = dfork.current_goal().data()
    assert_true(dgoal.path() == dforked.path(), "the fork's goal path")
    assert_equal(dgoal.revision(), dforked.revision(), "the fork's revision token")
    assert_equal(dfork.format(), "p_imp_p: 1 obligation\n\ngoal 0 [open] p_imp_p\n  p: [local] ⊢ P\n  ⊢ P",
                 "the forked draft")
    var dtext = dproof.format()
    var rows = _rows(d)
    assert_equal(_report(dfork.by(Candidate(dgoal.path(), dgoal.revision(), TacticData.exact("p")))),
                 "solved, changed, goals []", "the parent's candidate in the fork")
    assert_equal(dproof.format(), dtext, "the parent's draft is unchanged")
    assert_equal(Int(rows), Int(_rows(d)), "the fork's rows stay in the fork")
    var dtheorem = dfork.finish().format()
    assert_equal(dtheorem, "⊢ P → P", "the fork's theorem")
    # The parent proves the same statement after its fork did.
    assert_equal(_report(dproof.by(Candidate(dgoal.path(), dgoal.revision(), TacticData.exact("p")))),
                 "solved, changed, goals []", "the same candidate in the parent")
    assert_equal(dproof.finish().format(), dtheorem, "the parent's theorem")

    # A forked handle of a claim keeps its premise; evidence of one side is foreign to the other.
    var dQ = d.symbol("Q", d.prop_type())
    var dtwo = dag_theorem(d, "two", implies(dP, dP & (dQ == dQ)))
    var dhp = dtwo.intro("hp")
    var dclaim = dtwo.have("c", dQ == dQ)
    var dfclaim = dclaim.fork(10000)
    assert_equal(dclaim.fact().format(), "c: [local] ⊢ Q = Q", "the claim's premise")
    assert_equal(dfclaim.fact().format(), dclaim.fact().format(), "the forked handle's premise")
    assert_equal(dfclaim.format(),
                 "two: 2 obligations\n\ngoal 2 [open] c [claim / c]\n  hp: [local] ⊢ P\n  ⊢ Q = Q\n\n"
                 "goal 3 [open] two\n  hp: [local] ⊢ P\n  c: [claim] [local] ⊢ Q = Q\n  ⊢ P ∧ Q = Q",
                 "the forked claim's goal")
    var n = String()
    try:
        dfclaim.exact(dhp)
    except e:
        n = _err(e)
    assert_equal(n, "WRONG_KERNEL: objects belong to different sessions", "the parent's evidence in the fork")
    dfclaim.rfl()
    assert_equal(dfclaim.format(),
                 "two: 1 obligation\n\ngoal 3 [open] two\n  hp: [local] ⊢ P\n  c: [claim] [local] ⊢ Q = Q\n"
                 "  ⊢ P ∧ Q = Q", "the fork after its claim")

    # Refusals before any change: a transaction open, an allowance that cannot pay.
    var dtx = d.transaction()
    n = String()
    try:
        _ = dtwo.fork(10000)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: close or discard the session's transactions before forking",
                 "a fork with a transaction open")
    dtx.discard()
    var new_cost = dtwo.fork_cost()
    var dtext2 = dtwo.format()
    rows = _rows(d)
    d._state[].budget.remaining = new_cost - 1
    n = String()
    try:
        _ = dtwo.fork(10000)
    except e:
        n = _err(e)
    assert_equal(String(n.split(":")[0]), "LIMIT", "a fork the allowance cannot pay for")
    assert_true(n.startswith("LIMIT: budget exhausted: needs "), "the message's form")
    assert_equal(d._state[].budget.remaining, new_cost - 1, "the refusal charges nothing")
    d._state[].budget.remaining = 1000000
    assert_equal(dtwo.format(), dtext2, "the refused fork leaves the draft")
    assert_equal(Int(rows), Int(_rows(d)), "the refused fork leaves no row (G9)")
    _ = bank.committed()


def test_fork_atomic() raises:
    """A fork the session's fork refuses, or of a draft holding a stale handle, charges nothing."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dproof = dag_theorem(d, "atomic", implies(dP, dP & (dQ == dQ)))
    # The fork's engine adopts the parent's declarations on its own allowance: none refuses after the parent paid.
    # A first fork pays for the rows the draft made, so the next ones charge fork_cost alone.
    _ = dproof.fork(100000)
    var text = dproof.format()
    var rows = _rows(d)
    var before = d.work_remaining()
    var cost = dproof.fork_cost()
    assert_true(cost <= before, "the parent can pay")
    var refused = String()
    try:
        _ = dproof.fork(0)
    except e:
        refused = _err(e)
    assert_true(refused.startswith("LIMIT: "), String("the fork's adoption refuses: ", refused))
    assert_equal(d.work_remaining(), before, "a refused session fork charges nothing")
    assert_equal(dproof.format(), text, "the refused fork leaves the draft")
    assert_equal(Int(rows), Int(_rows(d)), "the refused fork leaves no row (G9)")
    before = d.work_remaining()  # formatting charges
    var copy = dproof.fork(100000)
    assert_equal(before - d.work_remaining(), cost, "a fork after a refused one charges fork_cost")
    assert_equal(copy.format(), text, "the fork after a refused one")
    # An allowance smaller than the draft's handles stops the check before its end: LIMIT, nothing charged.
    var handles = _draft_handles(dproof._state, None, False)
    assert_true(handles > 1 and cost > handles, "fork_cost counts the draft's handles")
    rows = _rows(d)
    d._state[].budget.remaining = handles - 1
    refused = String()
    try:
        _ = dproof.fork(100000)
    except e:
        refused = _err(e)
    assert_true(refused.startswith("LIMIT: budget exhausted"), String("the capped check refuses: ", refused))
    assert_equal(d.work_remaining(), handles - 1, "the capped check charges nothing")
    d._state[].budget.remaining = 1000000
    assert_equal(dproof.format(), text, "the capped check leaves the draft")
    assert_equal(Int(rows), Int(_rows(d)), "the capped check leaves no row (G9)")
    # A draft whose goals a checkout dropped holds stale handles: its fork is refused before any charge.
    var snapshot = d.snapshot()
    _ = dproof.intro("h")
    d.checkout(snapshot)
    var goals = len(dproof._state[].goals)
    rows = _rows(d)
    before = d.work_remaining()
    refused = String()
    try:
        _ = dproof.fork(100000)
    except e:
        refused = _err(e)
    assert_equal(refused,
                 "KERNEL: stale handle (G6): the draft holds a handle whose row was truncated or is not verified",
                 "a fork of a draft holding a stale handle")
    assert_equal(d.work_remaining(), before, "the stale refusal charges nothing")
    assert_equal(len(dproof._state[].goals), goals, "the stale refusal leaves the draft")
    assert_equal(Int(rows), Int(_rows(d)), "the stale refusal leaves no row (G9)")
    _ = bank.committed()


def test_fork_variables_and_merge() raises:
    """A fork works under the parent's variables and a bound goal; its session merges back into the parent's."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var dR = d.symbol("R", dag_arrow(dT, d.prop_type()))
    var dx = d.bound_var("x", dT)
    var dy = d.bound_var("y", dT)
    var dproof = dag_theorem(d, "after", forall(dx, implies(dR(dx), dag_exists(dy, dR(dy)))))
    _ = dproof.intro_var("a")
    _ = dproof.intro("ra")
    var dgoal = dproof.current_goal().data()
    var dfork = dproof.fork(100000)
    assert_equal(dfork.format(),
                 "after: 1 obligation\n\ngoal 2 [open] after\n  a: T\n  ra: [local] ⊢ R(a)\n  ⊢ ∃y:T. R(y)",
                 "the forked draft under the parent's variables")
    var program = TacticData.witness(ExprData.name("a")).then(TacticData.exact("ra"))
    assert_equal(_report(dfork.by(Candidate(dgoal.path(), dgoal.revision(), program))), "solved, changed, goals []",
                 "the witness in the fork")
    var theorem = dfork.finish().format()
    assert_equal(theorem, "⊢ ∀x:T. R(x) → (∃y:T. R(y))", "the fork's theorem")
    # The parent never sees the fork's theorem until the fork's session merges back.
    var unseen = False
    try:
        _ = d.fact("after")
    except e:
        unseen = True
    assert_true(unseen, "the parent does not see the fork's theorem")
    d.merge(_session(dfork._state[].session))
    assert_equal(d.fact("after").format(), theorem, "the merged theorem")
    _ = bank.committed()


def test_stop() raises:
    """A requested stop makes the fork's next tactic step fail as exhaustion: resource_exhausted, nothing changed."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dproof = dag_theorem(d, "stopped", implies(dP, dP & (dQ == dQ)))
    var dstop = StopSignal()
    var dfork = dproof.fork(100000, dstop)
    var dt = dfork.tactics()
    # Unrequested, the signal changes nothing.
    assert_equal(_report(dfork.by(dt.intro("h"))), "progress, changed, goals [/]", "a step before the request")
    assert_equal(dfork.format(), "stopped: 1 obligation\n\ngoal 1 [open] stopped\n  h: [local] ⊢ P\n  ⊢ P ∧ Q = Q",
                 "the fork after its first step")
    var fsession = _session(dfork._state[].session)
    var dtactic = dt.split().then(dt.assumption()).then(dt.rfl())
    var text = dfork.format()
    var rows = _rows(fsession)
    var remaining = dfork.work_remaining()
    dstop.request()
    var dreport = dfork.by(dtactic)
    assert_equal(remaining - dfork.work_remaining(), dreport.work_spent(), "the stopped attempt reports its work")
    assert_equal(_report(dreport), "resource_exhausted, unchanged, goals []", "a stopped attempt")
    assert_equal(dreport.status(), "resource_exhausted", "the stop reports exhaustion")
    assert_equal(dfork.format(), text, "the stopped attempt changes nothing")
    assert_equal(Int(rows), Int(_rows(fsession)), "the stopped attempt leaves no row (G9)")
    # A trial and a candidate stop alike; another copy of the signal reads the same request.
    assert_equal(_report(dfork.trial(dt.split())), "resource_exhausted, unchanged, goals []", "a stopped trial")
    var dgoal = dfork.current_goal().data()
    assert_equal(_report(dfork.by(Candidate(dgoal.path(), dgoal.revision(), TacticData.split()))),
                 "resource_exhausted, unchanged, goals []", "a stopped candidate")
    assert_equal(dfork.format(), text, "the stopped fork is unchanged")
    # Rule steps outside tactics, the parent, and a fork of the stopped fork do not read the signal.
    _ = dproof.intro("h")
    var dpt = dproof.tactics()
    assert_equal(_report(dproof.by(dpt.split().then(dpt.assumption().or_else(dpt.rfl())))), "solved, changed, goals []",
                 "the parent ignores the fork's stop")
    assert_equal(dproof.finish().format(), "⊢ P → P ∧ Q = Q", "the parent's theorem")
    var dagain = dfork.fork(100000)
    var dat = dagain.tactics()
    assert_equal(_report(dagain.by(dat.split().then(dat.assumption().or_else(dat.rfl())))), "solved, changed, goals []",
                 "a fork of the stopped fork")
    assert_equal(dagain.finish().format(), "⊢ P → P ∧ Q = Q", "the second fork's theorem")
    var dparts = dfork.split()
    dparts[0].assumption()
    assert_equal(dfork.format(), "stopped: 1 obligation\n\ngoal 3 [open] stopped [right]\n  h: [local] ⊢ P\n  ⊢ Q = Q",
                 "rule steps in the stopped fork")
    _ = bank.committed()


def _kind_of_run(mut fork: _DagProof, candidate: Candidate) -> String:
    # A candidate's run on a fork as the search reads it: its status, or exhaustion outside the attempt.
    try:
        return fork.by(candidate).status()
    except e:
        return String(e.kind)


def test_candidate_cap() raises:
    """A candidate on a fork pays selection, compilation and the attempt from the fork's allowance, as the search's."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dproof = dag_theorem(d, "capped")
    _ = dproof.given("p", dP)
    dproof.goal(dP)
    var dgoal = dproof.current_goal().data()
    var program = TacticData.split().or_else(TacticData.exact("p"))
    var dcandidate = Candidate(dgoal.path(), dgoal.revision(), program)
    # The whole run is the fork's: the parent's allowance does not move, and the fork's falls by all of it.
    var fork = dproof.fork(100000)
    var parent = dproof.work_remaining()
    var allowance = fork.work_remaining()
    var report = fork.by(dcandidate)
    assert_equal(report.status(), "solved", "the candidate solves")
    assert_equal(dproof.work_remaining(), parent, "the parent pays nothing for the fork's run")
    var whole = allowance - fork.work_remaining()
    assert_true(whole > report.work_spent(), "selection and compilation are paid beside the attempt")
    # Compiling alone is paid from the fork's allowance too.
    var other = dproof.fork(100000)
    parent = dproof.work_remaining()
    var before = other.work_remaining()
    _ = other.compile(program)
    assert_true(other.work_remaining() < before, "compile charges the fork")
    assert_equal(dproof.work_remaining(), parent, "the parent pays nothing for the fork's compile")
    # An allowance that the attempt's preparation exhausts: the run fails with LIMIT before the attempt.
    var small = dproof.fork(1000000)
    small.spend(small.work_remaining() - 1)
    assert_equal(_kind_of_run(small, dcandidate), "LIMIT", "exhaustion before the attempt")
    # An allowance exactly the whole run's solves; one unit less does not.
    var exact = dproof.fork(1000000)
    exact.spend(exact.work_remaining() - whole)
    assert_equal(_kind_of_run(exact, dcandidate), "solved", "the whole run's allowance suffices")
    var short = dproof.fork(1000000)
    short.spend(short.work_remaining() - (whole - 1))
    var outcome = _kind_of_run(short, dcandidate)
    assert_true(outcome == "resource_exhausted" or outcome == "LIMIT", "one unit less does not solve")
    _ = bank.committed()


def test_work() raises:
    """The session's allowance: work_remaining reads it; spend charges it, refusing an over-spend charging nothing."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dproof = dag_theorem(d, "spent", dP == dP)
    d._state[].budget.remaining = 500
    assert_equal(dproof.work_remaining(), 500, "the draft reads the allowance")
    assert_equal(d.work_remaining(), 500, "the session's allowance")
    dproof.spend(120)
    assert_equal(dproof.work_remaining(), 380, "spend charges the session")
    assert_equal(d.work_remaining(), 380, "spend charges the amount")
    d.spend(80)
    assert_equal(d.work_remaining(), 300, "the session's spend")
    var n = String()
    try:
        dproof.spend(301)
    except e:
        n = _err(e)
    assert_equal(n, "LIMIT: budget exhausted: needs 301, has 300", "an over-spend")
    n = String()
    try:
        d.spend(UInt64.MAX)
    except e:
        n = _err(e)
    assert_equal(n, "LIMIT: budget exhausted: needs 18446744073709551615, has 300", "the session's over-spend")
    assert_equal(dproof.work_remaining(), 300, "an over-spend charges nothing")
    assert_equal(d.work_remaining(), 300, "nothing charged")
    dproof.spend(300)
    assert_equal(dproof.work_remaining(), 0, "the whole allowance")
    assert_true(dproof.fork_cost() > d.fork_cost(), "the draft's copy costs more than the session's")
    _ = bank.committed()


def test_checkpoints() raises:
    """Checkpoints restore the draft without identity reuse or refunds, and refuse another or an expired one."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dproof = dag_theorem(d, "restored", dP == dP)
    var dsaved = dproof.checkpoint()
    var text = dproof.format()
    var dfocus = dproof.lhs()
    var dx = dproof.define("x", dP)
    var dsnapshot = dproof.obligations()[0]
    var dclaim = dproof.have("temporary", dP == dP)
    assert_equal(dproof.format(),
                 "restored: 2 obligations\n\ngoal 2 [open] temporary [claim / temporary]\n  x: Prop\n"
                 "  [local] ⊢ x = P\n  ⊢ P = P\n\ngoal 3 [open] restored\n  x: Prop\n  [local] ⊢ x = P\n"
                 "  temporary: [claim] [local] ⊢ P = P\n  ⊢ P = P", "the draft before the restore")
    var used = d.work_remaining()
    dproof.restore(dsaved)
    assert_true(d.work_remaining() < used, "restoration charges work rather than refunding it")
    assert_equal(dproof.format(), "restored: 1 obligation\n\ngoal 0 [open] restored\n  ⊢ P = P", "the restored draft")
    assert_equal(dproof.format(), text, "the checkpoint's draft")
    assert_true(dproof._goal == 0 and len(dproof.obligations()) == 1 and len(dproof._state[].definitions) == 0,
                "restoration removes definition and claim contexts")
    var n = String()
    try:
        _ = dfocus.expression()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: stale focus: select the occurrence again", "restoration invalidates preexisting foci")
    n = String()
    try:
        dclaim.rfl()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: goal is not active", "discarded claim handles cannot select another goal")
    n = String()
    try:
        _ = dproof.select(dsnapshot)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: goal was solved or replaced; inspect the remaining obligations",
                 "discarded goal snapshots cannot select a live goal")
    n = String()
    try:
        _ = dproof.define("escaped", dx)
    except e:
        n = _err(e)
    assert_true(n.byte_length() > 0, "locals made after the checkpoint cannot escape")
    _ = dproof.define("x", dP)
    assert_true(dproof._goal > dsnapshot.id(), "new goals never reuse discarded identities")
    assert_equal(dproof.format(),
                 "restored: 1 obligation\n\ngoal 4 [open] restored\n  x: Prop\n  [local] ⊢ x = P\n  ⊢ P = P",
                 "the draft after the restore")
    dproof.rfl()
    assert_equal(dproof.finish().format(), "⊢ P = P", "discarded open goals do not block completion")

    var danother = dag_theorem(d, "another", dP == dP)
    n = String()
    try:
        danother.restore(dsaved)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: checkpoint belongs to another or finished proof",
                 "a checkpoint cannot restore a different proof")
    n = String()
    try:
        dproof.restore(dsaved)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: checkpoint belongs to another or finished proof",
                 "restoration cannot undo theorem publication")
    n = String()
    try:
        _ = dproof.checkpoint()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: checkpoints require an unfinished declared proof", "a finished proof has no checkpoint")
    var dheader = dag_theorem(d, "header")
    n = String()
    try:
        _ = dheader.checkpoint()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: checkpoints require an unfinished declared proof", "an open header has no checkpoint")

    for phase in range(2):
        var name = "discarded_checkpoint" if phase == 0 else "retired_checkpoint"
        var ddraft = dag_theorem(d, name, dP == dP)
        var dlive = ddraft.checkpoint()
        var dscope = d.transaction()
        var dexpired = ddraft.checkpoint()
        if phase == 0:
            dscope.discard()
        else:
            _ = dscope.commit()
        var dtext = ddraft.format()
        n = String()
        try:
            ddraft.restore(dexpired)
        except e:
            n = _err(e)
        assert_equal(n, "SHAPE: expression belongs to a closed transaction; use its retained replacement",
                     "checkpoints created inside a closed transaction cannot be restored")
        assert_equal(ddraft.format(), dtext, "a refused restore changes nothing")
        ddraft.restore(dlive)
        ddraft.rfl()
        assert_equal(ddraft.finish().format(), "⊢ P = P", "an ancestor checkpoint stays usable")

    # Another session's checkpoint: the fork's draft refuses its parent's.
    var dforked = dag_theorem(d, "forked", dP == dP)
    var dmark = dforked.checkpoint()
    var dcopy = dforked.fork(100000)
    n = String()
    try:
        dcopy.restore(dmark)
    except e:
        n = _err(e)
    assert_equal(n, "WRONG_KERNEL: objects belong to different sessions", "a checkpoint of another session")
    # Checkpoint, fork, restore: the search's pattern; the fork's own checkpoint restores in the fork.
    var dcmark = dcopy.checkpoint()
    dcopy.rfl()
    dcopy.restore(dcmark)
    assert_equal(dcopy.format(), "forked: 1 obligation\n\ngoal 0 [open] forked\n  ⊢ P = P", "the fork's restored draft")
    dforked.rfl()
    dforked.restore(dmark)
    assert_equal(dforked.format(), "forked: 1 obligation\n\ngoal 0 [open] forked\n  ⊢ P = P",
                 "the parent's restored draft")
    dforked.rfl()
    assert_equal(dforked.finish().format(), "⊢ P = P", "the parent's theorem after the restore")
    _ = bank.committed()


def test_checkpoint_limits() raises:
    """Checkpoint and restore refuse insufficient work without charging or changing anything; proof-owned syntax
    names/tips restore with the draft, while a merged fork's draft refuses both operations."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dproof = dag_theorem(d, "limited", dP == dP)
    _ = dproof.bound_var("existing", d.prop_type())
    var text = dproof.format()
    var rows = _rows(d)
    d._state[].budget.remaining = 0
    var n = String()
    try:
        _ = dproof.checkpoint()
    except e:
        n = _err(e)
    assert_equal(String(n.split(":")[0]), "LIMIT", "a checkpoint the allowance cannot pay for")
    assert_true(n.startswith("LIMIT: "), "a checkpoint's exhaustion")
    assert_equal(d.work_remaining(), 0, "a refused checkpoint charges nothing")
    d._state[].budget.remaining = 1000000
    assert_equal(dproof.format(), text, "a refused checkpoint leaves the draft")
    assert_equal(Int(rows), Int(_rows(d)), "a refused checkpoint leaves no row (G9)")
    var dsaved = dproof.checkpoint()
    # Proof-owned syntax reservations made since the checkpoint go back.
    _ = dproof.bound_var("y", d.prop_type())
    _ = dproof.have("later", dP == dP)
    text = dproof.format()
    rows = _rows(d)
    # Every allowance below the restore's cost is refused, charging nothing and changing nothing.
    var refusals = 0
    var budget = UInt64(0)
    while True:
        d._state[].budget.remaining = budget
        n = String()
        try:
            dproof.restore(dsaved)
        except e:
            n = _err(e)
        var left = d.work_remaining()
        d._state[].budget.remaining = 1000000
        if n.byte_length() == 0:
            break
        refusals += 1
        assert_true(n.startswith("LIMIT: "), String("a restore's exhaustion: ", n))
        assert_equal(left, budget, "a refused restore charges nothing")
        assert_equal(dproof.format(), text, "a refused restore leaves the draft")
        assert_equal(Int(rows), Int(_rows(d)), "a refused restore leaves no row (G9)")
        budget += 1
    assert_true(refusals > 1, "the restore costs more than one unit")
    assert_equal(dproof.format(), "limited: 1 obligation\n\ngoal 0 [open] limited\n  ⊢ P = P", "the restored draft")
    var ddefined = dproof.define("y", dP)
    assert_equal(ddefined.format(), "y", "restore releases the later proof-owned syntax name")
    assert_equal(dproof.format(),
                 "limited: 1 obligation\n\ngoal 3 [open] limited\n  y: Prop\n  [local] ⊢ y = P\n  ⊢ P = P",
                 "the restored draft accepts the local definition")
    # A merged fork's draft: its session is closed.
    var dfork = dproof.fork(100000)
    var dmark = dfork.checkpoint()
    d.merge(_session(dfork._state[].session))
    for phase in range(2):
        n = String()
        try:
            if phase == 0:
                _ = dfork.checkpoint()
            else:
                dfork.restore(dmark)
        except e:
            n = _err(e)
        assert_equal(n, "SHAPE: this session is closed: a fork merged into its parent, or sealed",
                     "a merged fork's draft refuses checkpoints")
    _ = bank.committed()


def test_checkpoint_below_a_return() raises:
    """A checkpoint that a later return of the session went below is refused."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dproof = dag_theorem(d, "below", implies(dP, dP & (dQ == dQ)))
    var snapshot = d.snapshot()
    _ = dproof.intro("h")
    var dmark = dproof.checkpoint()
    d.checkout(snapshot)
    var refused = String()
    try:
        dproof.restore(dmark)
    except e:
        refused = _err(e)
    assert_equal(refused, "KERNEL: stale checkpoint (G6): a later return went below it",
                 "a checkpoint below a later checkout")
    _ = bank.committed()


def main() raises:
    test_fork()
    test_fork_atomic()
    test_fork_variables_and_merge()
    test_stop()
    test_candidate_cap()
    test_work()
    test_checkpoints()
    test_checkpoint_limits()
    test_checkpoint_below_a_return()
    print("test_dag_proof_fork: ok")
