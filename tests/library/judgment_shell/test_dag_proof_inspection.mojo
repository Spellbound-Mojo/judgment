"""Retained proof inspection and deferral contracts over a session, compared with the old authoring API.

Goal snapshots retain their context and header order (including unused types); resolve constructs expressions but
no evidence. Deferred work blocks completion and later tactic steps, survives fork/checkpoint, and resumes with a
fresh revision. Refusals and every below-cost allowance preserve the draft and session rows (G9, LG6).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import Candidate, ExprData, LibError, LibErrorKind, Session, TacticData, TypeData, arrow, exists, forall, implies
from judgment_shell._ws_handles import dag_arrow, dag_exists, forall, implies
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_proof, dag_theorem
from judgment_shell._dag_proof_rules import _exhausted


def _bank(mut bank: DagBank, mut writer: ArcPointer[DagWriter]) raises:
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(writer[], budget)
    var view = writer[].view()
    var top = view.top()
    var scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var theory = check_theory(view, view.theory_mark(), top, Budget(UInt64.MAX), scratch)
    _ = bank.submit(theory^.take())
    var checked = bank.check_view()
    var scratch2 = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(checked), Chunk(0, top), Budget(UInt64.MAX), scratch2)
    _ = bank.submit(rows_verdict(checked, verdict))


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _err(e: LibError) -> String:
    return String(e.kind, ": ", e.message)


def test_goal_getters() raises:
    """Snapshot accessors retain target, ordered actual locals/premises and all rigid header parameters."""
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var old = s.theorem("inspected")
    var new = dag_theorem(d, "inspected")
    var B = old.type_var("B")
    var A = old.type_var("A")
    var C = old.type_var("C")
    var dB = new.type_var("B")
    var dA = new.type_var("A")
    var dC = new.type_var("C")
    var x = old.bound_var("x", A)
    var y = old.bound_var("y", B)
    var dx = d.bound_var("x", dA)
    var dy = d.bound_var("y", dB)
    _ = old.given("given_p", P)
    _ = new.given("given_p", dP)
    old.goal(forall(x, forall(y, implies(P, implies(Q, P & Q)))))
    new.goal(forall(dx, forall(dy, implies(dP, implies(dQ, dP & dQ)))))
    _ = old.intro_var("x")
    _ = old.intro_var("y")
    _ = new.intro_var("x")
    _ = new.intro_var("y")
    _ = old.intro("hp")
    _ = old.intro("hq")
    _ = new.intro("hp")
    _ = new.intro("hq")
    var snapshot = old.current_goal()
    var dsnapshot = new.current_goal()
    assert_equal(snapshot.target().format(), dsnapshot.target().format(), "the captured target")
    assert_true(dsnapshot.target().node() == new.target().node(), "the snapshot has the selected target")
    var params = snapshot.type_params()
    var dparams = dsnapshot.type_params()
    assert_equal(len(params), 3, "unused C is retained")
    assert_equal(len(dparams), 3, "all three session parameters are retained")
    assert_true(dparams[0].node() == dB.node() and dparams[1].node() == dA.node() and dparams[2].node() == dC.node(),
                "header order differs from variable occurrence order")
    for i in range(len(params)):
        assert_equal(params[i].format(), dparams[i].format(), "parameter spelling")
    var variables = snapshot.variables()
    var dvariables = dsnapshot.variables()
    assert_equal(len(variables), 2, "only actual locals, excluding syntax templates")
    assert_equal(len(dvariables), len(variables), "same local count")
    assert_true(dvariables[0].node() == new.variable("x").node() and dvariables[1].node() == new.variable("y").node(),
                "locals are outermost first")
    var assumptions = snapshot.assumptions()
    var dassumptions = dsnapshot.assumptions()
    assert_equal(len(assumptions), 3, "given and introduced premises")
    assert_equal(len(dassumptions), len(assumptions), "same premise count")
    for i in range(len(variables)):
        assert_equal(variables[i].format(), dvariables[i].format(), "local order")
    for i in range(len(assumptions)):
        assert_equal(assumptions[i].format(), dassumptions[i].format(), "premise order")
    var printed = String(dsnapshot)
    assert_equal(printed, dsnapshot.format(), "write_to writes the snapshot text")
    assert_equal(String(snapshot), printed, "old and new Writer output")
    _ = dparams.pop()
    _ = dvariables.pop()
    _ = dassumptions.pop()
    assert_equal(len(dsnapshot.type_params()), 3, "owned parameter copy")
    assert_equal(len(dsnapshot.variables()), 2, "owned variable copy")
    assert_equal(len(dsnapshot.assumptions()), 3, "owned premise copy")
    old.sorry()
    new.sorry()
    assert_equal(dsnapshot.status(), "open", "a snapshot is unchanged by deferral")
    assert_equal(String(dsnapshot), printed, "stored text is unchanged")
    assert_equal(new.current_goal().status(), "deferred", "a fresh snapshot records deferral")
    var full = d._state[].budget.remaining
    for which in range(3):
        d._state[].budget.remaining = 0
        var kind = String()
        try:
            if which == 0:
                _ = dsnapshot.type_params()
            elif which == 1:
                _ = dsnapshot.variables()
            else:
                _ = dsnapshot.assumptions()
        except e:
            kind = String(e.kind)
        d._state[].budget.remaining = full
        assert_equal(kind, "LIMIT", "copying accessors are bounded")
        assert_equal(String(dsnapshot), printed, "failed copies preserve the snapshot")
    old.resume()
    new.resume()
    old.exact(old.conjoin(old.fact("hp"), old.fact("hq")))
    new.exact(new.conjoin(new.fact("hp"), new.fact("hq")))
    assert_equal(old.finish().format(), new.format_fact(new.finish()), "inspection supplies no extra premise")
    _ = C
    _ = bank.committed()


def test_resolve() raises:
    """Resolve in an unfinished header or selected context; binders and failed resolutions leave no draft changes."""
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var P = s.prop("P")
    var dP = d.symbol("P", d.prop_type())
    var old = s.theorem("resolved")
    var new = dag_theorem(d, "resolved")
    _ = old.type_var("A")
    _ = new.type_var("A")
    var data = ExprData.forall("x", TypeData.name("A"), ExprData.infix("=", ExprData.name("x"), ExprData.name("x")))
    var statement = old.resolve(data)
    var dstatement = new.resolve(data)
    assert_equal(statement.format(), dstatement.format(), "header rigid type in a binder")
    assert_true(new.resolve(ExprData.name("P")).node() == dP.node(), "global name in a header")
    var absent = ExprData.forall("z", TypeData.name("A"), ExprData.name("missing"))
    var rows = _rows(d)
    var failure = String()
    try:
        _ = new.resolve(absent)
    except e:
        failure = _err(e)
    assert_equal(failure, "NO_MATCH: a name of the description is not visible here", "unknown name")
    assert_equal(Int(_rows(d)), Int(rows), "refused binder leaves no row")
    assert_true(new._state[].header_open, "failed resolution restores header mode")
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    old.goal(statement)
    new.goal(dstatement)
    var x = old.intro_var("local_x")
    var dx = new.intro_var("local_x")
    assert_true(old.resolve(ExprData.name("local_x")).same_as(x), "old selected local")
    assert_true(new.resolve(ExprData.name("local_x")).node() == dx.node(), "new selected local")
    var desc = new.current_goal().data().target()
    assert_true(new.resolve(desc).node() == new.target().node(), "goal data resolves to the selected target")
    old.sorry()
    new.sorry()
    assert_true(old.resolve(ExprData.name("local_x")).same_as(x), "deferred lookup is read-only")
    assert_true(new.resolve(ExprData.name("local_x")).node() == dx.node(), "deferred session lookup")
    assert_equal(new.current_goal().status(), "deferred", "resolve does not resume")
    old.resume()
    new.resume()
    old.rfl()
    new.rfl()
    failure = String()
    try:
        _ = new.resolve(ExprData.name("P"))
    except e:
        failure = String(e.kind)
    assert_equal(failure, "SHAPE", "solved selection refuses even a global name")
    assert_equal(old.finish().format(), new.format_fact(new.finish()), "resolved statement proves normally")
    failure = String()
    try:
        _ = new.resolve(ExprData.name("P"))
    except e:
        failure = _err(e)
    assert_equal(failure, "SHAPE: proof is already finished", "finished proof cannot resolve")
    var forward = dag_proof(d)
    failure = String()
    try:
        _ = forward.resolve(ExprData.name("P"))
    except e:
        failure = String(e.kind)
    assert_equal(failure, "SHAPE", "forward proof cannot resolve")
    var prior = s.theorem("prior", P == P)
    var dprior = dag_theorem(d, "prior", dP == dP)
    _ = s.prop("Later")
    _ = d.symbol("Later", d.prop_type())
    _ = s.declare_type("LaterType")
    _ = d.declare_type("LaterType")
    var later: List[ExprData] = [ExprData.name("Later"),
        ExprData.forall("z", TypeData.name("LaterType"), ExprData.infix("=", ExprData.name("z"), ExprData.name("z")))]
    for description in later:
        var old_failure = String()
        failure = String()
        rows = _rows(d)
        try:
            _ = prior.resolve(description)
        except e:
            old_failure = _err(e)
        try:
            _ = dprior.resolve(description)
        except e:
            failure = _err(e)
        assert_equal(failure, "NO_MATCH: a name of the description is not visible here", "later name is invisible")
        assert_equal(old_failure, failure, "resolution uses the proof's theory")
        assert_equal(Int(_rows(d)), Int(rows), "invisible names leave no rows")
    _ = P
    _ = bank.committed()


def test_resolve_limits() raises:
    """Every insufficient allowance for a binder resolution restores the header and all session rows."""
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var proof = dag_theorem(d, "bounded_resolution")
    _ = proof.type_var("A")
    var data = ExprData.forall("x", TypeData.name("A"), ExprData.infix("=", ExprData.name("x"), ExprData.name("x")))
    var full = d._state[].budget.remaining
    var rows = _rows(d)
    var succeeded = False
    var refused = 0
    # The finite bound is a test backstop; each run has its own exact allowance.
    for amount in range(10_000):
        d._state[].budget.remaining = UInt64(amount)
        var failed = False
        try:
            _ = proof.resolve(data)
            succeeded = True
        except e:
            failed = True
            assert_true(_exhausted(e), "bounded refusal")
        d._state[].budget.remaining = full
        assert_true(proof._state[].header_open, "resolution always restores the header")
        assert_equal(len(proof._state[].params), 1, "no parameter added or removed")
        if failed:
            refused += 1
            assert_equal(Int(_rows(d)), Int(rows), "refused resolution leaves no row")
        if succeeded:
            break
    assert_true(succeeded and refused > 0, "resolution succeeds exactly when its allowance suffices")
    _ = bank.committed()


def test_defer_resume() raises:
    """Deferral creates no evidence; resumption, forks and checkpoints preserve goal identity and invalidate revisions."""
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var P = s.prop("P")
    var dP = d.symbol("P", d.prop_type())
    var old = s.theorem("deferred", P == P)
    var new = dag_theorem(d, "deferred", dP == dP)
    var open = new.current_goal()
    var candidate = Candidate(open.path(), open.data().revision(), TacticData.rfl())
    var focus = new.lhs()
    var saved = old.checkpoint()
    var dsaved = new.checkpoint()
    var rows = _rows(d)
    var o = String()
    var n = String()
    try:
        old.resume()
    except e:
        o = _err(e)
    try:
        new.resume()
    except e:
        n = _err(e)
    assert_equal(o, n, "only deferred goals resume")
    assert_true(n.byte_length() > 0, "open resume refuses")
    var full = d._state[].budget.remaining
    d._state[].budget.remaining = 0
    n = String()
    try:
        new.sorry()
    except e:
        n = String(e.kind)
    d._state[].budget.remaining = full
    assert_equal(n, "LIMIT", "direct deferral charges before mutation")
    assert_equal(new.current_goal().status(), "open", "exhausted deferral preserves status")
    assert_equal(new.current_goal().data().revision(), open.data().revision(), "exhausted deferral preserves revision")
    old.sorry()
    new.sorry()
    assert_equal(Int(_rows(d)), Int(rows), "deferral constructs no evidence")
    assert_equal(old.format(), new.format(), "deferred draft display")
    assert_equal(new.current_goal().status(), "deferred", "deferred snapshot status")
    assert_equal(new.current_goal().id(), open.id(), "deferral preserves goal identity")
    o = String()
    n = String()
    try:
        _ = old.finish()
    except e:
        o = _err(e)
    try:
        _ = new.finish()
    except e:
        n = _err(e)
    assert_equal(o, n, "deferred work blocks finish")
    assert_true(n.byte_length() > 0, "no theorem from a deferred goal")
    o = String()
    n = String()
    try:
        old.sorry()
    except e:
        o = _err(e)
    try:
        new.sorry()
    except e:
        n = _err(e)
    assert_equal(o, n, "deferring an inactive goal refuses")
    assert_true(n.byte_length() > 0, "a deferred goal is inactive")
    var deferred = new.checkpoint()
    var child = new.fork(1_000_000)
    assert_equal(child.current_goal().status(), "deferred", "fork copies deferral")
    child.resume()
    child.rfl()
    assert_equal(new.current_goal().status(), "deferred", "child changes cannot resume parent")
    var selected = new.select(open)
    old.resume()
    selected.resume()
    assert_equal(old.format(), new.format(), "selection by captured identity can resume")
    n = String()
    try:
        _ = new.by(candidate)
    except e:
        n = String(e.kind)
    assert_equal(n, "SHAPE", "resume invalidates the old candidate revision")
    n = String()
    try:
        _ = focus.expression()
    except e:
        n = String(e.kind)
    assert_equal(n, "SHAPE", "resume invalidates an old focus")
    new.restore(deferred)
    assert_equal(new.current_goal().status(), "deferred", "checkpoint restores deferred work")
    old.restore(saved)
    new.restore(dsaved)
    assert_equal(old.format(), new.format(), "restore can reopen the earlier draft")
    old.rfl()
    new.rfl()
    assert_equal(old.finish().format(), new.finish().format(), "only checked closure permits completion")
    _ = bank.committed()


def test_defer_tactics_and_limits() raises:
    """Direct/data tactics defer without active children; trial, closure failure and low work commit nothing."""
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var P = s.prop("P")
    var dP = d.symbol("P", d.prop_type())
    var old = s.theorem("tactic_deferred", P == P)
    var new = dag_theorem(d, "tactic_deferred", dP == dP)
    var t = old.tactics()
    var dt = new.tactics()
    var before = new.format()
    var rows = _rows(d)
    var trial = new.trial(dt.sorry())
    assert_equal(trial.status(), "progress", "trial sees deferred progress")
    assert_true(not trial.changed(), "trial does not install deferral")
    assert_equal(new.format(), before, "trial preserves draft")
    assert_equal(Int(_rows(d)), Int(rows), "trial preserves rows")
    var blocked = new.by(dt.sorry().require_closed())
    assert_equal(blocked.status(), "no_match", "deferred work fails closure")
    assert_true(not blocked.changed(), "closure failure rolls deferral back")
    assert_equal(new.format(), before, "failed closure preserves draft")
    var report = old.by(t.sorry().then(t.exact("absent")))
    var dreport = new.by(dt.sorry().then(dt.exact("absent")))
    assert_equal(report.status(), dreport.status(), "later steps do not select deferred work")
    assert_equal(dreport.status(), "progress", "deferral is progress, not solved")
    assert_true(dreport.changed(), "deferral installed")
    assert_equal(len(dreport.goals()), 0, "no active tactic children")
    assert_equal(len(new.obligations()), 1, "deferred obligation remains")
    old.resume()
    new.resume()
    var data = TacticData.sorry().then(TacticData.exact("absent"))
    report = old.by(old.compile(data))
    dreport = new.by(new.compile(data))
    assert_equal(report.status(), dreport.status(), "compiled deferral uses the same interpreter rule")
    assert_equal(old.format(), new.format(), "compiled deferral matches direct deferral")
    old.resume()
    new.resume()
    before = new.format()
    rows = _rows(d)
    var full = d._state[].budget.remaining
    var tactic = new.compile(TacticData.sorry())
    var succeeded = False
    var refused = 0
    # Every attempt is capped; failures must preserve the open draft and row frontier.
    for amount in range(10_000):
        var result = new.by(tactic, UInt64(amount))
        if result.status() == "resource_exhausted":
            refused += 1
            assert_true(not result.changed(), "exhausted deferral is not installed")
            assert_equal(new.format(), before, "exhaustion preserves draft")
            assert_equal(Int(_rows(d)), Int(rows), "exhaustion preserves rows")
        else:
            assert_equal(result.status(), "progress", "sufficient allowance defers")
            succeeded = True
            break
        d._state[].budget.remaining = full
    d._state[].budget.remaining = full
    assert_true(succeeded and refused > 0, "all lower caps refuse atomically")
    var revision = new._state[].goals[new._goal].revision
    d._state[].budget.remaining = 0
    var failure = String()
    try:
        new.resume()
    except e:
        failure = String(e.kind)
    d._state[].budget.remaining = full
    assert_equal(failure, "LIMIT", "resume charges before mutation")
    assert_equal(new.current_goal().status(), "deferred", "exhausted resume preserves status")
    assert_equal(new._state[].goals[new._goal].revision, revision, "exhausted resume preserves revision")
    new._state[].goals[new._goal].revision = UInt64.MAX
    failure = String()
    try:
        new.resume()
    except e:
        failure = String(e.kind)
    assert_equal(failure, "LIMIT", "revision overflow refuses")
    assert_equal(new.current_goal().status(), "deferred", "overflow preserves status")
    new._state[].goals[new._goal].revision = revision
    new.resume()
    old.rfl()
    new.rfl()
    assert_equal(old.finish().format(), new.finish().format(), "resumed deferred tactics can finish normally")
    var mark = d.snapshot()
    var dropped = dag_theorem(d, "dropped_deferred", implies(dP, dP))
    _ = dropped.intro("p")
    dropped.sorry()
    var dropped_revision = dropped._state[].goals[dropped._goal].revision
    var dropped_status = dropped._state[].goals[dropped._goal].status
    d.checkout(mark)
    failure = String()
    try:
        dropped.resume()
    except e:
        failure = String(e.kind)
    assert_equal(failure, "KERNEL", "resume refuses a frame removed by checkout")
    assert_equal(dropped._state[].goals[dropped._goal].status, dropped_status, "stale resume preserves status")
    assert_equal(dropped._state[].goals[dropped._goal].revision, dropped_revision, "stale resume preserves revision")
    _ = bank.committed()


def test_suggestion_getters_and_staleness() raises:
    """Suggestion inspection exposes its unspecialized theorem and ordered inferred arguments; plans are goal-bound."""
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var T = s.declare_type("T")
    var U = s.declare_type("U")
    var a = s.symbol("a", T)
    var u = s.symbol("u", U)
    var dT = d.declare_type("T")
    var dU = d.declare_type("U")
    var da = d.symbol("a", dT)
    var du = d.symbol("u", dU)
    var law = s.theorem("pair")
    var dlaw = dag_theorem(d, "pair")
    var B = law.type_var("B")
    var A = law.type_var("A")
    var dB = dlaw.type_var("B")
    var dA = dlaw.type_var("A")
    var x = law.bound_var("x", A)
    var y = law.bound_var("y", B)
    var dx = d.bound_var("x", dA)
    var dy = d.bound_var("y", dB)
    law.goal(forall(x, forall(y, (x == x) & (y == y))))
    dlaw.goal(forall(dx, forall(dy, (dx == dx) & (dy == dy))))
    _ = law.intro_var("x")
    _ = law.intro_var("y")
    _ = dlaw.intro_var("x")
    _ = dlaw.intro_var("y")
    var parts = law.split()
    var dparts = dlaw.split()
    parts[0].rfl()
    parts[1].rfl()
    dparts[0].rfl()
    dparts[1].rfl()
    var fact = law.finish()
    var dfact = dlaw.finish()
    var old = s.theorem("instance", (a == a) & (u == u))
    var new = dag_theorem(d, "instance", (da == da) & (du == du))
    var found = old.suggest("pair")
    var dfound = new.suggest("pair")
    assert_equal(len(found), 1, "one applicable source")
    assert_equal(len(dfound), 1, "one session source")
    var plan = found[0]
    var dplan = dfound[0]
    assert_equal(plan.theorem().format(), fact.format(), "the original unspecialized theorem")
    assert_equal(new.format_fact(dplan.theorem()), dlaw.format_fact(dfact), "the session theorem is unspecialized")
    var types = plan.type_args()
    var dtypes = dplan.type_args()
    assert_equal(len(types), 2, "two inferred types")
    assert_equal(len(dtypes), 2, "two inferred session types")
    assert_true(dtypes[0].node() == dU.node() and dtypes[1].node() == dT.node(), "type arguments follow header B,A")
    var terms = plan.terms()
    var dterms = dplan.terms()
    assert_equal(len(terms), 2, "two inferred terms")
    assert_equal(len(dterms), 2, "two inferred session terms")
    assert_true(dterms[0].node() == da.node() and dterms[1].node() == du.node(), "terms follow binders x,y")
    for i in range(2):
        assert_equal(types[i].format(), dtypes[i].format(), "type argument order")
        assert_equal(terms[i].format(), dterms[i].format(), "term argument order")
    _ = dtypes.pop()
    _ = dterms.pop()
    assert_equal(len(dplan.type_args()), 2, "owned type argument copy")
    assert_equal(len(dplan.terms()), 2, "owned term argument copy")
    var other = dag_theorem(d, "other", (da == da) & (du == du))
    var text = other.format()
    var selected = other._goal
    var rows = _rows(d)
    var failure = String()
    try:
        _ = other.apply(dplan)
    except e:
        failure = _err(e)
    assert_equal(failure, "SHAPE: suggestion belongs to a different or changed goal", "foreign proof plan")
    assert_equal(other.format(), text, "foreign plan preserves draft")
    assert_equal(other._goal, selected, "foreign plan preserves selection")
    assert_equal(Int(_rows(d)), Int(rows), "foreign plan preserves rows")
    old.sorry()
    old.resume()
    new.sorry()
    new.resume()
    text = new.format()
    selected = new._goal
    rows = _rows(d)
    var old_failure = String()
    failure = String()
    try:
        _ = old.apply(plan)
    except e:
        old_failure = _err(e)
    try:
        _ = new.apply(dplan)
    except e:
        failure = _err(e)
    assert_true(old_failure.byte_length() > 0, "old stale suggestion refuses")
    assert_equal(old_failure, failure, "resumption invalidates suggestion")
    assert_equal(new.format(), text, "stale plan preserves draft")
    assert_equal(new._goal, selected, "stale plan preserves selection")
    assert_equal(Int(_rows(d)), Int(rows), "stale plan preserves rows")
    assert_equal(len(old.apply(old.suggest("pair")[0])), 0, "fresh suggestion closes goal")
    assert_equal(len(new.apply(new.suggest("pair")[0])), 0, "fresh session suggestion closes goal")
    assert_equal(old.finish().format(), new.finish().format(), "suggestion accessors confer no extra authority")
    _ = bank.committed()


def test_obtain_step() raises:
    """The explicit Step constructor of obtain preserves witness scope and the checked existential proof."""
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var T = s.declare_type("T")
    var R = s.symbol("R", arrow(T, s.prop_type()))
    var dT = d.declare_type("T")
    var dR = d.symbol("R", dag_arrow(dT, d.prop_type()))
    var old = s.theorem("obtain_step")
    var new = dag_theorem(d, "obtain_step")
    var x = old.bound_var("x", T)
    var dx = d.bound_var("x", dT)
    old.goal(implies(exists(x, R(x)), exists(x, R(x))))
    new.goal(implies(dag_exists(dx, dR(dx)), dag_exists(dx, dR(dx))))
    var premise = old.intro("exists_r")
    var dpremise = new.intro("exists_r")
    var t = old.tactics()
    var dt = new.tactics()
    var report = old.by(t.obtain(premise, "w", "rw"))
    var dreport = new.by(dt.obtain(dpremise, "w", "rw"))
    assert_equal(report.status(), dreport.status(), "explicit evidence is accepted")
    assert_equal(old.format(), new.format(), "witness and property in the same scope")
    old.witness(old.variable("w"))
    new.witness(new.variable("w"))
    old.exact(old.fact("rw"))
    new.exact(new.fact("rw"))
    assert_equal(old.finish().format(), new.finish().format(), "existential witness does not escape")
    _ = bank.committed()


def run() raises:
    """Run proof inspection and deferred-work regressions."""
    test_goal_getters()
    test_resolve()
    test_resolve_limits()
    test_defer_resume()
    test_defer_tactics_and_limits()
    test_suggestion_getters_and_staleness()
    test_obtain_step()
    print("test_dag_proof_inspection: ok")


def main() raises:
    run()
