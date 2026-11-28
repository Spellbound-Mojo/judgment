"""Calculation goal routing preserves exact owners, tombstones, captured scope, and deferred status."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibErrorKind, Session, hole
from judgment_shell._ws_handles import Expr, forall
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import Calculation, Goal, dag_theorem
from judgment_shell._dag_refinement import hole
from library.support.dag_identity import checked_bank


def _refuse_goal(chain: Calculation, goal: Goal, kind: LibErrorKind) raises:
    var refused = False
    try:
        _ = chain.select(goal)
    except e:
        refused = e.kind == kind
    assert_true(refused, "selection must refuse this exact owner/goal with the expected kind")


def test_paths_owned_snapshots_and_resumption() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var p = d.symbol("P", d.prop_type())
    var q = d.symbol("Q", d.prop_type())
    var old = s.theorem("recover", P == P)
    var proof = dag_theorem(d, "recover", p == p)
    var a = old.calc(P)
    var b = proof.calc(p)
    assert_equal(len(b.obligations()), 0)
    a.eq(P, using=old.refl(P))
    b.eq(p, using=proof.refl(p))
    assert_equal(len(b.obligations()), 0)
    var first = a.step("first", to=P)
    var dfirst = b.step("first", to=p)
    var second = a.step("second", to=P)
    var dsecond = b.step("second", to=p)
    _ = a.step("third", to=P)
    _ = b.step("third", to=p)
    var roots = a.obligations()
    var droots = b.obligations()
    for i in range(3):
        assert_equal(droots[i].id(), 0, "numeric identities collide across independent step owners")
        assert_true(droots[i].path() == roots[i].path())
    first.sorry()
    dfirst.sorry()
    var claim = second.have("aux", (P == P) & (Q == Q))
    var dclaim = dsecond.have("aux", (p == p) & (q == q))
    second.rfl()
    dsecond.rfl()
    var branches = claim.split()
    var dbranches = dclaim.split()
    branches[1].sorry()
    dbranches[1].sorry()
    var goals = a.obligations()
    var dgoals = b.obligations()
    assert_equal(len(dgoals), 4)
    for i in range(4):
        assert_equal(dgoals[i].format(), goals[i].format())
    assert_true(dgoals[1].path() == [String("second"), String("claim"), String("aux"), String("left")])
    var copied = dgoals[1].path()
    copied.clear()
    assert_equal(len(dgoals[1].path()), 4, "returned paths are independent owned copies")
    var selected = a.select(roots[2])
    var dselected = b.select(droots[2])
    selected.rfl()
    dselected.rfl()
    assert_equal(dfirst.current_goal().status(), "deferred", "ID zero did not select the first step")
    selected = a.select([String("second"), String("claim"), String("aux"), String("right")])
    dselected = b.select([String("second"), String("claim"), String("aux"), String("right")])
    assert_equal(dselected.current_goal().status(), "deferred", "lookup never resumes work")
    selected.resume()
    dselected.resume()
    var resumed = b.select(dgoals[2])
    assert_equal(resumed._goal, dselected._goal, "a snapshot survives revision-changing resumption")
    selected.rfl()
    resumed.rfl()
    selected = a.select("left")
    dselected = b.select("left")
    selected.rfl()
    dselected.rfl()
    selected = a.select("first")
    dselected = b.select("first")
    selected.resume()
    dselected.resume()
    selected.rfl()
    dselected.rfl()
    assert_equal(dgoals[0].status(), "deferred")
    assert_equal(droots[2].status(), "open", "snapshots capture status rather than aliasing mutable goals")
    assert_equal(len(b.obligations()), 0)
    old.exact(a.finish())
    proof.exact(b.finish())
    assert_equal(proof.finish().format(), old.finish().format())
    assert_equal(len(b.obligations()), 0, "completion does not invalidate the independent calculation")

    var rewrite = dag_theorem(d, "rewrite")
    var pq = rewrite.given("pq", p == q)
    rewrite.goal(p == q)
    var chain = rewrite.calc(p)
    var replace = chain.step("part / with.punctuation", to=q)
    var before = chain.obligations()[0]
    _ = replace.lhs().rw(pq)
    dselected = chain.select(before)
    assert_equal(before.target().format(), "P = Q")
    assert_equal(dselected.target().format(), "Q = Q", "in-place rewriting preserves identity")
    dselected = chain.select([String("part / with.punctuation")])
    dselected.rfl()
    rewrite.exact(chain.finish())
    _ = rewrite.finish()


def test_restore_tombstones_and_no_implicit_authority() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var P = s.prop("P")
    var p = d.symbol("P", d.prop_type())
    var old = s.theorem("restore", P == P)
    var proof = dag_theorem(d, "restore", p == p)
    var a = old.calc(P)
    var b = proof.calc(p)
    var first = a.step("first", to=P)
    var dfirst = b.step("first", to=p)
    var second = a.step("second", to=P)
    var dsecond = b.step("second", to=p)
    var root = dfirst.current_goal()
    var saved = first.checkpoint()
    var dsaved = dfirst.checkpoint()
    var claim = first.have("aux", (P == P) & (P == P))
    var dclaim = dfirst.have("aux", (p == p) & (p == p))
    _ = claim.split()
    _ = dclaim.split()
    _refuse_goal(b, root, LibErrorKind.SHAPE)
    var discarded = a.obligations()[0]
    var ddiscarded = b.obligations()[0]
    var held = a.select(discarded)
    var dheld = b.select(ddiscarded)
    first.restore(saved)
    dfirst.restore(dsaved)
    claim = first.have("aux", (P == P) & (P == P))
    dclaim = dfirst.have("aux", (p == p) & (p == p))
    _ = claim.split()
    _ = dclaim.split()
    var refused = False
    try:
        _ = a.select(discarded)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "old restored-away snapshots cannot retarget")
    _refuse_goal(b, ddiscarded, LibErrorKind.SHAPE)
    refused = False
    try:
        held.rfl()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    refused = False
    try:
        dheld.rfl()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a held handle keeps its discarded identity")
    var fresh = b.select(ddiscarded.path())
    assert_true(fresh._goal != ddiscarded.id(), "path lookup deliberately finds the new identity")
    # The second step's claim states another proposition: one proposition assumed over one frame is one hypothesis
    # (authoring spec, "Variables and hypotheses"), so an identical claim would share the first's, and its evidence with it.
    var other_claim = second.have("aux", (P == P) & ((P == P) == (P == P)))
    var dother_claim = dsecond.have("aux", (p == p) & ((p == p) == (p == p)))
    _ = other_claim.split()
    _ = dother_claim.split()
    refused = False
    try:
        _ = a.select("left")
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    refused = False
    try:
        _ = b.select("left")
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "ambiguous names across steps cannot select the first match")
    var selected = b.select([String("first"), String("claim"), String("aux"), String("left")])
    for operation in range(2):
        refused = False
        try:
            if operation == 0:
                _ = selected.finish()
            else:
                _ = selected.fact()
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "recovery has neither publication rights nor a retained claim premise")
    var provisional = dfirst.left(dfirst.fact("aux"))
    var trace = b.format()
    var rows = d._state[].ws[][].view().top()
    for operation in range(3):
        refused = False
        try:
            if operation == 0:
                proof.exact(provisional)
            elif operation == 1:
                dsecond.exact(provisional)
            else:
                b.eq(p, using=provisional, label="not evidence")
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "unfinished claim evidence cannot leave its nested context")
        assert_equal(b.format(), trace)
        assert_equal(d._state[].ws[][].view().top(), rows)
    var goals = b.obligations()
    for goal in goals:
        selected = b.select(goal)
        selected.rfl()
    _refuse_goal(b, goals[0], LibErrorKind.SHAPE)
    refused = False
    try:
        _ = b.select("first")
    except e:
        refused = e.kind == LibErrorKind.NO_MATCH
    assert_true(refused, "solved steps contribute no selectable path")
    proof.exact(b.finish())
    _ = proof.finish()


def test_refinement_holes_retain_step_ownership() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var P = s.prop("P")
    var p = d.symbol("P", d.prop_type())
    var old = s.theorem("recipe", P == P)
    var proof = dag_theorem(d, "recipe", p == p)
    var a = old.calc(P)
    var b = proof.calc(p)
    var step = a.step("recipe step", to=P)
    var dstep = b.step("recipe step", to=p)
    var holes = step.refine(hole("needed", P == P))
    var dholes = dstep.refine(hole("needed", p == p))
    var selected = holes["needed"]
    var dselected = dholes["needed"]
    selected.sorry()
    dselected.sorry()
    var old_goal = a.obligations()[0]
    var goal = b.obligations()[0]
    assert_equal(goal.format(), old_goal.format())
    assert_true(goal.path() == [String("recipe step"), String("hole"), String("needed")])
    var direct = dselected.current_goal()
    dselected = b.select(direct)
    assert_equal(dselected.current_goal().status(), "deferred")
    selected = a.select(old_goal.path())
    dselected = b.select(goal.path())
    selected.resume()
    dselected.resume()
    selected.rfl()
    dselected.rfl()
    assert_equal(len(b.obligations()), 0)
    old.exact(a.finish())
    proof.exact(b.finish())
    assert_equal(proof.finish().format(), old.finish().format())


def test_foreign_missing_and_expired_selection() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var p = d.symbol("P", d.prop_type())
    var proof = dag_theorem(d, "host", p == p)
    var chain = proof.calc(p)
    var step = chain.step("first", to=p)
    var other = proof.calc(p)
    var foreign = other.step("first", to=p)
    _refuse_goal(chain, foreign.current_goal(), LibErrorKind.SHAPE)
    _refuse_goal(chain, proof.current_goal(), LibErrorKind.SHAPE)
    var fork = step.fork(1000000)
    _refuse_goal(chain, fork.current_goal(), LibErrorKind.WRONG_KERNEL)
    var paths: List[List[String]] = [[], ["missing"], ["first", "missing"]]
    for path in paths:
        var refused = False
        try:
            _ = chain.select(path)
        except e:
            refused = e.kind == LibErrorKind.NO_MATCH
        assert_true(refused)
    var refused = False
    try:
        _ = chain.select("missing")
    except e:
        refused = e.kind == LibErrorKind.NO_MATCH
    assert_true(refused)
    var checkpoint = step.checkpoint()
    var snapshot = d.snapshot()
    step.rfl()
    d.checkout(snapshot)
    for phase in range(2):
        refused = False
        try:
            if phase == 0:
                _ = chain.format()
            else:
                _ = chain.finish()
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "expired solved-leaf evidence is neither displayed nor reconstructed")
    step.restore(checkpoint)
    step.rfl()
    proof.exact(chain.finish())
    _ = proof.finish()

    var tx = d.transaction()
    var temporary = dag_theorem(d, "temporary")
    var x = temporary.prop("x")
    temporary.goal(x == x)
    var expired = temporary.calc(x)
    var empty = temporary.calc(x)
    _ = expired.step("held", to=x)
    var captured = expired.obligations()[0]
    tx.discard()
    _refuse_goal(expired, captured, LibErrorKind.KERNEL)
    for phase in range(4):
        refused = False
        try:
            if phase == 0:
                _ = expired.obligations()
            elif phase == 1:
                _ = expired.select("held")
            elif phase == 2:
                _ = empty.obligations()
            else:
                _ = expired.select([String("held")])
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "even empty inspection authenticates the captured context")


def _bad_endpoint(mut chain: Calculation, endpoint: Expr, kind: LibErrorKind) raises:
    var d = chain._data._proof[]._session()
    var trace = chain.format()
    var current = chain.current().node()
    var count = len(chain._data._steps)
    var rows = d._state[].ws[][].view().top()
    var identities = d._state[].proofs
    var refused = False
    try:
        _ = chain.step("retry", to=endpoint)
    except e:
        refused = e.kind == kind
    assert_true(refused)
    assert_equal(chain.format(), trace)
    assert_equal(chain.current().node(), current)
    assert_equal(len(chain._data._steps), count)
    assert_equal(d._state[].ws[][].view().top(), rows)
    assert_equal(d._state[].proofs, identities)


def test_step_endpoint_scope_and_retry() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var p = d.symbol("P", d.prop_type())
    var A = d.declare_type("A")
    var x = d.symbol("x", A)
    var proof = dag_theorem(d, "scope", p == p)
    var chain = proof.calc(p)
    _bad_endpoint(chain, x, LibErrorKind.KERNEL)
    var late = d.symbol("Late", d.prop_type())
    _bad_endpoint(chain, late, LibErrorKind.KERNEL)
    # Unrelated declarations do not invalidate an earlier captured expression.
    var step = chain.step("early", to=p)
    step.rfl()
    var sibling = dag_theorem(d, "sibling")
    var local = sibling.prop("local")
    sibling.goal(local == local)
    _bad_endpoint(chain, local, LibErrorKind.SHAPE)
    var rigid = dag_theorem(d, "rigid")
    var B = rigid.type_var("B")
    var bound = d.bound_var("bound", B)
    _bad_endpoint(chain, forall(bound, bound == bound), LibErrorKind.SHAPE)
    var fork = proof.fork(1000000)
    _bad_endpoint(chain, fork.target(), LibErrorKind.WRONG_KERNEL)
    var snapshot = d.snapshot()
    var gone = d.symbol("Gone", d.prop_type())
    d.checkout(snapshot)
    _bad_endpoint(chain, gone, LibErrorKind.KERNEL)
    var retry = chain.step("retry", to=p)
    retry.rfl()
    proof.exact(chain.finish())
    _ = proof.finish()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
