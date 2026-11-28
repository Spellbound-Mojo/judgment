"""Proof-owned syntax variables: paired old/new names, captured frames, checkpoints and forked tips.

These are construction templates, never evidence or theorem parameters. Public quantifier eligibility and its
separate global-name/free-name capture rules remain outside this private creation slice.
"""
from std.collections import Dict
from std.testing import TestSuite, assert_equal, assert_true
from judgment_shell import Expr, LibErrorKind, Proof, Session, TypeExpr, forall, implies, lambda_
from judgment_shell._dag_proof import _DagProof, dag_theorem
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Frame, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core
from library.support.dag_session_state import _EliminationState


def _session(proof: _DagProof) -> Session:
    return Session(_state=proof._state[].session.copy())


def _check_bound_cost(proof: _DagProof) raises:
    # Independently recompute the maintained copy reservation from actual owned slots and UTF-8 names.
    ref state = proof._state[]
    var expected = UInt64(2 + len(state.bound_names) + len(state.bound_contexts))
    for name in state.bound_names.keys():
        expected += UInt64(name.byte_length())
    for tip in state.bound_contexts.values():
        assert_equal(tip._name, "", "syntax tips have no additional owned frame-name bytes")
    assert_equal(state.bound_metadata_cost, expected, "the maintained reservation matches the owned metadata")


def _inspection(proof: _DagProof) raises -> String:
    if not proof._state[].header_open:
        return proof.format()
    var refused = False
    try:
        _ = proof.format()
    except e:
        assert_equal(e.kind, LibErrorKind.SHAPE)
        refused = True
    assert_true(refused, "an open new header has no printable obligations")
    return ""


struct _BoundState(Movable):
    var logical: _EliminationState
    var text: String
    var goal: Int
    var frame: UInt32
    var revision: UInt64
    var header: Bool
    var entries: Int
    var params: Int
    var top: UInt32
    var metadata_cost: UInt64
    var names: Dict[String, Bool]
    var tips: Dict[UInt32, Frame]

    def __init__(out self, proof: _DagProof) raises:
        _check_bound_cost(proof)
        self.text = _inspection(proof)
        self.logical = _EliminationState(_session(proof))
        self.goal = proof._goal
        self.frame = proof._state[].goals[proof._goal].frame._context
        self.revision = proof._state[].goals[proof._goal].revision
        self.header = proof._state[].header_open
        self.entries = len(proof._state[].entries)
        self.params = len(proof._state[].params)
        self.top = proof._state[].session[].engine.top
        self.metadata_cost = proof._state[].bound_metadata_cost
        self.names = proof._state[].bound_names.copy()
        self.tips = proof._state[].bound_contexts.copy()

    def unchanged(self, proof: _DagProof) raises:
        _check_bound_cost(proof)
        self.logical.unchanged(_session(proof))
        assert_equal(_inspection(proof), self.text)
        assert_equal(proof._goal, self.goal)
        assert_equal(proof._state[].goals[proof._goal].frame._context, self.frame)
        assert_equal(proof._state[].goals[proof._goal].revision, self.revision)
        assert_equal(proof._state[].header_open, self.header)
        assert_equal(len(proof._state[].entries), self.entries)
        assert_equal(len(proof._state[].params), self.params)
        assert_equal(proof._state[].session[].engine.top, self.top)
        assert_equal(proof._state[].bound_metadata_cost, self.metadata_cost)
        assert_equal(len(proof._state[].bound_names), len(self.names))
        for entry in self.names.items():
            assert_true(entry.key in proof._state[].bound_names)
            assert_equal(proof._state[].bound_names[entry.key], entry.value)
        assert_equal(len(proof._state[].bound_contexts), len(self.tips))
        for entry in self.tips.items():
            assert_true(entry.key in proof._state[].bound_contexts)
            ref tip = proof._state[].bound_contexts[entry.key]
            assert_equal(tip._context, entry.value._context)
            assert_equal(tip._generation, entry.value._generation)


def _refused(old: Proof, new: _DagProof, name: String, kind: TypeExpr, dkind: TypeExpr,
             want: LibErrorKind) raises:
    var before = _BoundState(new)
    var old_before = _BoundState(old)
    var failed = False
    try:
        _ = old.bound_var(name, kind)
    except e:
        failed = True
        assert_equal(e.kind, want)
    assert_true(failed, "the independent old creation contract refuses")
    failed = False
    try:
        _ = new.bound_var(name, dkind)
    except e:
        failed = True
        assert_equal(e.kind, want)
    assert_true(failed)
    before.unchanged(new)
    old_before.unchanged(old)


def test_owned_names_tips_and_authored_scope() raises:
    var s = Session(work=100000000)
    var d = Session.open(_core(), work=100000000)
    var prop = s.prop_type()
    var dprop = d.prop_type()
    var old = s.theorem("templates")
    var new = dag_theorem(d, "templates")
    _ = old.var("header", prop)
    _ = new.var("header", dprop)
    var old_frame = old._state[].goals[0].frame._context
    var frame = new._state[].goals[0].frame._context
    var revision = new._state[].goals[0].revision
    var top = d._state[].engine.top
    var entries = len(new._state[].entries)
    var x = old.bound_var("x", prop)
    var dx = new.bound_var("x", dprop)
    var y = old.bound_var("y", prop)
    var dy = new.bound_var("y", dprop)
    assert_equal(forall(dx, forall(dy, dx & dy)).format(), forall(x, forall(y, x & y)).format(),
                 "templates from one base context form a compatible construction chain")
    assert_equal(old._state[].goals[0].frame._context, old_frame)
    assert_equal(new._state[].goals[0].frame._context, frame)
    assert_equal(new._state[].goals[0].revision, revision)
    assert_equal(d._state[].engine.top, top, "syntax construction does not move the session's construction top")
    assert_equal(len(new._state[].entries), entries, "no header parameter or premise is introduced")
    assert_equal(len(new._state[].bound_contexts), 1)
    for name in ["", "Prop", "header", "x"]:
        _refused(old, new, name, prop, dprop, LibErrorKind.SHAPE)
    var other = s.theorem("independent")
    var dother = dag_theorem(d, "independent")
    assert_equal(other.bound_var("x", prop).format(), dother.bound_var("x", dprop).format(),
                 "another proof owns an independent reservation namespace")
    for combined in [False, True]:
        var target = (forall(x, x == x) & (x == x)) if combined else (x == x)
        var dtarget = (forall(dx, dx == dx) & (dx == dx)) if combined else (dx == dx)
        var before = _BoundState(new)
        var failed = False
        try:
            old.goal(target)
        except e:
            failed = e.kind == LibErrorKind.SHAPE
        assert_true(failed, "old authored scope rejects the free template even after canonical erasure")
        failed = False
        try:
            new.goal(dtarget)
        except e:
            failed = e.kind == LibErrorKind.SHAPE
        assert_true(failed)
        before.unchanged(new)
    old.goal(forall(x, forall(y, (x == x) & (y == y))))
    new.goal(forall(dx, forall(dy, (dx == dx) & (dy == dy))))
    assert_equal(old.format(), new.format(), "binding all templates leaves the original header usable")


def test_selected_goal_and_type_capture() raises:
    var s = Session(work=100000000)
    var d = Session.open(_core(), work=100000000)
    var P = s.prop("P")
    var Q = s.prop("Q")
    var p = d.symbol("P", d.prop_type())
    var q = d.symbol("Q", d.prop_type())
    var old = s.theorem("selected", implies(P, P) & implies(Q, Q))
    var new = dag_theorem(d, "selected", implies(p, p) & implies(q, q))
    var parts = old.split()
    var dparts = new.split()
    var left = parts.pop(0)
    var right = parts.pop()
    var dleft = dparts.pop(0)
    var dright = dparts.pop()
    _ = left.intro("active")
    _ = dleft.intro("active")
    _ = right.intro("other")
    _ = dright.intro("other")
    assert_equal(left.bound_var("active", s.prop_type()).format(),
                 dleft.bound_var("active", d.prop_type()).format(),
                 "an implication premise's display label does not reserve a fixed-variable name")
    _ = left.bound_var("shared_name", s.prop_type())
    _ = dleft.bound_var("shared_name", d.prop_type())
    _refused(right, dright, "shared_name", s.prop_type(), d.prop_type(), LibErrorKind.SHAPE)
    var y = right.bound_var("right_template", s.prop_type())
    var dy = dright.bound_var("right_template", d.prop_type())
    assert_equal(y.format(), dy.format())
    assert_equal(len(new._state[].bound_contexts), 2, "each selected assumption frame owns its own tip")
    _refused(old, new, "root_is_refined", s.prop_type(), d.prop_type(), LibErrorKind.SHAPE)
    var fixed = s.theorem("fixed_collision")
    var dfixed = dag_theorem(d, "fixed_collision")
    var x = fixed.bound_var("template", s.prop_type())
    var dx = dfixed.bound_var("template", d.prop_type())
    fixed.goal(forall(x, implies(x, x)))
    dfixed.goal(forall(dx, implies(dx, dx)))
    assert_equal(fixed.intro_var("active_var").format(), dfixed.intro_var("active_var").format())
    _refused(fixed, dfixed, "active_var", s.prop_type(), d.prop_type(), LibErrorKind.SHAPE)
    assert_equal(fixed.bound_var("available", s.prop_type()).format(),
                 dfixed.bound_var("available", d.prop_type()).format(),
                 "a genuine active fixed-variable collision leaves the proof usable")
    var header = s.theorem("types")
    var dheader = dag_theorem(d, "types")
    var a = header.type_var("A")
    var da = dheader.type_var("A")
    assert_equal(header.bound_var("own", a).format(), dheader.bound_var("own", da).format())
    var another = s.theorem("other_types")
    var danother = dag_theorem(d, "other_types")
    var b = another.type_var("B")
    var db = danother.type_var("B")
    _refused(header, dheader, "foreign_rigid", b, db, LibErrorKind.SHAPE)
    var foreign = Session(work=100000000)
    var dforeign = Session.open(_core(), work=100000000)
    _refused(header, dheader, "foreign_owner", foreign.prop_type(), dforeign.prop_type(), LibErrorKind.WRONG_KERNEL)
    var late = s.declare_type("LaterType")
    var dlate = d.declare_type("LaterType")
    _refused(header, dheader, "late_type", late, dlate, LibErrorKind.KERNEL)
    _ = s.prop("later_name")
    _ = d.symbol("later_name", d.prop_type())
    assert_equal(header.bound_var("later_name", a).format(), dheader.bound_var("later_name", da).format(),
                 "later global declarations do not change the proof's captured creation namespace")


def test_checkpoint_live_handles_and_captured_copies() raises:
    var s = Session(work=100000000)
    var d = Session.open(_core(), work=100000000)
    var P = s.prop("P")
    var p = d.symbol("P", d.prop_type())
    var old = s.theorem("checkpoint", P == P)
    var new = dag_theorem(d, "checkpoint", p == p)
    _ = old.bound_var("kept", s.prop_type())
    _ = new.bound_var("kept", d.prop_type())
    var mark = old.checkpoint()
    var dmark = new.checkpoint()
    assert_equal(dmark._saved[].bound_metadata_cost, new._state[].bound_metadata_cost,
                 "checkpoint copies the reservation with its metadata")
    var x = old.bound_var("released", s.prop_type())
    var dx = new.bound_var("released", d.prop_type())
    old.restore(mark)
    new.restore(dmark)
    _check_bound_cost(new)
    assert_equal(new._state[].bound_metadata_cost, dmark._saved[].bound_metadata_cost,
                 "restore reinstalls the saved reservation")
    assert_equal(x.format(), dx.format(), "restore leaves otherwise-live syntax handles usable")
    _refused(old, new, "kept", s.prop_type(), d.prop_type(), LibErrorKind.SHAPE)
    var y = old.bound_var("released", s.prop_type())
    var dy = new.bound_var("released", d.prop_type())
    assert_true(not x.same_as(y))
    assert_true(dx.node() != dy.node(), "reusing a released name creates a fresh local")
    assert_equal(forall(x, x == x).format(), forall(dx, dx == dx).format())
    assert_equal(forall(y, y == y).format(), forall(dy, dy == dy).format())
    var captured = old.transform(P)
    var dcaptured = new.transform(p)
    var copy = Proof(captured._proof.copy(), 0, True)
    var dcopy = _DagProof(dcaptured._proof.copy(), 0, True)
    _ = old.bound_var("parent_later", s.prop_type())
    _ = new.bound_var("parent_later", d.prop_type())
    _refused(copy, dcopy, "kept", s.prop_type(), d.prop_type(), LibErrorKind.SHAPE)
    assert_equal(copy.bound_var("parent_later", s.prop_type()).format(),
                 dcopy.bound_var("parent_later", d.prop_type()).format(), "captured reservations are copied")
    _ = copy.bound_var("copy_only", s.prop_type())
    _ = dcopy.bound_var("copy_only", d.prop_type())
    _check_bound_cost(dcopy)
    assert_equal(old.bound_var("copy_only", s.prop_type()).format(), new.bound_var("copy_only", d.prop_type()).format())
    var fork = old.fork(1000000)
    var dfork = new.fork(1000000)
    var parent = _BoundState(new)
    var fork_type = _session(fork).prop_type()
    var dfork_type = _session(dfork).prop_type()
    _refused(fork, dfork, "kept", fork_type, dfork_type, LibErrorKind.SHAPE)
    assert_equal(fork.bound_var("fork_only", fork_type).format(), dfork.bound_var("fork_only", dfork_type).format())
    assert_equal(fork.bound_var("fork_next", fork_type).format(), dfork.bound_var("fork_next", dfork_type).format(),
                 "the translated construction tip extends in the child")
    _check_bound_cost(dfork)
    parent.unchanged(new)
    assert_equal(old.bound_var("fork_only", s.prop_type()).format(), new.bound_var("fork_only", d.prop_type()).format())


def test_stale_tip_and_numeric_reuse() raises:
    var s = Session(work=100000000)
    var d = Session.open(_core(), work=100000000)
    var old = s.theorem("stale_tip", s.true_())
    var new = dag_theorem(d, "stale_tip", d.true_())
    var other = s.theorem("replacement_tip", s.true_())
    var dother = dag_theorem(d, "replacement_tip", d.true_())
    var prop = s.prop_type()
    var dprop = d.prop_type()
    var tx = s.transaction()
    var dtx = d.transaction()
    _ = old.bound_var("dropped", prop)
    _ = new.bound_var("dropped", dprop)
    var base = new._state[].goals[0].frame._context
    var dropped_tip = new._state[].bound_contexts[base]._context
    tx.discard()
    dtx.discard()
    _refused(old, new, "next", prop, dprop, LibErrorKind.KERNEL)
    _ = other.bound_var("replacement", prop)
    _ = dother.bound_var("replacement", dprop)
    var replaced_base = dother._state[].goals[0].frame._context
    assert_equal(dother._state[].bound_contexts[replaced_base]._context, dropped_tip,
                 "a different proof deliberately reuses the dropped numeric context")
    _refused(old, new, "next", prop, dprop, LibErrorKind.KERNEL)
    var before = _BoundState(new)
    var allowance = new.work_remaining()
    var refused = False
    try:
        _ = new.fork(1000000)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "fork must authenticate stored tips instead of reissuing stale rows in its child")
    assert_equal(new.work_remaining(), allowance, "stale fork refusal charges nothing")
    before.unchanged(new)


def _limit_attempt(grant: Optional[UInt64] = None) raises -> UInt64:
    var d = Session.open(_core(), work=100000000)
    var prop = d.prop_type()
    var proof = dag_theorem(d, "bounded", d.true_())
    _ = proof.bound_var("existing", prop)
    var before = _BoundState(proof)
    var saved = d.work_remaining()
    if grant:
        assert_true(grant.value() < saved)
        d.spend(saved - grant.value())
    var start = d.work_remaining()
    var result = Optional[Expr]()
    try:
        result = proof.bound_var("bounded_β", prop)
    except e:
        assert_equal(e.kind, LibErrorKind.LIMIT)
    var cost = start - d.work_remaining()
    d.add_work(saved - d.work_remaining())
    if grant:
        assert_true(not result)
        before.unchanged(proof)
        assert_equal(proof.bound_var("bounded_β", prop).format(), "bounded_β", "same name and type retry")
    else:
        assert_true(Bool(result))
    _check_bound_cost(proof)
    return cost


def _old_limit_attempt(grant: Optional[UInt64] = None) raises -> UInt64:
    var s = Session(work=100000000)
    var prop = s.prop_type()
    var proof = s.theorem("bounded", s.true_())
    _ = proof.bound_var("existing", prop)
    var before = _BoundState(proof)
    var saved = s.work_remaining()
    if grant:
        assert_true(grant.value() < saved)
        s.spend(saved - grant.value())
    var start = s.work_remaining()
    var result = Optional[Expr]()
    try:
        result = proof.bound_var("bounded_β", prop)
    except e:
        assert_equal(e.kind, LibErrorKind.LIMIT)
    var cost = start - s.work_remaining()
    s.add_work(saved - s.work_remaining())
    if grant:
        assert_true(not result)
        before.unchanged(proof)
        assert_equal(proof.bound_var("bounded_β", prop).format(), "bounded_β", "old same-name/type retry")
    else:
        assert_true(Bool(result))
    return cost


def test_finite_limits_and_retry() raises:
    var old_cost = _old_limit_attempt()
    assert_true(old_cost > 2 and old_cost < 1000000)
    var old_grants: List[UInt64] = [0, old_cost // 2, old_cost - 1]
    for grant in old_grants:
        _ = _old_limit_attempt(Optional(grant))
    var cost = _limit_attempt()
    assert_true(cost > 2 and cost < 1000000)
    var grants: List[UInt64] = [0, cost // 2, cost - 1]
    for grant in grants:
        _ = _limit_attempt(Optional(grant))


def test_copy_limits_with_nonempty_templates() raises:
    var s = Session(work=100000000)
    var d = Session.open(_core(), work=100000000)
    var old = s.theorem("copy_limits", s.true_())
    var new = dag_theorem(d, "copy_limits", d.true_())
    var prop = s.prop_type()
    var dprop = d.prop_type()
    for name in ["reserved_template_with_owned_name_bytes_α", "second_template_β"]:
        _ = old.bound_var(name, prop)
        _ = new.bound_var(name, dprop)
    var before = _BoundState(new)
    var start = new.work_remaining()
    _ = new.checkpoint()
    var checkpoint_cost = start - new.work_remaining()
    assert_true(checkpoint_cost > 2 and checkpoint_cost < 4096)
    before.unchanged(new)
    # Every smaller finite allowance includes the cuts inside name-byte copying, not just its first charge.
    # A refused checkpoint must preflight the entire copy and leave the caller's allowance untouched.
    for amount in range(Int(checkpoint_cost)):
        var saved = d.work_remaining()
        var grant = UInt64(amount)
        d.spend(saved - grant)
        var refused = False
        try:
            _ = new.checkpoint()
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        assert_true(refused)
        assert_equal(new.work_remaining(), grant, "checkpoint refusal charges nothing at every partial-copy cut")
        d.add_work(saved - d.work_remaining())
        before.unchanged(new)
        _ = new.checkpoint()
        before.unchanged(new)
    var fork_cost = new.fork_cost()
    assert_true(fork_cost > 1)
    var grants: List[UInt64] = [0, fork_cost - 1]
    for grant in grants:
        var saved = d.work_remaining()
        d.spend(saved - grant)
        var refused = False
        try:
            _ = new.fork(1000000)
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        assert_true(refused)
        assert_equal(new.work_remaining(), grant, "fork preflights the nonempty-map copy without a partial debit")
        d.add_work(saved - d.work_remaining())
        before.unchanged(new)
        var child = new.fork(1000000)
        assert_equal(child.format(), new.format(), "the same source forks after replenishing its allowance")
        assert_equal(len(child._state[].bound_names), 2)
        assert_equal(len(child._state[].bound_contexts), 1)
        _check_bound_cost(child)
    # The published old fork has the same all-or-nothing allowance contract with these owned reservations.
    var old_before = _BoundState(old)
    var old_text = old.format()
    var old_cost = old.fork_cost()
    var old_grants: List[UInt64] = [0, old_cost - 1]
    for grant in old_grants:
        var saved = s.work_remaining()
        s.spend(saved - grant)
        var refused = False
        try:
            _ = old.fork(1000000)
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        assert_true(refused)
        assert_equal(old.work_remaining(), grant)
        s.add_work(saved - s.work_remaining())
        old_before.unchanged(old)
        var child = old.fork(1000000)
        assert_equal(child.format(), old_text)


def test_captured_signature_after_constructive_ac_registration() raises:
    var s = Session(work=100000000)
    var d = Session.open(_core(), work=100000000)
    var syntax = s.proof()
    var x = syntax.bound_var("definition_x", s.prop_type())
    var y = syntax.bound_var("definition_y", s.prop_type())
    var dx = d.bound_var("definition_x", d.prop_type())
    var dy = d.bound_var("definition_y", d.prop_type())
    # The constant-True operation is associative and commutative by checked unfolding; no axiom is introduced.
    var definition = s.define("signature_op", lambda_(x, lambda_(y, s.true_())), transparent=False)
    var ddefinition = d.define("signature_op", dag_lambda(dx, dag_lambda(dy, d.true_())), transparent=False)
    var op = definition.symbol()
    var dop = ddefinition.symbol()
    var assoc = s.theorem("signature_assoc")
    var dassoc = dag_theorem(d, "signature_assoc")
    var xs = assoc.vars("a b c", s.prop_type())
    var dxs = dassoc.vars("a b c", d.prop_type())
    assoc.goal(op(op(xs[0], xs[1]), xs[2]) == op(xs[0], op(xs[1], xs[2])))
    dassoc.goal(dop(dop(dxs[0], dxs[1]), dxs[2]) == dop(dxs[0], dop(dxs[1], dxs[2])))
    _ = assoc.lhs().unfold(definition)
    _ = assoc.rhs().unfold(definition)
    _ = dassoc.lhs().unfold(ddefinition)
    _ = dassoc.rhs().unfold(ddefinition)
    assoc.rfl()
    dassoc.rfl()
    var associative = assoc.finish()
    var dassociative = dassoc.finish()
    var comm = s.theorem("signature_comm")
    var dcomm = dag_theorem(d, "signature_comm")
    var us = comm.vars("a b", s.prop_type())
    var dus = dcomm.vars("a b", d.prop_type())
    comm.goal(op(us[0], us[1]) == op(us[1], us[0]))
    dcomm.goal(dop(dus[0], dus[1]) == dop(dus[1], dus[0]))
    _ = comm.lhs().unfold(definition)
    _ = comm.rhs().unfold(definition)
    _ = dcomm.lhs().unfold(ddefinition)
    _ = dcomm.rhs().unfold(ddefinition)
    comm.rfl()
    dcomm.rfl()
    var commutative = comm.finish()
    var dcommutative = dcomm.finish()
    assert_equal(len(associative.axioms()) + len(commutative.axioms()), 0)
    assert_equal(len(dassociative.axioms()) + len(dcommutative.axioms()), 0)
    var old = s.theorem("captured_signature")
    var new = dag_theorem(d, "captured_signature")
    var frame = new._state[].goals[0].frame
    _ = s.acu_operator(op, None, associative, commutative)
    _ = d.acu_operator(dop, None, dassociative, dcommutative)
    var template = old.bound_var("captured", s.prop_type())
    var dtemplate = new.bound_var("captured", d.prop_type())
    assert_equal(template.format(), dtemplate.format())
    d.require_expression_signature(frame, dtemplate)
    var current = d.bound_var("current_signature", d.prop_type())
    var refused = False
    try:
        d.require_expression_signature(frame, current)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "the control carries the later canonical signature")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
