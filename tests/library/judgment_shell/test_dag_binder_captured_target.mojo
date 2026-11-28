"""Private proof binders retain their captured signature beneath a later independent registration.

Public opening, edited and unchanged body evidence, BinderFocus.finish and parent completion retain S1 under S2.
Final declared-fact dependency assertions stay strict: ambient publication lifting is a separate shared boundary.
"""
from std.testing import TestSuite, assert_equal, assert_true

from judgment_shell import Expr, LibError, LibErrorKind, Proof, Session, Step, TypeExpr, arrow, exists, forall, lambda_
from judgment_shell._dag_binder_congruence import _close_binder_body
from judgment_shell._dag_proof import _DagProof, dag_theorem
from judgment_shell._dag_proof_rules import BinderFocus, _exhausted
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_details import _step_frames
from judgment_shell._ws_handles import Expr, Step, dag_arrow, dag_exists, forall, dag_lambda
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core
from library.support.dag_session_state import _EliminationState


def _old_acu(s: Session, operation: Expr, unit: Expr, kind: TypeExpr, name: String) raises:
    var syntax = s.proof()
    var x = syntax.bound_var(name + ".x", kind)
    var y = syntax.bound_var(name + ".y", kind)
    var z = syntax.bound_var(name + ".z", kind)
    var assoc = s.axiom(name + ".assoc", forall(x, forall(y, forall(z,
        operation(operation(x, y), z) == operation(x, operation(y, z))))))
    var comm = s.axiom(name + ".comm", forall(x, forall(y, operation(x, y) == operation(y, x))))
    var neutral = s.axiom(name + ".unit", forall(x, operation(unit, x) == x))
    _ = s.acu_operator(operation, unit, assoc, comm, neutral)


def _new_acu(d: Session, operation: Expr, unit: Expr, kind: TypeExpr, name: String) raises:
    var x = d.bound_var(name + ".x", kind)
    var y = d.bound_var(name + ".y", kind)
    var z = d.bound_var(name + ".z", kind)
    var assoc = d.axiom(name + ".assoc", forall(x, forall(y, forall(z,
        operation(operation(x, y), z) == operation(x, operation(y, z))))))
    var comm = d.axiom(name + ".comm", forall(x, forall(y, operation(x, y) == operation(y, x))))
    var neutral = d.axiom(name + ".unit", forall(x, operation(unit, x) == x))
    _ = d.acu_operator(operation, unit, assoc, comm, neutral)


@fieldwise_init
struct _Case(Movable):
    var old_session: Session
    var session: Session
    var old: Proof
    var new: _DagProof
    var term: Expr
    var operation: Expr
    var unit: Expr
    var predicate: Expr
    var hypothesis: Step
    var form: Int
    var old_unit: Expr
    var replacement: Expr
    var target: Expr
    var old_equation: Optional[Step]
    var equation: Optional[Step]


def _case(form: Int, universal: Bool = False, edited: Bool = False) raises -> _Case:
    var s = Session(work=100000000)
    var d = Session.open(_core(), work=100000000)
    var T = s.declare_type("T")
    var dt = d.declare_type("T")
    var binary = arrow(T, arrow(T, T))
    var dbinary = dag_arrow(dt, dag_arrow(dt, dt))
    var a = s.symbol("first", binary)
    var da = d.symbol("first", dbinary)
    var b = s.symbol("second", binary)
    var db = d.symbol("second", dbinary)
    var u = s.symbol("first_unit", T)
    var du = d.symbol("first_unit", dt)
    var v = s.symbol("second_unit", T)
    var dv = d.symbol("second_unit", dt)
    var predicate = s.symbol("predicate", arrow(T, s.prop_type()))
    var dpredicate = d.symbol("predicate", dag_arrow(dt, d.prop_type()))
    var P = s.prop("P")
    var dp = d.symbol("P", d.prop_type())
    _old_acu(s, a, u, T, "first")
    _new_acu(d, da, du, dt, "first")
    var old = s.theorem("captured")
    var new = dag_theorem(d, "captured")
    _ = old.given("premise", P)
    var hypothesis = new.given("premise", dp)
    var old_equation: Optional[Step] = None
    var equation: Optional[Step] = None
    if edited:
        # A captured assumption changes a free constant under the binder. It is neither an S2 law nor an
        # equation matching a bound-open occurrence against a free term.
        old_equation = old.given("replace_unit", v == u)
        equation = new.given("replace_unit", dv == du)
    var x = old.bound_var("x", T)
    var dx = new.bound_var("x", dt)
    var raw = b(v, a(u, x))
    var draw = db(dv, da(du, dx))
    var body = raw if form == 0 else predicate(raw)
    var dbody = draw if form == 0 else dpredicate(draw)
    var term = lambda_(x, body) if form == 0 else (forall(x, body) if form == 1 else exists(x, body))
    var dterm = dag_lambda(dx, dbody) if form == 0 else (forall(dx, dbody) if form == 1 else dag_exists(dx, dbody))
    var target = dterm
    var old_target = term
    if edited:
        var changed = b(u, a(u, x))
        var dchanged = db(du, da(du, dx))
        if form != 0:
            changed = predicate(changed)
            dchanged = dpredicate(dchanged)
        old_target = lambda_(x, changed) if form == 0 else (
            forall(x, changed) if form == 1 else exists(x, changed)
        )
        target = dag_lambda(dx, dchanged) if form == 0 else (
            forall(dx, dchanged) if form == 1 else dag_exists(dx, dchanged)
        )
        assert_true(dterm.node() != target.node(), "the edit changes the checked S1 binder")
    if universal:
        old.goal(forall(x, raw == raw))
        new.goal(forall(dx, draw == draw))
    else:
        old.goal(term == old_target)
        new.goal(dterm == target)
    _old_acu(s, b, v, T, "second")
    _new_acu(d, db, dv, dt, "second")
    var later = dag_lambda(dx, dx) if form == 0 else (
        forall(dx, dpredicate(dx)) if form == 1 else dag_exists(dx, dpredicate(dx))
    )
    assert_true(dterm.node() != later.node(), "the captured binder genuinely differs from the S2 normal form")
    return _Case(s^, d^, old^, new^, dterm, db, dv, dpredicate, hypothesis, form,
                 v, du, target, old_equation^, equation^)


def _no_second(step: Step) raises:
    for axiom in step.axioms():
        assert_true(not axiom.startswith("second."), "captured evidence excludes S2 registration laws")


def _parent_complete(mut fixture: _Case, exact: Bool = False) raises:
    var frame = fixture.new._state[].goals[0].frame
    if exact:
        var old_refl = fixture.old.refl(fixture.old.lhs().expression())
        var new_refl = fixture.new.refl(fixture.new.lhs().expression())
        fixture.old.exact(old_refl)
        fixture.new.exact(new_refl)
    else:
        fixture.old.rfl()
        fixture.new.rfl()
    var solution = fixture.new._state[].goals[0].solution.value()
    fixture.session._require_step_scope(solution, frame)
    fixture.session.require_expression_signature(frame, solution.statement())
    assert_equal(solution.statement().node(), fixture.session.equal_at(frame, fixture.term, fixture.target).node(),
                 "parent reconstruction proves the original captured equation")
    _no_second(solution)
    if fixture.equation:
        assert_equal(_step_frames(fixture.session._state[], solution.proof()),
                     _step_frames(fixture.session._state[], fixture.equation.value().proof()),
                     "parent reconstruction retains the exact original equation hypothesis")
    else:
        assert_equal(len(solution.hypotheses()), 0)
    var old_result = fixture.old.finish()
    var result = fixture.new.finish()
    # This intentionally remains active while shared publication lifts captured proofs to ambient S2.
    for axiom in result.axioms():
        assert_true(not axiom.startswith("second."), "final publication must preserve captured dependencies")
    assert_equal(result.format(), old_result.format(), "complete old/new captured theorem")


def _public_binder_kind(form: Int) raises:
    var fixture = _case(form)
    var frame = fixture.new._state[].goals[0].frame
    var old_text = fixture.old.format()
    var text = fixture.new.format()
    var unchanged = _EliminationState(fixture.session)
    var old_refused = False
    try:
        _ = fixture.old.lhs().under("first")
    except e:
        old_refused = e.kind == LibErrorKind.SHAPE
    var refused_name = False
    try:
        _ = fixture.new.lhs().under("first")
    except e:
        refused_name = e.kind == LibErrorKind.SHAPE
    assert_true(old_refused and refused_name, "a captured global name remains reserved")
    unchanged.unchanged(fixture.session)
    var old_body = fixture.old.lhs().under("opened")
    var body = fixture.new.lhs().under("opened")
    var inner = body._data[].frame
    var variable = body.variable()
    var expected = fixture.session.apply_at(inner, fixture.operation, [fixture.unit, variable])
    if form != 0:
        expected = fixture.session.apply_at(inner, fixture.predicate, [expected])
    var ambient = variable if form == 0 else fixture.predicate(variable)
    assert_true(expected.node() != ambient.node())
    assert_equal(body.body().input().node(), expected.node(), "opening substitutes at the captured signature")
    assert_equal(body.body().input().format(), old_body.body().input().format())
    assert_equal(body.body().context().format(), old_body.body().context().format())
    fixture.session.require_expression_signature(inner, body.body().input())
    fixture.session.require_expression_signature(inner, variable)
    var evidence = body.body().evidence()
    fixture.session._require_step_scope(evidence, inner)
    fixture.session.require_expression_signature(inner, evidence.statement())
    assert_equal(len(evidence.hypotheses()), 0, "an unused header premise is not introduced as evidence")
    assert_equal(fixture.old.format(), old_text)
    assert_equal(fixture.new.format(), text, "opening and evidence leave the parent unchanged")
    var old_result = old_body.finish()
    var result = body.finish()
    assert_equal(result.expression().format(), old_result.expression().format())
    assert_equal(result.expression().node(), fixture.term.node(), "closure does not adopt S2 normalization")
    assert_equal(fixture.new.format(), fixture.old.format())
    fixture.session.require_expression_signature(frame, result.expression())
    var transport = fixture.new._state[].goals[0].transport.value()
    fixture.session._require_step_scope(transport, frame)
    for axiom in transport.axioms():
        assert_true(not axiom.startswith("second."), "the later registration is excluded")
    var before = _EliminationState(fixture.session)
    var refused = False
    try:
        _ = body.finish()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    before.unchanged(fixture.session)
    _parent_complete(fixture, exact=form == 1)


def test_public_binder_kinds_at_captured_signature() raises:
    _public_binder_kind(0)


def test_public_forall_completion_at_captured_signature() raises:
    _public_binder_kind(1)


def test_public_exists_completion_at_captured_signature() raises:
    _public_binder_kind(2)


def _edited_binder_kind(form: Int) raises:
    var fixture = _case(form, edited=True)
    var frame = fixture.new._state[].goals[0].frame
    var old_text = fixture.old.format()
    var text = fixture.new.format()
    var old_body = fixture.old.lhs().under("edited")
    var body = fixture.new.lhs().under("edited")
    var transformation = body.body()
    var inner = body._data[].frame
    _ = old_body.body().at(fixture.old_unit).rw(fixture.old_equation.value())
    _ = transformation.at(fixture.unit).rw(fixture.equation.value())
    var expected = fixture.session.apply_at(inner, fixture.operation, [fixture.replacement, body.variable()])
    if form != 0:
        expected = fixture.session.apply_at(inner, fixture.predicate, [expected])
    assert_equal(transformation.output().node(), expected.node())
    assert_true(transformation.input().node() != transformation.output().node(), "a substantive checked edit")
    assert_equal(transformation.output().format(), old_body.body().output().format())
    var old_evidence = old_body.body().evidence()
    var evidence = transformation.evidence()
    assert_equal(evidence.statement().format(), old_evidence.statement().format())
    assert_equal(evidence.statement().node(),
                 fixture.session.equal_at(inner, transformation.input(), transformation.output()).node())
    fixture.session._require_step_scope(evidence, inner)
    fixture.session.require_expression_signature(inner, evidence.statement())
    assert_equal(_step_frames(fixture.session._state[], evidence.proof()),
                 _step_frames(fixture.session._state[], fixture.equation.value().proof()),
                 "edited evidence retains the original captured premise rather than a replacement")
    _no_second(evidence)
    assert_equal(fixture.old.format(), old_text)
    assert_equal(fixture.new.format(), text, "edited body evidence leaves the parent untouched until finish")
    var old_result = old_body.finish()
    var result = body.finish()
    assert_equal(result.expression().node(), fixture.target.node())
    assert_equal(result.expression().format(), old_result.expression().format())
    fixture.session.require_expression_signature(frame, result.expression())
    assert_equal(fixture.new.format(), fixture.old.format())
    var transport = fixture.new._state[].goals[0].transport.value()
    fixture.session._require_step_scope(transport, frame)
    assert_equal(_step_frames(fixture.session._state[], transport.proof()),
                 _step_frames(fixture.session._state[], fixture.equation.value().proof()))
    _no_second(transport)
    _parent_complete(fixture, exact=form == 1)


def test_edited_lambda_evidence_and_completion() raises:
    _edited_binder_kind(0)


def test_edited_forall_evidence_and_completion() raises:
    _edited_binder_kind(1)


def test_edited_exists_evidence_and_completion() raises:
    _edited_binder_kind(2)


def test_intro_var_retains_captured_authored_body() raises:
    var fixture = _case(1, universal=True)
    var old_var = fixture.old.intro_var("opened")
    var variable = fixture.new.intro_var("opened")
    var frame = fixture.new._state[].goals[fixture.new._goal].frame
    assert_equal(variable.format(), old_var.format())
    assert_equal(fixture.new.target().format(), fixture.old.target().format())
    var side = fixture.new.lhs().expression()
    var expected = fixture.session.apply_at(frame, fixture.operation, [fixture.unit, variable])
    assert_equal(side.node(), expected.node())
    assert_true(side.node() != variable.node(), "canonical True does not erase the body's captured authored endpoint")
    fixture.session.require_expression_signature(frame, variable)
    fixture.session.require_expression_signature(frame, side)


def test_direct_closure_retains_hypothesis_and_rejects_escape() raises:
    for form in range(3):
        var fixture = _case(form)
        var parent = fixture.new._state[].goals[0].frame
        var opened = fixture.new.lhs().under("opened")
        var inner = opened._data[].frame
        var input = opened.body().input()
        var reflexive = fixture.session.eq_refl(inner, input)
        var evidence = fixture.session.and_left(fixture.session.and_intro(reflexive, fixture.hypothesis))
        var closed = _close_binder_body(fixture.session, parent, inner, fixture.term, opened.variable(),
                                         input, input, evidence)
        assert_equal(closed[0].node(), fixture.term.node())
        fixture.session._require_step_scope(closed[1], parent)
        fixture.session.require_expression_signature(parent, closed[0])
        assert_equal(_step_frames(fixture.session._state[], closed[1].proof()),
                     _step_frames(fixture.session._state[], fixture.hypothesis.proof()),
                     "even a canonical True body equality retains its original used hypothesis")
        var application = fixture.session.apply_at(inner, fixture.operation, [fixture.unit, opened.variable()])
        var condition = fixture.session.apply_at(inner, fixture.predicate, [application])
        var escape = fixture.session.assume(inner, condition)
        var bad = fixture.session.and_left(fixture.session.and_intro(reflexive, fixture.session.hypothesis(escape)))
        var before = _EliminationState(fixture.session)
        var tx = fixture.session.transaction()
        var refused = False
        try:
            _ = _close_binder_body(fixture.session, parent, inner, fixture.term, opened.variable(), input, input, bad)
        except e:
            assert_equal(e.kind, LibErrorKind.KERNEL, e.message)
            refused = True
        tx.discard()
        assert_true(refused, "a hypothesis below the binder cannot escape its eigenvariable closure")
        before.unchanged(fixture.session)
        _ = opened.finish()


def _limit_trial(closing: Bool, grant: Optional[UInt64] = None) raises -> UInt64:
    var fixture = _case(1)
    var focus = fixture.new.lhs()
    var opened = Optional[BinderFocus]()
    if closing:
        opened = focus.under("bounded")
    var text = fixture.new.format()
    var revision = fixture.new._state[].goals[0].revision
    var identities = fixture.session._state[].proofs
    var local_names = len(fixture.new._state[].local_names)
    var before = _EliminationState(fixture.session)
    var saved = fixture.session.work_remaining()
    if grant:
        assert_true(grant.value() < saved)
        fixture.session.spend(saved - grant.value())
    var start = fixture.session.work_remaining()
    var succeeded = False
    try:
        if closing:
            _ = opened.value().finish()
        else:
            _ = focus.under("bounded")
        succeeded = True
    except e:
        assert_true(_exhausted(e), e.message)
    var cost = start - fixture.session.work_remaining()
    fixture.session.add_work(saved - fixture.session.work_remaining())
    if grant:
        assert_true(not succeeded, "an insufficient independently measured allowance refuses")
        before.unchanged(fixture.session)
        assert_equal(fixture.new.format(), text)
        assert_equal(fixture.new._state[].goals[0].revision, revision)
        assert_equal(len(fixture.new._state[].local_names), local_names)
        assert_equal(fixture.session._state[].proofs, identities)
        if closing:
            assert_true(not opened.value()._data[].finished)
            var result = opened.value().finish()
            assert_equal(result.expression().node(), fixture.term.node(), "same opened handle retries at S1")
        else:
            var retry = focus.under("bounded")
            fixture.session.require_expression_signature(retry._data[].frame, retry.body().input())
    else:
        assert_true(succeeded)
    return cost


def test_captured_open_and_close_limits() raises:
    for closing in [False, True]:
        var cost = _limit_trial(closing)
        assert_true(cost > 2 and cost < 10000000)
        var grants: List[UInt64] = [0, cost // 2, cost - 1]
        for grant in grants:
            _ = _limit_trial(closing, Optional(grant))


def _completion_stage(mut fixture: _Case, body: BinderFocus, stage: Int) raises LibError:
    if stage == 0:
        _ = body.body().evidence()
    elif stage == 1:
        _ = body.finish()
    else:
        fixture.new.rfl()


def _edited_limit_trial(stage: Int, grant: Optional[UInt64] = None) raises -> UInt64:
    var fixture = _case(1, edited=True)
    var body = fixture.new.lhs().under("bounded_edit")
    var transformation = body.body()
    _ = transformation.at(fixture.unit).rw(fixture.equation.value())
    if stage == 2:
        _ = body.finish()
    var text = fixture.new.format()
    var revision = fixture.new._state[].goals[0].revision
    var status = fixture.new._state[].goals[0].status
    var parent_frame = fixture.new._state[].goals[0].frame.context()
    var body_revision = transformation._proof[].goals[0].revision
    var body_output = transformation.output().node()
    var body_transport = transformation._proof[].goals[0].transport.value().proof()
    var finished = body._data[].finished
    var identities = fixture.session._state[].proofs
    var local_names = len(fixture.new._state[].local_names)
    var before = _EliminationState(fixture.session)
    var saved = fixture.session.work_remaining()
    var withheld: UInt64 = 0
    if grant:
        assert_true(grant.value() < saved)
        withheld = saved - grant.value()
        fixture.session.spend(withheld)
    var start = fixture.session.work_remaining()
    var succeeded = False
    try:
        _completion_stage(fixture, body, stage)
        succeeded = True
    except e:
        assert_true(_exhausted(e), e.message)
    var cost = start - fixture.session.work_remaining()
    fixture.session.add_work(withheld)
    assert_equal(fixture.session.work_remaining(), saved - cost, "spent work is not refunded")
    if grant:
        assert_true(not succeeded, "a short independently measured edited-completion allowance refuses")
        before.unchanged(fixture.session)
        assert_equal(fixture.new.format(), text)
        assert_equal(fixture.new._state[].goals[0].revision, revision)
        assert_equal(fixture.new._state[].goals[0].status, status)
        assert_equal(fixture.new._state[].goals[0].frame.context(), parent_frame)
        assert_equal(len(fixture.new._state[].local_names), local_names)
        assert_equal(fixture.session._state[].proofs, identities)
        assert_equal(body._data[].finished, finished)
        assert_equal(transformation._proof[].goals[0].revision, body_revision)
        assert_equal(transformation.output().node(), body_output)
        assert_equal(transformation._proof[].goals[0].transport.value().proof(), body_transport)
        _completion_stage(fixture, body, stage)
    else:
        assert_true(succeeded)
    var frame = fixture.new._state[].goals[0].frame
    if stage == 0:
        var evidence = transformation.evidence()
        fixture.session._require_step_scope(evidence, body._data[].frame)
        _no_second(evidence)
        assert_equal(_step_frames(fixture.session._state[], evidence.proof()),
                     _step_frames(fixture.session._state[], fixture.equation.value().proof()))
    elif stage == 1:
        assert_true(body._data[].finished)
        assert_equal(fixture.new.lhs().expression().node(), fixture.target.node())
        _no_second(fixture.new._state[].goals[0].transport.value())
    else:
        var solution = fixture.new._state[].goals[0].solution.value()
        fixture.session._require_step_scope(solution, frame)
        fixture.session.require_expression_signature(frame, solution.statement())
        _no_second(solution)
        assert_equal(_step_frames(fixture.session._state[], solution.proof()),
                     _step_frames(fixture.session._state[], fixture.equation.value().proof()))
    return cost


def test_edited_evidence_close_and_parent_limits() raises:
    for stage in range(3):
        var cost = _edited_limit_trial(stage)
        assert_true(cost > 2 and cost < 10000000)
        var grants: List[UInt64] = [0, cost // 2, cost - 1]
        for grant in grants:
            _ = _edited_limit_trial(stage, Optional(grant))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
