"""Proof header parameters preserve declaration order, rigid scope and atomic batches.

The old authoring API independently supplies the completed statement/display oracle. Named completion keeps
unused parameters; forward completion keeps used parameters, including occurrences erased by canonical beta
reduction. Insufficient allowance preserves every header entry/name/frame and permits retry (G9, LG6).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import LibErrorKind, Session, lambda_
from judgment_shell._ws_handles import Expr, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_proof, dag_theorem
from judgment_shell._dag_proof_rules import _exhausted


def _bank(mut bank: DagBank, mut writer: ArcPointer[DagWriter]) raises:
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(writer[], budget)
    var view = writer[].view()
    var top = view.top()
    var scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_theory(view, view.theory_mark(), top, Budget(UInt64.MAX), scratch)
    _ = bank.submit(verdict^.take())
    var checked = bank.check_view()
    var local = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var rows = check_dag_chunk(DagCheckView(checked), Chunk(0, top), Budget(UInt64.MAX), local)
    _ = bank.submit(rows_verdict(checked, rows))


def test_named_headers() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var t = s.declare_type("T")
    var dt = d.declare_type("T")
    var old = s.theorem("interleaved")
    var new = dag_theorem(d, "interleaved")
    var x = old.var("x", t)
    var dx = new.var("x", dt)
    var props = old.props("P\tQ")
    var dprops = new.props("P\tQ")
    assert_equal(len(dprops), 2)
    assert_equal(dprops[0].format(), "P")
    assert_equal(dprops[1].format(), "Q")
    _ = old.given("premise", props[0])
    _ = new.given("premise", dprops[0])
    var tail = old.vars("y z", t)
    var dtail = new.vars("y z", dt)
    assert_equal(tail[0].format(), dtail[0].format())
    assert_equal(tail[1].format(), dtail[1].format())
    old.goal(x == x)
    new.goal(dx == dx)
    assert_equal(old.current_goal().format(), new.current_goal().format(), "header inspection preserves order")
    old.rfl()
    new.rfl()
    var fact = old.finish()
    var dfact = new.finish()
    assert_equal(fact.format(), dfact.format(), "named completion keeps unused variables and premises in order")
    assert_equal(fact.statement().format(), d.cite(dfact).statement().format())

    # Names belong to a proof header, rather than the session-wide construction-variable namespace.
    var again = dag_theorem(d, "again")
    var another_x = again.var("x", dt)
    again.goal(another_x == another_x)
    again.rfl()
    _ = again.finish()

    var generic = s.theorem("generic")
    var dgeneric = dag_theorem(d, "generic")
    var a = generic.type_var("A")
    var da = dgeneric.type_var("A")
    var v = generic.var("v", a)
    var dv = dgeneric.var("v", da)
    generic.goal(v == v)
    dgeneric.goal(dv == dv)
    generic.rfl()
    dgeneric.rfl()
    var g = generic.finish()
    var dg = dgeneric.finish()
    assert_equal(g.format(), dgeneric.format_fact(dg), "own rigid type parameters are accepted and displayed")


def test_forward_parameters() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var old = s.proof()
    var new = dag_proof(d)
    _ = old.prop("unused_before")
    _ = new.prop("unused_before")
    var p = old.prop("p")
    var dp = new.prop("p")
    _ = old.prop("unused_after")
    _ = new.prop("unused_after")
    var template = s.proof()
    var b = template.bound_var("b", s.prop_type())
    var db = d.bound_var("b", d.prop_type())
    var erased = lambda_(b, s.true_())(p)
    var derased = dag_lambda(db, d.true_())(dp)
    var result = old.finish(old.refl(erased))
    var dresult = new.finish(new.refl(derased))
    assert_equal(result.format(), dresult.format(), "authored beta-erased variable remains quantified")
    assert_true(dresult.statement().format().startswith("∀p:Prop."))
    assert_true(dresult.statement().format().find("unused") < 0)

    var premise = s.proof()
    var dpremise = dag_proof(d)
    var q = premise.prop("q")
    var dq = dpremise.prop("q")
    var h = premise.assume(lambda_(b, s.true_())(q))
    var dh = dpremise.assume(dag_lambda(db, d.true_())(dq))
    var proved = premise.finish(h)
    var dproved = dpremise.finish(dh)
    assert_equal(proved.format(), dproved.format(), "used premise's authored variables remain quantified")
    assert_true(dproved.statement().format().startswith("∀q:Prop."))
    _ = template^


def test_header_refusals() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    _ = d.symbol("Global", d.prop_type())
    var proof = dag_theorem(d, "names")
    var rows = d._state[].ws[][].view().top()
    var frame = proof._state[].goals[0].frame.context()
    for names in [String(""), String(" \t"), String("u u"), String("u Prop"), String("u Global")]:
        var refused = False
        try:
            _ = proof.props(names)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, String("invalid batch: ", names))
        assert_equal(len(proof._state[].header), 0)
        assert_equal(len(proof._state[].entries), 0)
        assert_equal(len(proof._state[].names), 0)
        assert_equal(proof._state[].goals[0].frame.context(), frame)
        assert_equal(d._state[].ws[][].view().top(), rows)
    var u = proof.prop("u")
    proof.goal(u == u)
    var refused = False
    try:
        _ = proof.prop("late")
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "goal freezes the header")
    proof.rfl()
    _ = proof.finish()

    var owner = dag_theorem(d, "owner")
    var a = owner.type_var("A")
    var other = dag_theorem(d, "other")
    rows = d._state[].ws[][].view().top()
    refused = False
    try:
        _ = other.var("foreign_scope", a)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "type parameter of another proof is refused")
    assert_equal(d._state[].ws[][].view().top(), rows)
    assert_equal(len(other._state[].header), 0)

    var hidden = dag_theorem(d, "hidden")
    var late = d.declare_type("Late")
    rows = d._state[].ws[][].view().top()
    refused = False
    try:
        _ = hidden.var("not_visible", late)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "new type declaration is absent from the captured header theory")
    assert_equal(d._state[].ws[][].view().top(), rows)
    assert_equal(len(hidden._state[].header), 0)

    var checkpoint = d.snapshot()
    var stale = d.declare_type("Dropped")
    d.checkout(checkpoint)
    rows = d._state[].ws[][].view().top()
    refused = False
    try:
        _ = hidden.var("stale", stale)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "stale type is refused")
    assert_equal(d._state[].ws[][].view().top(), rows)
    var foreign = Session._over(bank, view, 0, view.top())
    refused = False
    try:
        _ = hidden.var("foreign", foreign.prop_type())
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "foreign type is refused")
    assert_equal(len(hidden._state[].header), 0)


def test_batch_exhaustion() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var proof = dag_theorem(d, "bounded")
    var kind = d.prop_type()
    var rows = d._state[].ws[][].view().top()
    var frame = proof._state[].goals[0].frame.context()
    var succeeded = False
    var made = List[Expr]()
    # A finite sweep reaches the first sufficient allowance, checking every earlier publication boundary.
    for allowance in range(10000):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var exhausted = False
        var message = String()
        try:
            made = proof.vars("P Q", kind)
            succeeded = True
        except e:
            exhausted = _exhausted(e)
            message = String(e)
        d._state[].budget.remaining = 1000000
        if succeeded:
            break
        assert_true(exhausted, String("expected exhaustion at ", allowance, ": ", message))
        assert_equal(len(proof._state[].header), 0)
        assert_equal(len(proof._state[].entries), 0)
        assert_equal(len(proof._state[].names), 0)
        assert_equal(proof._state[].goals[0].frame.context(), frame)
        assert_equal(d._state[].ws[][].view().top(), rows)
        assert_true(proof._state[].header_open)
    assert_true(succeeded, "bounded sweep reaches successful atomic batch")
    assert_equal(len(proof._state[].header), 2)
    var p = made[0]
    proof.goal(p == p)
    assert_equal(proof.variable("P").format(), "P", "header variables remain inspectable after the goal")
    proof.rfl()
    rows = d._state[].ws[][].view().top()
    var before = proof.format()
    succeeded = False
    for allowance in range(10000):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var exhausted = False
        var message = String()
        try:
            _ = proof.finish()
            succeeded = True
        except e:
            exhausted = _exhausted(e)
            message = String(e)
        d._state[].budget.remaining = 1000000
        if succeeded:
            break
        assert_true(exhausted, String("expected finish exhaustion at ", allowance, ": ", message))
        assert_equal(proof.format(), before)
        assert_equal(d._state[].ws[][].view().top(), rows)
        assert_true(not proof._state[].finished)
        assert_true("bounded" not in d._state[].tables.names)
    assert_true(succeeded, "bounded sweep reaches successful quantified completion")


def main() raises:
    test_named_headers()
    test_forward_parameters()
    test_header_refusals()
    test_batch_exhaustion()
    print("DAG proof header tests passed")
