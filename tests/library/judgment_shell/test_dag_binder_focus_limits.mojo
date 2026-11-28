"""Every insufficient allowance leaves a scoped binder operation retryable on the same parent/body handles."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell._ws_handles import forall
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import _DagProof, dag_theorem
from judgment_shell._dag_proof_rules import BinderFocus, Focus, _exhausted
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _open_sweep(d: Session, parent: _DagProof) raises -> BinderFocus:
    var before = parent.format()
    var focus = parent.lhs()
    var original = focus.expression().format()
    var rows = _rows(d)
    var identities = d._state[].proofs
    var names = len(parent._state[].local_names)
    for allowance in range(20000):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var opened = Optional[BinderFocus]()
        var exhausted = False
        var message = String()
        try:
            opened = focus.under("z")
        except e:
            exhausted = _exhausted(e)
            message = e.message
        d._state[].budget.remaining = 10000000
        assert_equal(parent.format(), before)
        assert_equal(focus.expression().format(), original)
        assert_equal(len(parent._state[].local_names), names, "opening reserves no parent name")
        if opened:
            assert_true(allowance > 0)
            assert_equal(d._state[].proofs, identities + 1)
            return opened.take()
        assert_true(exhausted, String("under allowance ", allowance, ": ", message))
        assert_equal(_rows(d), rows, "failed opening restores every checked row")
        assert_equal(d._state[].proofs, identities, "failed opening consumes no proof identity")
    raise Error("binder opening exceeded its finite allowance sweep")


def _finish_sweep(d: Session, parent: _DagProof, opened: BinderFocus) raises -> Focus:
    var before = parent.format()
    var parent_focus = parent.lhs()
    var parent_expression = parent_focus.expression().format()
    var body = opened.body()
    var body_focus = body.focus()
    var endpoint = body.output().format()
    var context = body.context().format()
    var revision = body._proof[].goals[0].revision
    var rows = _rows(d)
    for allowance in range(20000):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var finished = Optional[Focus]()
        var exhausted = False
        var message = String()
        try:
            finished = opened.finish()
        except e:
            exhausted = _exhausted(e)
            message = e.message
        d._state[].budget.remaining = 10000000
        assert_equal(body.output().format(), endpoint)
        assert_equal(body.context().format(), context)
        assert_equal(body._proof[].goals[0].revision, revision)
        assert_equal(body_focus.expression().format(), endpoint, "closing does not revise the independent body")
        if finished:
            assert_true(allowance > 0)
            assert_true(opened._data[].finished)
            return finished.take()
        assert_true(exhausted, String("finish allowance ", allowance, ": ", message))
        assert_equal(_rows(d), rows, "failed finish restores every attempted checked row")
        assert_equal(parent.format(), before)
        assert_equal(parent_focus.expression().format(), parent_expression)
        assert_true(not opened._data[].finished, "the same opened handle remains retryable")
    raise Error("binder closure exceeded its finite allowance sweep")


def test_binder_limits_after_body_edit() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var A = d.declare_type("A")
    var a = d.symbol("a", A)
    var b = d.symbol("b", A)
    var x = d.bound_var("x", A)
    var z = d.bound_var("z", A)
    var parent = dag_theorem(d, "bounded_binder")
    var ab = parent.given("ab", a == b)
    var left = forall(x, (x == a) & forall(z, z == z))
    var right = forall(x, (x == b) & forall(z, z == z))
    parent.goal(left == right)
    var opened = _open_sweep(d, parent)
    assert_true(opened.body().input().format().find("z_1") >= 0,
                "opening freshens a nested authored binder even when its equation is erased")
    _ = opened.body().at(a).rw(ab)
    var result = _finish_sweep(d, parent, opened)
    assert_equal(result.expression().node(), right.node())
    parent.rfl()
    assert_equal(len(parent.finish().axioms()), 0)
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
