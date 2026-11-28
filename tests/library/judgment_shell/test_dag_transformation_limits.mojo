"""Every short metadata allowance preserves a transformation's captured state and permits retry (G9/LG5).

The construction engine has ample work; this fixture sweeps the authoring allowance as the existing rewrite
fixtures do. The fixed bound makes a failure to complete visible. It does not assert an old/new unit count.
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell._ws_handles import Expr, Step
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import _DagProof, dag_theorem
from judgment_shell._dag_proof_rules import _exhausted
from judgment_shell._dag_transformation import Transformation
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _sweep_factory(d: Session, proof: _DagProof, input: Expr) raises -> Transformation:
    var original = proof.format()
    var rows = _rows(d)
    var identities = d._state[].proofs
    for allowance in range(10000):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var result = Optional[Transformation]()
        var exhausted = False
        var failure = String()
        try:
            result = proof.transform(input)
        except e:
            exhausted = _exhausted(e)
            failure = e.message
        d._state[].budget.remaining = 10000000
        if result:
            assert_true(allowance > 0, "capture consumes bounded work")
            assert_equal(d._state[].proofs, identities + 1, "only successful capture allocates a proof identity")
            assert_equal(proof.format(), original)
            return result.take()
        assert_true(exhausted, String("capture refused other than exhaustion at ", allowance, ": ", failure))
        assert_equal(_rows(d), rows, "failed capture leaves no row")
        assert_equal(d._state[].proofs, identities, "failed capture consumes no draft identity")
        assert_equal(proof.format(), original, "failed capture leaves the parent unchanged")
    raise Error("transformation capture exceeded the fixture's finite allowance sweep")


def _sweep_evidence(d: Session, change: Transformation, premise: Step, operation: Int) raises -> Step:
    var context = change.context().format()
    var revision = change._proof[].goals[0].revision
    var endpoint = change.output().format()
    var focus = change.focus()
    var rows = _rows(d)
    for allowance in range(10000):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var result = Optional[Step]()
        var exhausted = False
        var failure = String()
        try:
            if operation == 0:
                result = change.evidence()
            elif operation == 1:
                result = change.apply(premise)
            else:
                result = change.use(premise)
        except e:
            exhausted = _exhausted(e)
            failure = e.message
        d._state[].budget.remaining = 10000000
        if result:
            assert_true(allowance > 0, "the operation consumes bounded work")
            assert_equal(change._proof[].goals[0].revision, revision)
            assert_equal(change.context().format(), context)
            return result.take()
        assert_true(exhausted, String("operation ", operation, " at ", allowance, ": ", failure))
        assert_equal(_rows(d), rows, "failed evidence operation leaves no row")
        assert_equal(change._proof[].goals[0].revision, revision)
        assert_equal(change.context().format(), context, "failure preserves the captured context")
        assert_equal(change.output().format(), endpoint, "failure preserves the endpoint")
        assert_equal(focus.expression().format(), endpoint, "existing selections remain live for retry")
    raise Error("transformation evidence exceeded the fixture's finite allowance sweep")


def test_transformation_limits() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var parent = dag_theorem(d, "bounded")
    var pq = parent.given("pq", P == Q)
    var hp = parent.given("hp", P)
    parent.goal(Q)
    var change = _sweep_factory(d, parent, P)
    _ = change.focus().rw(pq)
    var original = parent.format()
    var equality = _sweep_evidence(d, change, hp, 0)
    assert_equal(equality.statement().format(), "P = Q")
    var applied = _sweep_evidence(d, change, hp, 1)
    assert_equal(applied.statement().format(), "Q")
    assert_equal(_sweep_evidence(d, change, hp, 2).statement().format(), "P")
    assert_equal(parent.format(), original, "all retries leave the enclosing proof untouched")
    parent.exact(applied)
    var theorem = parent.finish()
    assert_equal(len(theorem.axioms()), 0)
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
