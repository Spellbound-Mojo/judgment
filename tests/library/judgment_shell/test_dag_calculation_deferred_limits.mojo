"""Finite allowance sweeps keep deferred chains, exact goal handles, and checked reconstruction atomic."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibError, LibErrorKind
from judgment_shell._ws_handles import Expr, Step
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import Calculation, Goal, _DagProof, dag_theorem
from library.support.dag_identity import checked_bank


def _draft(proof: _DagProof) -> List[Tuple[Int, UInt64]]:
    var result = List[Tuple[Int, UInt64]]()
    for goal in proof._state[].goals:
        result.append((goal.status, goal.revision))
    return result^


def _attempt(mut chain: Calculation, goal: Goal, value: Expr, reason: Step,
             operation: Int) raises LibError:
    if operation == 0:
        _ = chain.step("third α", to=value)
    elif operation == 1:
        _ = chain.obligations()
    elif operation == 2:
        _ = chain.select("claim")
    elif operation == 3:
        _ = chain.select([String("first"), String("claim"), String("claim")])
    elif operation == 4:
        _ = chain.select(goal)
    elif operation == 5:
        _ = chain.format()
    elif operation == 6:
        _ = chain.finish()
    elif operation == 7:
        chain.eq(value, using=reason, label="checked after pending")
    else:
        chain.change(value, label="convert after pending")


def _sweep(operation: Int) raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var proof = dag_theorem(d, "bounded")
    var A = proof.type_var("A")
    var x = proof.var("x", A)
    _ = proof.given("header", x == x)
    proof.goal(x == x)
    var reason = proof.refl(x)
    var chain = proof.calc(x)
    var first = chain.step("first", to=x)
    var claim = first.have("claim", x == x)
    claim.sorry()
    first.rfl()
    var second = chain.step("second", to=x)
    second.sorry()
    var captured = second.current_goal()
    if operation == 6:
        claim.resume()
        claim.rfl()
        second.resume()
        second.rfl()
    var parent_text = proof.format()
    var first_text = first.format()
    var second_text = second.format()
    var trace = chain.format()
    var parent_draft = _draft(proof)
    var first_draft = _draft(first)
    var second_draft = _draft(second)
    var first_selected = first._goal
    var second_selected = second._goal
    var count = len(chain._data._steps)
    var identities = d._state[].proofs
    var rows = d._state[].ws[][].view().top()
    var theory = d._state[].engine.theory
    var names = len(d._state[].tables.names)
    var metadata = d._state[].tables.header_params.size()
    var first_entries = len(first._state[].entries)
    var first_names = len(first._state[].local_names)
    var first_labels = len(first._state[].goal_labels)
    var succeeded = False
    var refusals = 0
    var retained_work = False
    # Every operation gets a fresh fixture. Within it, increasing allowances retry the same unchanged handles;
    # no exact threshold is inferred from a warmed cache, and the finite bound must contain a success.
    for allowance in range(8192):
        d._state[].budget.remaining = UInt64(allowance)
        var exhausted = False
        try:
            _attempt(chain, captured, x, reason, operation)
            succeeded = True
        except e:
            exhausted = e.kind == LibErrorKind.LIMIT
        var remaining = d._state[].budget.remaining
        assert_true(remaining <= UInt64(allowance), "failure cannot reset the caller's allowance")
        d._state[].budget.remaining = 10000000
        if succeeded:
            break
        refusals += 1
        retained_work = retained_work or remaining < UInt64(allowance)
        assert_true(exhausted, "all short-budget refusals preserve the direct LIMIT kind")
        assert_equal(d._state[].ws[][].view().top(), rows)
        assert_equal(d._state[].engine.theory, theory)
        assert_equal(len(d._state[].tables.names), names)
        assert_equal(d._state[].tables.header_params.size(), metadata)
        assert_equal(d._state[].proofs, identities, "failed append never publishes a nested proof identity")
        assert_equal(len(chain._data._steps), count)
        assert_equal(chain.current().node(), x.node())
        assert_equal(chain.format(), trace)
        assert_equal(proof.format(), parent_text)
        assert_equal(first.format(), first_text)
        assert_equal(second.format(), second_text)
        assert_true(_draft(proof) == parent_draft)
        assert_true(_draft(first) == first_draft)
        assert_true(_draft(second) == second_draft)
        assert_equal(first._goal, first_selected)
        assert_equal(second._goal, second_selected)
        assert_equal(len(first._state[].entries), first_entries)
        assert_equal(len(first._state[].local_names), first_names)
        assert_equal(len(first._state[].goal_labels), first_labels)
        assert_true(not first._state[].finished and not second._state[].finished)
        assert_equal(captured.status(), "deferred", "captured metadata is not rewritten by a failed query")
    assert_true(refusals > 0 and retained_work, "the sweep reaches partial work and does not refund it")
    assert_true(succeeded, "the same operation must succeed within the finite allowance bound")
    assert_equal(proof.format(), parent_text, "even successful chain operations leave their parent untouched")
    assert_equal(first._goal, first_selected)
    assert_equal(second._goal, second_selected)
    assert_true(not chain._data._steps[0].reason and not chain._data._steps[1].reason,
                "inspection and finish never replace a draft with cached evidence")
    var goals = chain.obligations()
    for goal in goals:
        var selected = chain.select(goal)
        if goal.status() == "deferred":
            selected.resume()
        selected.rfl()
    var result = chain.finish()
    assert_equal(result.statement().node(), (x == x).node())
    assert_equal(len(result.axioms()), 0)
    proof.exact(result)
    _ = proof.finish()


def test_deferred_calculation_limits() raises:
    for operation in range(9):
        _sweep(operation)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
