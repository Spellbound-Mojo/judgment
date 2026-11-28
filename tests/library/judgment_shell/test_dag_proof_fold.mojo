"""Local-definition folding: checked equality, original outermost occurrences, opaque binders and atomic refusal.

The maintained old authoring API and literal expected expressions are independent oracles. Every insufficient
allowance preserves the draft, selection and bank rows, including failures after an earlier replacement (G9).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import Session, lambda_
from judgment_shell._ws_handles import Expr, dag_arrow, forall, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import _DagProof, dag_theorem
from judgment_shell._dag_proof_rules import Focus, _exhausted
from judgment_shell.errors import LibErrorKind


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


def test_fold_parity() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var p = s.prop("P")
    var dp = d.symbol("P", d.prop_type())
    var old = s.theorem("folded", (p & p) == (p & p))
    var new = dag_theorem(d, "folded", (dp & dp) == (dp & dp))
    var k = old.define("k", p)
    var dk = new.define("k", dp)
    var prior = new.lhs()
    _ = old.lhs().fold(k, all=True)
    var refreshed = prior.fold(dk, all=True)
    assert_equal(refreshed.expression().format(), (dk & dk).format(), "both original occurrences folded")
    assert_equal(old.format(), new.format(), "same rewritten goal")
    var refused = False
    try:
        _ = prior.expression()
    except:
        refused = True
    assert_true(refused, "successful fold invalidates earlier selections")
    _ = old.rhs().at(p, occurrence=1).fold(k)
    _ = new.rhs().at(dp, occurrence=1).fold(dk)
    _ = old.rhs().at(p).fold(k)
    _ = new.rhs().at(dp).fold(dk)
    old.rfl()
    new.rfl()
    assert_equal(old.finish().format(), new.finish().format(), "checked reconstruction eliminates the local symbol")

    var t = d.declare_type("T")
    var a = d.symbol("a", t)
    var f = d.symbol("f", dag_arrow(t, t))
    var application = dag_theorem(d, "function_position", f(a) == f(a))
    var alias = application.define("alias", f)
    var folded = application.lhs().fold(alias, all=True)
    assert_equal(folded.expression().format(), alias(a).format(), "function positions are authored occurrences")
    _ = application.rhs().fold(alias, all=True)
    application.rfl()
    _ = application.finish()


def test_binder_and_refusals() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("P", d.prop_type())
    var q = d.symbol("Q", d.prop_type())
    var x = d.bound_var("x", d.prop_type())
    var universal = forall(x, p)
    var proof = dag_theorem(d, "opaque_binder", universal == universal)
    var alias = proof.define("alias", p)
    var focus = proof.lhs()
    var before = proof.format()
    var rows = d._state[].ws[][].view().top()
    var code = String()
    try:
        _ = focus.fold(alias, all=True)
    except e:
        code = String(e.kind)
    assert_equal(code, "NO_MATCH", "hidden binder occurrences are not eligible")
    assert_equal(proof.format(), before)
    assert_equal(d._state[].ws[][].view().top(), rows)
    assert_equal(focus.expression().format(), universal.format(), "failed selection remains usable")
    var whole = proof.define("whole", universal)
    _ = proof.lhs().fold(whole, all=True)
    _ = proof.rhs().fold(whole)
    proof.rfl()
    _ = proof.finish()

    var plain = dag_theorem(d, "no_match", q == q)
    var unavailable = plain.define("other", p)
    var selected = plain.lhs()
    before = plain.format()
    rows = d._state[].ws[][].view().top()
    for all in [False, True]:
        code = String()
        try:
            _ = selected.fold(unavailable, all=all)
        except e:
            code = String(e.kind)
        assert_equal(code, "NO_MATCH")
        assert_equal(plain.format(), before)
        assert_equal(d._state[].ws[][].view().top(), rows)
        assert_equal(selected.expression().format(), q.format())
    code = String()
    try:
        _ = selected.fold(q)
    except e:
        code = String(e.kind)
    assert_equal(code, "SHAPE", "a global symbol is not a local definition")
    plain.rfl()
    _ = plain.finish()


def test_fold_exhaustion() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("P", d.prop_type())
    var proof = dag_theorem(d, "atomic_folds", (p & p) == (p & p))
    var alias = proof.define("alias", p)
    var selected = proof.lhs()
    var before = proof.format()
    var rows = d._state[].ws[][].view().top()
    var original = selected.expression().format()
    # Finite allowance sweep: the first successful checked operation ends it; the explicit upper bound also
    # makes an accidentally nonterminating operation a test failure rather than an unbounded oracle.
    var succeeded = False
    for allowance in range(10000):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var error = String()
        var exhausted = False
        try:
            _ = selected.fold(alias, all=True)
            succeeded = True
        except e:
            error = String(e)
            exhausted = _exhausted(e)
        d._state[].budget.remaining = 1000000
        if succeeded:
            break
        assert_true(exhausted, String("expected LIMIT at ", allowance, ": ", error))
        assert_equal(proof.format(), before, "failed batch preserves the goal")
        assert_equal(d._state[].ws[][].view().top(), rows, "failed batch preserves rows")
        assert_equal(selected.expression().format(), original, "failed batch preserves selection version")
    assert_true(succeeded, "bounded allowance sweep reaches a successful fold")
    _ = proof.rhs().fold(alias, all=True)
    proof.rfl()
    _ = proof.finish()


def test_original_outermost_matches() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("P", d.prop_type())
    var x = d.bound_var("x", d.prop_type())
    var identity = dag_lambda(x, x)
    var original = identity(p) & p
    assert_equal(identity(p).node(), p.node(), "the application and its argument overlap canonically")
    var proof = dag_theorem(d, "outermost", original == original)
    var named = proof.define("named", p)
    var right = proof.rhs().expression()
    var lhs = proof.lhs().fold(named, all=True)
    assert_equal(lhs.expression().format(), "named ∧ named", "the outer match hides its original descendants")
    assert_equal(proof.rhs().expression().format(), right.format(), "the selected side bounds the pass")
    # The old implementation independently establishes the same authored replacement rather than preserving λx.x.
    var old_session = Session()
    var op = old_session.prop("P")
    var old = old_session.theorem("outermost")
    var ox = old.bound_var("x", old_session.prop_type())
    var before = lambda_(ox, ox)(op) & op
    old.goal(before == before)
    var old_named = old.define("named", op)
    _ = old.lhs().fold(old_named, all=True)
    assert_equal(proof.format(), old.format(), "same original outermost occurrences as the old API")
    _ = proof.rhs().fold(named, all=True)
    _ = old.rhs().fold(old_named, all=True)
    proof.rfl()
    old.rfl()
    var theorem = proof.finish()
    assert_equal(theorem.format(), old.finish().format(), "the original beta expression is reconstructed")
    assert_equal(len(theorem.axioms()), 0, "local folding adds no axiom")
    _ = bank.committed()


def test_revision_capacity() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("P", d.prop_type())
    for which in range(3):
        var proof = dag_theorem(d, String("capacity_", which), (p & p) == (p & p))
        var named = proof.define("named", p)
        var goal = proof._goal
        var original_revision = proof._state[].goals[goal].revision
        # A two-occurrence fold also refuses when one increment would fit but the complete batch would not.
        var capacity = UInt64.MAX - UInt64(1) if which == 2 else UInt64.MAX
        proof._state[].goals[goal].revision = capacity
        var selected = proof.lhs().at(p, occurrence=1) if which == 0 else proof.lhs()
        var before = proof.format()
        var expression = selected.expression().format()
        var rows = d._state[].ws[][].view().top()
        var got = -1
        try:
            _ = selected.fold(named, all=which != 0)
        except e:
            got = Int(e.kind.code)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "selection revisions cannot wrap")
        assert_equal(proof._state[].goals[goal].revision, capacity, "failed fold preserves the exact revision")
        assert_equal(proof.format(), before, "failed capacity check preserves the target")
        assert_equal(selected.expression().format(), expression, "failed capacity check preserves the focus")
        assert_equal(d._state[].ws[][].view().top(), rows, "failed capacity check leaves no proof rows")
        proof._state[].goals[goal].revision = original_revision
        _ = proof.focus().fold(named, all=True)
        proof.rfl()
        assert_equal(len(proof.finish().axioms()), 0, "the draft is usable after capacity refusal")
    _ = bank.committed()


def test_definition_ownership_and_checked_endpoints() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("P", d.prop_type())
    var q = d.symbol("Q", d.prop_type())
    var scope = dag_theorem(d, "branch_scope", (p == p) & (p == p))
    var branches = scope.split()
    var named = branches[0].define("named", p)
    var sibling = branches[1].lhs()
    var before = scope.format()
    var rows = d._state[].ws[][].view().top()
    var got = -1
    try:
        _ = sibling.fold(named, all=True)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "a sibling definition is unavailable")
    assert_equal(scope.format(), before, "refusing a sibling definition changes no branch")
    assert_equal(d._state[].ws[][].view().top(), rows, "refusing a sibling definition leaves no rows")
    var sibling_revision = sibling._revision
    _ = branches[0].focus().fold(named, all=True)
    assert_equal(sibling.expression().format(), "P", "successful folding leaves sibling selections usable")
    assert_equal(sibling._state[].goals[sibling._goal].revision, sibling_revision, "sibling revision is unchanged")
    branches[0].rfl()
    branches[1].rfl()
    _ = scope.finish()

    var bank2 = DagBank()
    var writer2 = ArcPointer(bank2.writer())
    _bank(bank2, writer2)
    var view2 = writer2[].view()
    var other = Session._over(bank2, view2, 0, view2.top())
    var foreign_p = other.symbol("P", other.prop_type())
    var foreign_proof = dag_theorem(other, "foreign", foreign_p == foreign_p)
    var foreign = foreign_proof.define("foreign_named", foreign_p)
    var proof = dag_theorem(d, "metadata", p == p)
    var local = proof.define("local", p)
    var selected = proof.lhs()
    before = proof.format()
    rows = d._state[].ws[][].view().top()
    got = -1
    try:
        _ = selected.fold(foreign, all=True)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "a foreign definition cannot be matched")
    assert_equal(proof.format(), before)
    assert_equal(selected.expression().format(), "P")
    assert_equal(d._state[].ws[][].view().top(), rows)

    # White-box regression matching the old API's forged-authored-statement test: only the checked equation is evidence.
    var equation = proof.defining_eq(local)
    var forged = equation
    forged._row = (local == q)._row
    proof._state[].definitions[local._row] = forged
    rows = d._state[].ws[][].view().top()
    got = -1
    try:
        _ = selected.fold(local, all=True)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "the checked symmetry rejects forged authored endpoints")
    assert_equal(proof.format(), before, "forged metadata cannot select another body")
    assert_equal(selected.expression().format(), "P", "endpoint refusal preserves the original focus")
    assert_equal(d._state[].ws[][].view().top(), rows, "endpoint refusal leaves no rows")
    proof._state[].definitions[local._row] = equation
    _ = proof.focus().fold(local, all=True)
    proof.rfl()
    assert_equal(len(proof.finish().axioms()), 0, "restoring the checked equation makes the draft usable")
    foreign_proof.rfl()
    _ = foreign_proof.finish()
    _ = bank.committed()
    _ = bank2.committed()


def _sweep_with_transport(d: Session, proof: _DagProof, selected: Focus, symbol: Expr,
                          all: Bool) raises:
    var before = proof.format()
    var original = selected.expression().format()
    var goal = selected._goal
    var revision = proof._state[].goals[goal].revision
    var prior = proof._state[].goals[goal].transport.value()
    var prior_proof = prior.proof()
    var prior_row = prior._row
    var goals = len(proof._state[].goals)
    var entries = len(proof._state[].entries)
    var names = len(proof._state[].local_names)
    var definitions = len(proof._state[].definitions)
    var rows = d._state[].ws[][].view().top()
    var succeeded = False
    # Each finite sweep stops at the first success. Both single replacement and batch replacement must carry the
    # prior checked transport, so later failures exercise the checked transitivity before publication.
    for allowance in range(10000):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var exhausted = False
        var message = String()
        try:
            _ = selected.fold(symbol, all=all)
            succeeded = True
        except e:
            exhausted = _exhausted(e)
            message = String(e)
        d._state[].budget.remaining = 1000000
        if succeeded:
            break
        assert_true(exhausted, String("expected LIMIT with transport at ", allowance, ": ", message))
        assert_equal(proof.format(), before, "failure preserves the complete draft")
        assert_equal(proof._state[].goals[goal].revision, revision, "failure preserves the exact revision")
        assert_equal(proof._state[].goals[goal].transport.value().proof(), prior_proof, "failure preserves transport evidence")
        assert_equal(proof._state[].goals[goal].transport.value()._row, prior_row, "failure preserves authored transport")
        assert_equal(d._state[].ws[][].view().top(), rows, "failure preserves bank rows")
        assert_equal(selected.expression().format(), original, "failure preserves the selection")
        assert_equal(len(proof._state[].goals), goals, "failure preserves the goal tree")
        assert_equal(len(proof._state[].entries), entries, "failure preserves context records")
        assert_equal(len(proof._state[].local_names), names, "failure preserves local names")
        assert_equal(len(proof._state[].definitions), definitions, "failure preserves definitions")
    assert_true(succeeded, "bounded sweep reaches a successful fold with prior transport")


def test_prior_transport_exhaustion() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("P", d.prop_type())
    for all in [False, True]:
        var proof = dag_theorem(d, "transport_batch" if all else "transport_single", (p & p) == (p & p))
        var named = proof.define("named", p)
        _ = proof.lhs().at(p, occurrence=1).change(p)
        assert_true(Bool(proof._state[].goals[proof._goal].transport), "a checked transport precedes folding")
        var selected = proof.lhs() if all else proof.lhs().at(p, occurrence=2)
        _sweep_with_transport(d, proof, selected, named, all)
        _ = proof.focus().fold(named, all=True)
        assert_equal(proof.target().format(), "(named ∧ named) = (named ∧ named)", "retry folds every original occurrence")
        proof.rfl()
        var theorem = proof.finish()
        assert_equal(theorem.statement_node(), ((p & p) == (p & p)).node(), "transport reconstructs the original goal")
        assert_equal(len(theorem.axioms()), 0, "transport adds no axiom")
    _ = bank.committed()


def main() raises:
    test_fold_parity()
    test_binder_and_refusals()
    test_fold_exhaustion()
    test_original_outermost_matches()
    test_revision_capacity()
    test_definition_ownership_and_checked_endpoints()
    test_prior_transport_exhaustion()
    print("DAG local definition fold tests passed")
