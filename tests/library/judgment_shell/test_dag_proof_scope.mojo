"""Draft evidence respects lexical ancestry and its captured theory (G6/G9, LG1/LG6).

A declaration cited as a Step must obey the same captured-theory boundary as a Fact. Checked ND rebases may add
derived session theorems, but not later declarations, even when the proposition itself is unchanged. Refusals and
short authoring allowances preserve the draft and permit retry. The scope decision comes from the session API.
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibErrorKind, Session
from judgment_shell._ws_handles import Step
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import _DagProof, dag_theorem
from judgment_shell._dag_proof_rules import _exhausted
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _refuses_exact(mut proof: _DagProof, step: Step, kind: LibErrorKind) raises:
    var d = proof._state[]._session()
    var before = proof.format()
    var rows = _rows(d)
    var revision = proof._state[].goals[proof._goal].revision
    var refused = False
    try:
        proof.exact(step)
    except e:
        refused = e.kind == kind
    assert_true(refused, "invalid evidence keeps its typed refusal")
    assert_equal(_rows(d), rows)
    assert_equal(proof.format(), before)
    assert_equal(proof._state[].goals[proof._goal].revision, revision)


def test_later_axiom_fact_and_step() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var P = s.prop("P")
    var dP = d.symbol("P", d.prop_type())
    var old = s.theorem("captured", P)
    var proof = dag_theorem(d, "captured", dP)
    var later = s.axiom("later", P)
    var d_later = d.axiom("later", dP)
    var refused = False
    try:
        old.exact(later)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "the old proof refuses a later axiom")
    var before = proof.format()
    var rows = _rows(d)
    refused = False
    try:
        proof.exact(d_later)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "the declared-fact path keeps the old refusal")
    assert_equal(_rows(d), rows)
    assert_equal(proof.format(), before)
    var cited = d.cite(d_later)
    _refuses_exact(proof, cited, LibErrorKind.SHAPE)
    rows = _rows(d)
    refused = False
    try:
        _ = proof.use(cited)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "specialization cannot bypass the same scope boundary")
    assert_equal(_rows(d), rows)
    assert_equal(proof.format(), before)
    _ = bank.committed()


def test_rebased_theory_and_lexical_ancestry() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var proof = dag_theorem(d, "rebased")
    var hp = proof.given("hp", P)
    _ = proof.given("hq", Q)
    proof.goal(P)
    var captured = proof._state[].goals[proof._goal].frame
    var base = proof._state[].root
    var derived = d.prove_step("derived", d.truth(base))
    assert_equal(proof.use(derived).statement().format(), "True", "a derived session theorem remains usable")
    assert_equal(proof.use(d.cite(derived)).statement().format(), "True")
    var rebased = d.lift(hp)
    assert_equal(proof.use(rebased).statement().node(), P.node(),
                 "rebasing over only a derived theorem preserves the ancestor hypothesis")

    # A sibling assumption of another proposition: P assumed over the base again would be the given's own frame
    # (authoring spec, "Variables and hypotheses"), so its P comes from P ∧ Q.
    var sibling = d.assume(base, P & Q)
    _refuses_exact(proof, d.and_left(d.hypothesis(sibling)), LibErrorKind.SHAPE)
    _ = d.symbol("unrelated", d.prop_type())
    var later = d.lift(hp)
    _refuses_exact(proof, later, LibErrorKind.SHAPE)
    var later_truth = d.truth(d.base())
    var rows = _rows(d)
    var refused = False
    try:
        _ = proof.use(later_truth)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "an unused later declaration still changes ND creation scope")
    assert_equal(_rows(d), rows)
    assert_equal(proof.use(d.truth(captured)).statement().format(), "True",
                 "new evidence explicitly made in the captured frame remains usable")
    proof.exact(hp)
    assert_equal(d.cite(proof.finish()).statement().format(), "P → Q → P")
    _ = bank.committed()


def test_foreign_and_expired_evidence() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var proof = dag_theorem(d, "live", d.true_())
    var other_bank = DagBank()
    var other_writer = ArcPointer(other_bank.writer())
    checked_bank(other_bank, other_writer)
    var other_view = other_writer[].view()
    var other = Session._over(other_bank, other_view, 0, other_view.top())
    _refuses_exact(proof, other.truth(other.base()), LibErrorKind.WRONG_KERNEL)
    var tx = d.transaction()
    var transient = d.symbol("transient", d.prop_type())
    var expired = d.truth(d.base())
    var stale = dag_theorem(d, "expired", transient)
    tx.discard()
    _refuses_exact(proof, expired, LibErrorKind.KERNEL)
    var alive = d.truth(proof._state[].goals[proof._goal].frame)
    var rows = _rows(d)
    var refused = False
    try:
        _ = stale.use(alive)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "use validates the captured frame even when the input step is live")
    assert_equal(_rows(d), rows)
    proof.exact(alive)
    _ = proof.finish()
    _ = other_bank.committed()
    _ = bank.committed()


def test_scope_limit_preserves_exact() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var P = d.symbol("P", d.prop_type())
    var fact = d.axiom("premise", P)
    for form in range(2):
        var proof = dag_theorem(d, String("bounded", form), P)
        var premise = d.cite(fact)
        var before = proof.format()
        var rows = _rows(d)
        var revision = proof._state[].goals[proof._goal].revision
        var complete = False
        for allowance in range(2048):
            d._state[].work.remaining = UInt64(1) << 40
            d._state[].budget.remaining = UInt64(allowance)
            var exhausted = False
            try:
                if form == 0:
                    proof.exact(premise)
                else:
                    proof.exact(fact)
                complete = True
            except e:
                exhausted = _exhausted(e)
            d._state[].budget.remaining = 10000000
            if complete:
                assert_true(allowance > 0)
                break
            assert_true(exhausted, "a short evidence allowance must remain LIMIT")
            assert_equal(_rows(d), rows, "failed citation or scope validation leaves no row")
            assert_equal(proof.format(), before)
            assert_equal(proof._state[].goals[proof._goal].revision, revision)
        assert_true(complete, "evidence admission must complete within the finite sweep")
        assert_equal(d.cite(proof.finish()).statement().format(), "P")
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
