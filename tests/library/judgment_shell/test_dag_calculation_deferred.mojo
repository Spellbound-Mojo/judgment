"""Deferred equalities carry no authority; checked completion and live traces match old Calculation."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibErrorKind, Session
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import Calculation, dag_theorem
from library.support.dag_identity import checked_bank


def test_deferred_trace_and_checked_completion() raises:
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
    var old = s.theorem("trace", P == P)
    var proof = dag_theorem(d, "trace", p == p)
    var a = old.calc(P)
    var b = proof.calc(p)
    a.eq(P, using=old.refl(P), label="identity α")
    b.eq(p, using=proof.refl(p), label="identity α")
    a.change(P)
    b.change(p)
    var first = a.step("identity α", to=P)
    var dfirst = b.step("identity α", to=p)
    var second = a.step("second", to=P)
    var dsecond = b.step("second", to=p)
    var saved = first.checkpoint()
    var dsaved = dfirst.checkpoint()
    var original = b.format()
    assert_equal(original, a.format(), "reason labels do not reserve step names")
    assert_true(original.endswith("[second: open]"))
    assert_equal(len(proof.obligations()), 1, "named steps add no parent obligations")
    assert_equal(b.current().node(), p.node(), "an unproved endpoint is still readable")
    assert_true(not b._data._steps[2].reason, "a deferred edge holds no checked reason")
    assert_true(dfirst._state[].identity != dsecond._state[].identity)
    assert_true(dfirst._state[].identity != b._data._proof[].identity)
    assert_true(not dfirst._root and not dfirst._premise, "no publication or retained premise rights")

    second.rfl()
    dsecond.rfl()
    var claim = first.have("aux", (P == P) & (Q == Q))
    var dclaim = dfirst.have("aux", (p == p) & (q == q))
    first.rfl()
    dfirst.rfl()
    var branches = claim.split()
    var dbranches = dclaim.split()
    assert_equal(b.format(), a.format())
    assert_true("[identity α: 2 open]" in b.format(), "a solved continuation does not hide claims")
    branches[1].sorry()
    dbranches[1].sorry()
    var mixed = b.format()
    assert_equal(mixed, a.format())
    assert_true("[identity α: 1 open, 1 deferred]" in mixed)
    var rows = d._state[].ws[][].view().top()
    var refused = False
    try:
        _ = a.finish()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "old completion refuses unfinished leaves")
    refused = False
    try:
        _ = b.finish()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "inspection does not prove unfinished equalities")
    assert_equal(d._state[].ws[][].view().top(), rows, "partial reconstruction rolls back")
    assert_equal(b.format(), mixed)
    branches[0].sorry()
    dbranches[0].sorry()
    assert_equal(b.format(), a.format())
    assert_true("[identity α: 2 deferred]" in b.format())
    branches[0].resume()
    dbranches[0].resume()
    branches[0].rfl()
    dbranches[0].rfl()
    assert_equal(b.format(), a.format())
    assert_true("[identity α: deferred]" in b.format())
    branches[1].resume()
    dbranches[1].resume()
    branches[1].rfl()
    dbranches[1].rfl()
    assert_equal(b.format(), a.format())
    assert_true("[identity α: solved]" in b.format())
    first.restore(saved)
    dfirst.restore(dsaved)
    assert_equal(b.format(), a.format(), "restoration ignores discarded goals")
    assert_true("[identity α: open]" in b.format())
    first.rfl()
    dfirst.rfl()
    assert_true(original.endswith("[second: open]"), "old strings are immutable")
    assert_true("1 open, 1 deferred" in mixed)
    assert_equal(len(b.obligations()), 0)
    var result = b.finish()
    assert_equal(result.statement().format(), a.finish().statement().format())
    assert_equal(b.finish().statement().node(), result.statement().node(), "finish does not consume a chain")
    assert_true(not dfirst._state[].finished and not b._data._steps[2].reason,
                "reconstruction neither finishes a draft nor caches an edge certificate")
    old.exact(a.finish())
    proof.exact(result)
    assert_equal(proof.finish().format(), old.finish().format())
    assert_equal(len(result.axioms()), 0)
    assert_equal(len(a.finish().admissions()), 0)
    var tail = a.step("tail", to=P)
    var dtail = b.step("tail", to=p)
    tail.rfl()
    dtail.rfl()
    assert_equal(b.format(), a.format(), "new steps still use the captured context after parent completion")
    assert_equal(b.finish().statement().format(), a.finish().statement().format())


def test_step_names_and_real_dependencies() raises:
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
    var pq = s.axiom("pq", P == Q)
    var dpq = d.axiom("pq", p == q)
    var old = s.theorem("dependent", P == Q)
    var proof = dag_theorem(d, "dependent", p == q)
    var a = old.calc(P)
    var b = proof.calc(p)
    # A step name is a chain label, not a declaration: existing global spellings are legal.
    var step = a.step("P", to=Q)
    var dstep = b.step("P", to=q)
    step.exact(pq)
    dstep.exact(dpq)
    var before = b.format()
    for name in [String(""), String("P")]:
        var old_refused = False
        try:
            _ = a.step(name, to=Q)
        except e:
            old_refused = e.kind == LibErrorKind.SHAPE
        assert_true(old_refused)
        var rows = d._state[].ws[][].view().top()
        var identities = d._state[].proofs
        var refused = False
        try:
            _ = b.step(name, to=q)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "empty and already-solved duplicate names refuse")
        assert_equal(b.format(), before)
        assert_equal(len(b._data._steps), 1)
        assert_equal(d._state[].proofs, identities)
        assert_equal(d._state[].ws[][].view().top(), rows)
    assert_equal(b.format(), a.format())
    assert_true(b.format().endswith("[P: solved]"))
    var result = b.finish()
    assert_true(result.axioms() == [String("pq")], "solved is not an axiom-free certificate")
    old.exact(a.finish())
    proof.exact(result)
    assert_true(proof.finish().axioms() == old.finish().axioms())


def test_generic_header_and_definition_capture() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var old = s.theorem("generic")
    var proof = dag_theorem(d, "generic")
    var A = old.type_var("A")
    var da = proof.type_var("A")
    var x = old.var("x", A)
    var dx = proof.var("x", da)
    _ = old.given("header", x == x)
    _ = proof.given("header", dx == dx)
    old.goal(x == x)
    proof.goal(dx == dx)
    _ = old.define("parent_copy", x)
    _ = proof.define("parent_copy", dx)
    var a = old.calc(x)
    var b = proof.calc(dx)
    var step = a.step("local", to=x)
    var dstep = b.step("local", to=dx)
    _ = step.define("nested_copy", x)
    _ = dstep.define("nested_copy", dx)
    var goal = a.obligations()[0]
    var dgoal = b.obligations()[0]
    assert_equal(dgoal.format(), goal.format())
    assert_equal(len(dgoal.type_params()), 1)
    assert_equal(len(dgoal.variables()), 3)
    assert_equal(len(dgoal.assumptions()), 3)
    assert_true(dgoal.path() == [String("local")])
    var selected = b.select(dstep.current_goal())
    selected.rfl()
    step.rfl()
    old.rfl()
    proof.rfl()
    _ = old.finish()
    _ = proof.finish()
    assert_equal(b.finish().statement().format(), a.finish().statement().format())
    assert_equal(len(b.finish().axioms()), 0)


def _escaped_chain() raises -> Calculation:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var p = d.symbol("P", d.prop_type())
    var proof = dag_theorem(d, "escaped", p == p)
    var chain = proof.calc(p)
    _ = chain.step("held", to=p)
    return chain^


def test_owned_chain_outlives_local_handles() raises:
    var chain = _escaped_chain()
    var goal = chain.obligations()[0]
    var selected = chain.select(goal)
    selected.rfl()
    assert_equal(chain.finish().statement().format(), "P = P")
    assert_equal(goal.status(), "open", "the owned snapshot survives the local handles and later solving")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
