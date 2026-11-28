"""Live-session library indexing controls, not qualification of Scalar's 382 mathematical recipes.

Only small checked identity theorems are constructed. Old group priority, exact generic headers, actual guard
discharge, rollback on prefix/late LIMIT failure and stale store frames are independent consumer oracles. Full
catalog/bundle qualification belongs to the completed genuine-profile entry in h2_library_result.
"""
from std.testing import TestSuite, assert_equal, assert_true
from judgment_core import ErrorKind
from judgment_shell import (
    Expr, Fact, LibError, LibErrorKind, Session, TypeExpr, arrow as dag_arrow, forall as dag_forall,
    implies as dag_implies,
)
from library.support.dag_identity import decl_count
from scalar._dag_classical import _DagProfile
from scalar._dag_library_result import _DagLibraryResult, _dag_index_scalar_facts, _dag_library_result, _library_group as _group
from scalar_tests.support.bridge_state import BridgeState
from scalar_tests.support.native_statement import _StatementOnly
from termbank import Budget


def _identity(d: Session, name: String, kind: TypeExpr, predicate: Expr) raises LibError -> Fact:
    var proof = d.theorem(name)
    var x = proof.bound_var("x", kind)
    proof.goal(dag_forall(x, dag_implies(predicate(x), predicate(x))))
    _ = proof.intro_var("value")
    var premise = proof.intro("premise")
    proof.exact(premise)
    return proof.finish()


def _headers(d: Session, name: String, mode: Int) raises LibError -> Fact:
    var proof = d.theorem(name)
    var first = proof.type_var("A" if mode == 0 else "Unused" if mode == 1 else "B")
    var used = first if mode == 0 else proof.type_var("A")
    var x = proof.bound_var("x", used)
    if mode == 2:
        var y = proof.bound_var("y", first)
        proof.goal(dag_forall(x, dag_forall(y, x == x)))
    else:
        proof.goal(dag_forall(x, x == x))
    var local = proof.intro_var("value")
    if mode == 2:
        _ = proof.intro_var("other")
    proof.exact(proof.refl(local))
    return proof.finish()


def _facts(d: Session, kind: TypeExpr, predicate: Expr) raises -> List[Tuple[String, Fact]]:
    var names: List[String] = ["identity", "lt_identity", "finite_identity", "sin_at_infinity", "sqrt_identity",
                               "exp_identity", "sin_identity", "finite_R_identity", "eval_identity"]
    var result = List[Tuple[String, Fact]]()
    for name in names:
        result.append((name.copy(), _identity(d, String("index.", name), kind, predicate)))
    return result^


def _checked(d: Session, mut result: _DagLibraryResult, entries: List[Tuple[String, Fact]],
              value: Expr, predicate: Expr) raises:
    var budget = Budget(10000000)
    var group_names: List[String] = ["arithmetic", "order", "domains", "infinity", "powers", "exp-log", "trig",
                                     "law-adapters", "polynomials"]
    assert_equal(len(result.by_name), len(entries))
    assert_equal(len(result.groups), 9)
    assert_equal(len(result.bundles), 0, "a checked prefix does not claim the full profile's law bundles")
    for i in range(9):
        assert_equal(result.groups[i][0], group_names[i])
        assert_equal(len(result.groups[i][1]), 1)
        assert_equal(result.groups[i][1][0].index, i)
    for i in range(len(entries)):
        assert_equal(result.by_name[i][0], entries[i][0])
        assert_equal(result.by_name[i][1].index, i)
        assert_equal(_group(entries[i][0]), i, "independent old group priority")
        var record = result.store.get(result.by_name[i][1], budget)
        assert_equal(record.fact.declaration(), entries[i][1].declaration())
        assert_equal(len(record.parameters), 1)
        assert_equal(len(record.variables), 1)
        assert_true(record.guarded)
        _ = record.variables[0].node()
        _ = record.frame.context()
    var candidates = result.store.candidates(d, predicate(value), budget)
    assert_equal(len(candidates), len(entries))
    for i in range(len(candidates)):
        assert_equal(candidates[i].index, i)
    var proposition = predicate(value)
    var instance = result.store.instantiate(d, result.by_name[0][1], d.base(), [], [value], budget)
    assert_equal(instance.statement().node(), dag_implies(proposition, proposition).node())
    var assumed = d.assume(d.base(), proposition)
    var applied = result.store.apply(d, result.by_name[0][1], assumed, [], [value], d.hypothesis(assumed), budget)
    assert_equal(applied.statement().node(), proposition.node())
    assert_equal(len(applied.hypotheses()), 1, "the premise is actually discharged through the guard")
    assert_equal(len(applied.axioms()), 0)


def _measure(d: Session, entries: List[Tuple[String, Fact]]) raises -> UInt64:
    var budget = Budget(10000000)
    var result = _dag_index_scalar_facts(d, entries, budget)
    var cost = UInt64(10000000) - budget.remaining
    assert_equal(len(result.by_name), len(entries))
    return cost


def _limits(d: Session, entries: List[Tuple[String, Fact]]) raises:
    var mark = d.snapshot()
    var cost: UInt64
    try:
        cost = _measure(d, entries)
    except e:
        d.rollback(mark)
        raise e
    d.rollback(mark)
    assert_true(cost > 2)
    var grants: List[UInt64] = [0, cost // 2, cost - 1]
    for grant in grants:
        var before = BridgeState(d)
        var budget = Budget(grant)
        var refused = False
        try:
            _ = _dag_index_scalar_facts(d, entries, budget)
        except e:
            assert_equal(e.kind, LibErrorKind.LIMIT)
            if grant == cost - 1:
                assert_true(e.message.startswith("finishing the Scalar library index:"), e.message)
            refused = True
        assert_true(refused)
        before.unchanged(d)
    var retry = Budget(10000000)
    var result = _dag_index_scalar_facts(d, entries, retry)
    assert_equal(len(result.by_name), len(entries))
    for i in range(len(entries)):
        assert_equal(result.by_name[i][1].index, i, "failed unpublished stores do not consume result IDs")


def _refused(d: Session, entries: List[Tuple[String, Fact]], expected: LibErrorKind,
              message: String = "") raises:
    var before = BridgeState(d)
    var budget = Budget(10000000)
    var refused = False
    try:
        _ = _dag_index_scalar_facts(d, entries, budget)
    except e:
        assert_equal(e.kind, expected)
        if message.byte_length():
            assert_equal(e.message, message)
        refused = True
    assert_true(refused)
    before.unchanged(d)


def _inputs(d: Session, entries: List[Tuple[String, Fact]], kind: TypeExpr, predicate: Expr) raises:
    var duplicate = entries.copy()
    duplicate.append(entries[0].copy())
    _refused(d, duplicate, LibErrorKind.SHAPE)
    var empty = entries.copy()
    empty[0] = (String(), entries[0][1])
    _refused(d, empty, LibErrorKind.SHAPE)
    var foreign = Session()
    var other = foreign.prove_step("foreign", foreign.truth(foreign.base()))
    var wrong = entries.copy()
    wrong[len(wrong) - 1] = (String("foreign"), other)
    _refused(d, wrong, LibErrorKind.WRONG_KERNEL)
    var tx = d.transaction()
    var stale = _identity(d, "index.temporary", kind, predicate)
    tx.discard()
    wrong[len(wrong) - 1] = (String("stale"), stale)
    _refused(d, wrong, LibErrorKind.KERNEL)
    _ = _identity(d, "index.temporary", kind, predicate)
    _refused(d, wrong, LibErrorKind.KERNEL)
    var axiom = d.axiom("index.not_proven", d.true_())
    wrong[len(wrong) - 1] = (String("axiom"), axiom)
    _refused(d, wrong, LibErrorKind.SHAPE)
    var imported = d.import_theorem(_StatementOnly(), "test.statement")
    var tainted = d.prove_step("index.statement_wrapper", d.cite(imported))
    wrong[len(wrong) - 1] = (String("tainted"), tainted)
    _refused(d, wrong, LibErrorKind.SHAPE, "a Scalar library entry uses a statement-only import")
    var open = d.transaction()
    _refused(d, entries, LibErrorKind.SHAPE)
    open.discard()
    var before = BridgeState(d)
    var budget = Budget(10000000)
    var absent = False
    try:
        _ = _dag_library_result(d, _DagProfile(), budget)
    except e:
        assert_equal(e.kind, LibErrorKind.NO_MATCH)
        absent = True
    assert_true(absent, "an empty profile cannot be mislabeled as a completed library")
    before.unchanged(d)


def test_library_result_prefix() raises:
    var d = Session(work=1000000000)
    var kind = d.declare_type("index.T")
    var predicate = d.symbol("index.P", dag_arrow(kind, d.prop_type()))
    var value = d.symbol("index.a", kind)
    var entries = _facts(d, kind, predicate)
    var declarations = decl_count(d)
    var mark = d.snapshot()
    var budget = Budget(10000000)
    var result = _dag_index_scalar_facts(d, entries, budget)
    _checked(d, result, entries, value, predicate)
    assert_equal(decl_count(d), declarations, "indexing constructs no theorem or axiom")
    _ = d.symbol("index.later", kind)
    _checked(d, result, entries, value, predicate)
    d.rollback(mark)
    var stale = False
    try:
        _ = result.store.get(result.by_name[0][1], budget)
    except e:
        assert_equal(e.kind, LibErrorKind.KERNEL)
        stale = True
    assert_true(stale, "a rollback invalidates the store's opened local frames rather than retargeting them")
    _limits(d, entries)
    _inputs(d, entries, kind, predicate)


def test_library_result_headers() raises:
    var d = Session(work=1000000000)
    var kind = d.declare_type("headers.T")
    var value = d.symbol("headers.a", kind)
    var truth = d.true_()
    for mode in range(3):
        var fact = _headers(d, String("headers.", mode), mode)
        var entries: List[Tuple[String, Fact]] = [(String("generic"), fact)]
        var budget = Budget(10000000)
        var result = _dag_index_scalar_facts(d, entries, budget)
        var types: List[TypeExpr] = [kind] if mode == 0 else [d.prop_type(), kind]
        var terms: List[Expr] = [value, truth] if mode == 2 else [value]
        var expected = d.cite(fact, type_args=types)
        for term in terms:
            expected = d.forall_elim(expected, term)
        var actual = result.store.instantiate(d, result.by_name[0][1], d.base(), types, terms, budget)
        assert_equal(actual.statement().node(), expected.statement().node(),
                     "declared generic order and unused parameters survive indexing")
        assert_equal(len(actual.axioms()), 0)
        assert_equal(len(fact.type_params()), 1 if mode == 0 else 2)


def _session_attempt(allowance: Optional[UInt64] = None, late: Bool = False) raises -> UInt64:
    # Each measurement/refusal has identical fresh checked inputs, without a warmed successful index or caches.
    var d = Session(work=1000000000)
    var kind = d.declare_type("index.T")
    var predicate = d.symbol("index.P", dag_arrow(kind, d.prop_type()))
    var value = d.symbol("index.a", kind)
    var entries = _facts(d, kind, predicate)
    var before = BridgeState(d)
    var original = d.work_remaining()
    var budget = Budget(10000000)
    if not allowance:
        var result = _dag_index_scalar_facts(d, entries, budget)
        var cost = original - d.work_remaining()
        _checked(d, result, entries, value, predicate)
        return cost
    var grant = allowance.value()
    assert_true(grant < original)
    var withheld = original - grant
    d.spend(withheld)
    var refusal: Optional[LibError] = None
    try:
        _ = _dag_index_scalar_facts(d, entries, budget)
    except e:
        refusal = e^
    var remaining = d.work_remaining()
    assert_true(remaining <= grant, "a refusal never refunds or resets the session allowance")
    var spent = grant - remaining
    d.add_work(withheld)
    assert_equal(d.work_remaining(), original - spent, "restore only the withheld reserve, not spent work")
    assert_true(Bool(refusal), "every measured insufficient session grant refuses")
    ref error = refusal.value()
    assert_true(error.kind == LibErrorKind.LIMIT or (error.kind == LibErrorKind.KERNEL and
                error.kernel_kind == Optional(ErrorKind.LIMIT)), error.message)
    assert_true(budget.remaining > 0, "the independent ample caller Budget is not exhausted")
    if late:
        assert_true(error.message.startswith("indexing Scalar library entry 8:"), error.message)
    before.unchanged(d)
    for entry in entries:
        _ = entry[1].declaration()
        _ = entry[1].statement()
    var retry_budget = Budget(10000000)
    var result = _dag_index_scalar_facts(d, entries, retry_budget)
    _checked(d, result, entries, value, predicate)
    return spent


def test_library_result_session_limits() raises:
    var cost = _session_attempt()
    assert_true(cost > 2)
    var grants: List[UInt64] = [0, cost // 2, cost - 1]
    for grant in grants:
        _ = _session_attempt(grant, late=grant == cost - 1)


def _profile_refused(d: Session, profile: _DagProfile, kind: LibErrorKind) raises:
    var before = BridgeState(d)
    var budget = Budget(10000000)
    var refused = False
    try:
        _ = _dag_library_result(d, profile, budget)
    except e:
        assert_equal(e.kind, kind)
        refused = True
    assert_true(refused)
    before.unchanged(d)


def test_library_result_profile_preflight() raises:
    var d = Session(work=1000000000)
    var profile = _DagProfile()
    var scalar = d.declare_type("scalar.Scalar")
    profile.record("carrier", "scalar.Scalar", scalar)
    var zero = d.symbol("scalar.zero", scalar)
    var one = d.symbol("scalar.one", scalar)
    profile.record("zero", "scalar.zero", zero)
    profile.record("one", "scalar.one", one)
    _profile_refused(d, profile, LibErrorKind.NO_MATCH)
    var wrong = profile.copy()
    wrong.entries[wrong.roles["zero"]].expr = one
    _profile_refused(d, wrong, LibErrorKind.SHAPE)
    wrong = profile.copy()
    wrong.order[0] = "scalar.other"
    _profile_refused(d, wrong, LibErrorKind.SHAPE)
    wrong = profile.copy()
    wrong.roles["one"] = wrong.roles["zero"]
    _profile_refused(d, wrong, LibErrorKind.SHAPE)
    var other = Session()
    var foreign = other.prove_step("scalar.extra", other.truth(other.base()))
    wrong = profile.copy()
    wrong.record("extra", "scalar.extra", foreign)
    _profile_refused(d, wrong, LibErrorKind.WRONG_KERNEL)
    var tx = d.transaction()
    var stale = d.prove_step("scalar.extra", d.truth(d.base()))
    tx.discard()
    wrong = profile.copy()
    wrong.record("extra", "scalar.extra", stale)
    _profile_refused(d, wrong, LibErrorKind.KERNEL)
    _ = d.prove_step("scalar.extra", d.truth(d.base()))
    _profile_refused(d, wrong, LibErrorKind.KERNEL)
    _profile_refused(d, profile, LibErrorKind.NO_MATCH)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
