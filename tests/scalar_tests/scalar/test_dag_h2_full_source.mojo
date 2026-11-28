"""Ordinary source-controller controls, with checked True proofs and no mathematical/native substitution claim.

The old builder's independent catalogs establish all 382 ordered names and documented group counts. Checked toy
publication exercises the real batch retainer, exact declaration order, captured handles, late refusal and retry.
The genuine continuation is only called at missing-stage preconditions here; its expensive recipes remain unrun.
"""
from std.collections import Dict
from std.testing import TestSuite, assert_equal, assert_true
from judgment_shell import LibError, LibErrorKind, Session, Step, arrow as dag_arrow, lambda_ as dag_lambda
from scalar._dag_classical import _DagProfile
from scalar._dag_domains import _domain_names
from scalar._dag_elementary_axes import _axis_names
from scalar._dag_elementary_endpoints import _endpoint_names
from scalar._dag_elementary_quadrants import _quadrant_names
from scalar._dag_library_derivations import _library_names
from scalar._dag_library_result import _library_group as _group
from scalar._dag_x2 import _literal_law_names as _literal_names
from scalar._dag_x3_recipes import _x3_names
from scalar._dag_x4_recipes import _x4_names
from scalar_tests.support.bridge_state import BridgeState
from scalar_tests.support.h2_full_catalog import h2_publish_source_batch, h2_source_facts, h2_source_names
from scalar_tests.support.h2_full_source import h2_source_complete, h2_source_elementary, h2_source_roots
from termbank import Budget


def _old_names() -> List[String]:
    # Literal prefix copied from builder._assemble; the remaining vectors are the OLD implementation's, not DAG's.
    var names: List[String] = ["ite_true", "ite_false", "one_div_zero", "zero_div_zero", "zero_times_infinity",
        "finite_sub_self", "infinity_sub_self", "infinity_sub_self_not_zero", "plus_assoc", "plus_comm", "plus_unit",
        "times_assoc", "times_comm", "times_unit"]
    names.extend(_domain_names())
    names.extend(_literal_names())
    names.extend(_x3_names())
    names.extend(_x4_names())
    names.extend(_axis_names())
    names.extend(_quadrant_names())
    names.extend(_endpoint_names())
    names.extend(_library_names(False))
    return names^


def _truths(d: Session, count: Int) raises LibError -> List[Step]:
    var truth = d.truth(d.base())
    var out = List[Step]()
    for _ in range(count):
        out.append(truth)
    return out^


def _slice(names: List[String], begin: Int, end: Int) -> List[String]:
    var out = List[String]()
    for i in range(begin, end):
        out.append(names[i])
    return out^


def test_inventory() raises:
    var budget = Budget(1000000)
    var names = h2_source_names(budget)
    assert_equal(names, _old_names())
    assert_equal(len(names), 382)
    # builder._assemble's family boundaries, separate from library._group's semantic group counts.
    var counts: List[Int] = [8, 6, 12, 24, 11, 82, 96, 96, 8, 39]
    var ends: List[Int] = [8, 14, 26, 50, 61, 143, 239, 335, 343, 382]
    var count = 0
    for i in range(len(counts)):
        count += counts[i]
        assert_equal(count, ends[i])
    assert_equal(names[59], "distrib_finite")
    assert_equal(names[60], "sqrt_sq")
    assert_equal(names[61], "sin_finite_formula")
    assert_equal(names[143], "sin_at_positive_infinity")
    assert_equal(names[239], "sin_at_first_quadrant_infinity")
    assert_equal(names[335], "arcsec_at_zero")
    assert_equal(names[343], "finite_R1")
    assert_equal(names[381], "trichotomy_real")
    var groups: List[Int] = [0, 0, 0, 0, 0, 0, 0, 0, 0]
    var seen = Dict[String, Bool]()
    for name in names:
        assert_true(name not in seen)
        seen[name] = True
        assert_true(not name.startswith("quadrant_fact."))
        assert_true(name != "eval_real_constant")
        groups[_group(name)] += 1
    # Existing docs/examples/scalar/library.md:383 with polynomial eval removed, in library._group order.
    var expected_groups: List[Int] = [20, 8, 25, 226, 6, 6, 60, 31, 0]
    assert_equal(groups, expected_groups)
    var empty = Budget(0)
    var refused = False
    try:
        _ = h2_source_names(empty)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)


def test_checked_catalog_and_stops() raises:
    var d = Session(work=100000000)
    var budget = Budget(10000000)
    var names = _old_names()
    var profile = h2_publish_source_batch(d, _DagProfile(), _slice(names, 0, 60), _truths(d, 60), False, budget)
    var prefix = h2_source_facts(d, profile, 60, budget)
    var state = BridgeState(d)
    var refused = False
    try:
        _ = h2_source_roots(d, profile, budget)
    except e:
        refused = e.kind == LibErrorKind.NO_MATCH  # no rational kind; it must not rerun the ten powers
    assert_true(refused)
    state.unchanged(d)
    assert_equal(d.fact("scalar.distrib_finite").declaration(), prefix[59][1].declaration())
    profile = h2_publish_source_batch(d, profile^, ["sqrt_sq"], _truths(d, 1), False, budget)
    var roots = h2_source_facts(d, profile, 61, budget)
    # Non-indexed captured operations also drive the next conservative-definition stage. A valid name must not
    # hide a swapped captured handle, and a valid handle/name pair must not hide a swapped role index.
    var binary = dag_arrow(d.prop_type(), dag_arrow(d.prop_type(), d.prop_type()))
    var plus = d.symbol("scalar.plus", binary)
    var times = d.symbol("scalar.times", binary)
    var plus_index = len(profile.entries)
    profile.record("plus", "scalar.plus", plus)
    var times_index = len(profile.entries)
    profile.record("times", "scalar.times", times)
    var carrier = d.declare_type("scalar.Scalar")
    var carrier_index = len(profile.entries)
    profile.record("carrier", "scalar.Scalar", carrier)
    var alpha = d.type_var("catalog.ite.a")
    var x = d.bound_var("catalog.x", alpha)
    var ite = d.define("scalar.ite", dag_lambda(x, x))
    profile.record("ite", "scalar.ite", ite.equation())
    assert_equal(len(ite.equation().type_params()), 1)  # inferred generic scheme reports its statement type parameter
    state = BridgeState(d)
    _ = h2_source_facts(d, profile, 61, budget)
    state.unchanged(d)  # checked generic imports are temporary even on successful validation
    for variant in range(3):
        var corrupt = profile.copy()
        if variant == 0:
            corrupt.roles["plus"] = times_index
            corrupt.roles["times"] = plus_index
        elif variant == 1:
            corrupt.entries[plus_index].expr = times
            corrupt.entries[times_index].expr = plus
        else:
            corrupt.entries[carrier_index].type_ = d.prop_type()
        # Establish the baseline after constructing the attempted replacement type.
        state = BridgeState(d)
        refused = False
        try:
            _ = h2_source_facts(d, corrupt, 61, budget)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused)
        state.unchanged(d)
        assert_equal(profile.name("plus"), "scalar.plus")
        assert_true(profile.entries[plus_index].expr.value().same_as(plus))
        assert_true(profile.entries[carrier_index].type_.value().same_as(carrier))
    state = BridgeState(d)
    refused = False
    try:
        _ = h2_source_elementary(d, profile, budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE  # no captured root definitions
    assert_true(refused)
    state.unchanged(d)
    refused = False
    try:
        _ = h2_source_complete(d, profile, budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE  # no captured X4 definitions
    assert_true(refused)
    state.unchanged(d)
    profile = h2_publish_source_batch(d, profile^, _slice(names, 61, 343), _truths(d, 282), False, budget)
    _ = h2_source_facts(d, profile, 343, budget)
    profile = h2_publish_source_batch(d, profile^, _slice(names, 343, 382), _truths(d, 39), True, budget)
    var complete = h2_source_facts(d, profile, 382, budget)
    assert_equal(len(complete), 382)
    for i in range(len(complete)):
        assert_equal(complete[i][0], names[i])
        assert_equal(len(complete[i][1].axioms()), 0)
        assert_equal(complete[i][1].statement_node(), complete[0][1].statement_node())
        assert_true(not complete[i][1].imported())
        if i:
            assert_true(complete[i - 1][1].declaration() < complete[i][1].declaration())
    assert_equal(prefix[59][1].declaration(), complete[59][1].declaration())
    assert_equal(roots[60][1].declaration(), complete[60][1].declaration())
    var corrupt = profile.copy()
    corrupt.roles["ite_true"] = 1
    refused = False
    try:
        _ = h2_source_facts(d, corrupt, 382, budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    refused = False
    try:
        _ = h2_source_facts(d, profile, 61, budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)


def test_publication_refusal_and_late_limit() raises:
    var d = Session(work=100000000)
    var foreign = Session(work=10000000)
    var budget = Budget(10000000)
    var steps = _truths(d, 2)
    var bad: List[Step] = [steps[0], foreign.truth(foreign.base())]
    var names: List[String] = ["first", "second"]
    var state = BridgeState(d)
    var refused = False
    try:
        _ = h2_publish_source_batch(d, _DagProfile(), names, bad, False, budget)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    state.unchanged(d)  # first declaration existed before the foreign second proof refused
    var tx = d.transaction()
    var stale = d.cite(d.prove_step("discarded", d.truth(d.base())))
    tx.discard()
    bad = [steps[0], stale]
    state = BridgeState(d)
    refused = False
    try:
        _ = h2_publish_source_batch(d, _DagProfile(), names, bad, False, budget)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    state.unchanged(d)
    var snapshot = d.snapshot()
    var calibration = Budget(1000000)
    var measured = h2_publish_source_batch(d, _DagProfile(), names, steps, False, calibration)
    assert_equal(len(measured.entries), 2)
    var cost = UInt64(1000000) - calibration.remaining
    d.rollback(snapshot)
    state = BridgeState(d)
    var limited = Budget(cost - 1)
    refused = False
    try:
        _ = h2_publish_source_batch(d, _DagProfile(), names, steps, False, limited)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    state.unchanged(d)  # measured cutoff is the final metadata-retention precharge, after both declarations
    var retry = h2_publish_source_batch(d, _DagProfile(), names, steps, False, budget)
    assert_equal(len(retry.entries), 2)
    assert_equal(len(retry.entries[0].fact.value().axioms()), 0)
    assert_equal(d.fact("scalar.first").declaration(), retry.entries[0].fact.value().declaration())
    assert_equal(d.fact("scalar.second").declaration(), retry.entries[1].fact.value().declaration())
    assert_equal(len(steps[0].hypotheses()), 0)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
