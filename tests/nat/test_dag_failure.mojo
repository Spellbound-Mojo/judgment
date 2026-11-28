"""Atomic failure under exhausted budgets (G9) and foreign/stale handles over a session."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Expr, Session, lambda_
from judgment_nat import (
    NatErrorKind, NatName, NatTheory, build_arithmetic, build_nat, define_primrec, nat_bridge, recognize,
)
from judgment_nat._dag_build import _DagRow

from nat.support.dag_profile import DagTarget, dag_session, decl_count, declare_profile, no_open_transaction


def test_exhausted_budgets_leave_nothing() raises:
    var reference = dag_session()
    declare_profile(reference)
    var unlimited = Budget(UInt64.MAX)
    var full = Budget(1_000_000)
    var built = build_nat(reference, recognize(reference, unlimited), full)
    var cost = 1_000_000 - Int(full.remaining)
    assert_true(cost >= 36, String("cost ", cost))
    var s = dag_session()
    declare_profile(s)
    var inputs = recognize(s, unlimited)
    var before = decl_count(s)
    var refused = 0
    for allowance in range(cost):
        var budget = Budget(UInt64(allowance))
        var built_early = False
        try:
            _ = build_nat(s, inputs, budget)
            built_early = True
        except e:
            assert_true(e.kind == NatErrorKind.LIMIT, String(e))
            refused += 1
        assert_true(not built_early, String("built within ", allowance, " of ", cost, " units"))
        assert_equal(decl_count(s), before, String("allowance ", allowance, " left a declaration"))
        no_open_transaction(s, String("allowance ", allowance))
    assert_equal(refused, cost)
    var again = build_nat(s, inputs, unlimited)
    assert_equal(decl_count(s), decl_count(reference))
    for i in range(36):
        assert_equal(again.rows[i].name, built.rows[i].name)


def test_another_session() raises:
    var s = dag_session()
    var other = dag_session()
    declare_profile(s)
    declare_profile(other)
    var budget = Budget(UInt64.MAX)
    var inputs = recognize(s, budget)
    var kind = NatErrorKind.KERNEL
    try:
        _ = build_nat(other, inputs, budget)
    except e:
        kind = e.kind
    assert_true(kind == NatErrorKind.WRONG_KERNEL, "inputs of another session")
    no_open_transaction(other, "inputs of another session")


def _forged(s: Session, var rows: List[_DagRow], nt: NatTheory, zero: Expr, step: Expr) raises -> NatErrorKind:
    var budget = Budget(UInt64.MAX)
    var kind = NatErrorKind.KERNEL
    var forged = NatTheory(rows^, nt.inputs)
    try:
        _ = define_primrec(s, forged, "test.forged", zero, step, budget)
    except e:
        kind = e.kind
    return kind


def test_forged_natural_numbers() raises:
    var s = dag_session()
    declare_profile(s)
    var budget = Budget(UInt64.MAX)
    var nt = build_nat(s, recognize(s, budget), budget)
    var zero = s.import_symbol(nt.get(NatName.ZERO).name)
    var nat = s.import_type(nt.get(NatName.NAT).name)
    var x = s.bound_var("t.n", nat)
    var r = s.bound_var("t.r", nat)
    var step = lambda_(x, lambda_(r, r))
    var before = decl_count(s)
    var short = nt.rows.copy()
    _ = short.pop()
    var swapped = nt.rows.copy()
    swapped[29] = nt.rows[30]
    swapped[30] = nt.rows[29]
    assert_true(_forged(s, short^, nt, zero, step) == NatErrorKind.SHAPE, "a short list")
    assert_true(_forged(s, swapped^, nt, zero, step) == NatErrorKind.SHAPE, "swapped rows")
    var renamed = nt.rows.copy()
    renamed[16] = nt.rows[17]
    renamed[16].name = nt.rows[16].name
    assert_true(_forged(s, renamed^, nt, zero, step) == NatErrorKind.SHAPE, "row 17 not the specification")
    var mislabelled = nt.rows.copy()
    mislabelled[30].fact = nt.rows[31].fact
    assert_true(_forged(s, mislabelled^, nt, zero, step) == NatErrorKind.SHAPE, "a row of another declaration")
    assert_equal(decl_count(s), before, "nothing is declared")
    no_open_transaction(s, "forged natural numbers")

    var other = dag_session()
    declare_profile(other)
    var kind = NatErrorKind.KERNEL
    try:
        _ = define_primrec(other, nt, "test.foreign", zero, step, budget)
    except e:
        kind = e.kind
    assert_true(kind == NatErrorKind.WRONG_KERNEL, "primrec over another session's natural numbers")
    kind = NatErrorKind.KERNEL
    try:
        _ = build_arithmetic(other, nt, budget)
    except e:
        kind = e.kind
    assert_true(kind == NatErrorKind.WRONG_KERNEL, "arithmetic over another session's natural numbers")
    no_open_transaction(other, "another session's natural numbers")

    var onat = other.import_type("profile.ind")
    var oz = other.bound_var("t.oz", onat)
    kind = NatErrorKind.KERNEL
    try:
        _ = define_primrec(s, nt, "test.foreign_term", oz, step, budget)
    except e:
        kind = e.kind
    assert_true(kind == NatErrorKind.WRONG_KERNEL, "primrec over a term of another session")
    var target = DagTarget(s)
    var foreign = DagTarget(other)
    var cases: List[String] = ["theory", "type", "term", "premise"]
    for c in cases:
        kind = NatErrorKind.KERNEL
        try:
            if c == "theory":
                _ = nat_bridge(other, nt, "test.b", foreign.ty, foreign.zero, foreign.suc, foreign.inject,
                               foreign.distinct, foreign.induct, budget)
            elif c == "type":
                _ = nat_bridge(s, nt, "test.b", foreign.ty, target.zero, target.suc, target.inject,
                               target.distinct, target.induct, budget)
            elif c == "term":
                _ = nat_bridge(s, nt, "test.b", target.ty, foreign.zero, target.suc, target.inject,
                               target.distinct, target.induct, budget)
            else:
                _ = nat_bridge(s, nt, "test.b", target.ty, target.zero, target.suc, foreign.inject,
                               target.distinct, target.induct, budget)
        except e:
            kind = e.kind
        assert_true(kind == NatErrorKind.WRONG_KERNEL, String("a bridge over a ", c, " of another session"))
    before = decl_count(s)
    no_open_transaction(s, "foreign handles")
    no_open_transaction(other, "foreign handles")

    var tx = other.transaction()
    var gone = build_nat(other, recognize(other, budget), budget)
    tx.discard()
    var other_before = decl_count(other)
    kind = NatErrorKind.LIBRARY
    try:
        _ = define_primrec(other, gone, "test.stale", oz, oz, budget)
    except e:
        kind = e.kind
    assert_true(kind == NatErrorKind.KERNEL, String("stale rows: ", kind))
    assert_equal(decl_count(other), other_before, "nothing is declared")
    no_open_transaction(other, "stale rows")

    _ = define_primrec(s, nt, "test.ok", zero, step, budget)
    assert_equal(decl_count(s) - before, 3)


def run() raises:
    """Run the test's checks."""
    test_exhausted_budgets_leave_nothing()
    test_another_session()
    test_forged_natural_numbers()
    print("dag failure: ok")


def main() raises:
    run()
