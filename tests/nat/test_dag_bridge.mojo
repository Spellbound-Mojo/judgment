"""`nat_bridge` at an Isabelle-shaped `Nat.nat` (NR1.6).

1. **Rows and premises.** The bridge declares 8 rows; `to_zero` and `to_suc`
   rest on no premise axioms, `to_from` on induction alone, and the other three
   on all three premises in declaration order.
2. **Refusals.** Swapped premises and ill-typed successors are refused (`SHAPE`)
   and leave no declaration; a valid bridge follows, and repeating it is `NAME`.
"""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Fact, Session
from judgment_nat import NatErrorKind, NatTheory, build_nat, nat_bridge, recognize

from nat.support.dag_profile import DagTarget, dag_session, decl_count, declare_profile, no_open_transaction

comptime _PREMISES: List[String] = ["Nat.nat.inject", "Nat.nat.distinct", "Nat.nat.induct"]


def _premises_used(fact: Fact) raises -> List[String]:
    var out = List[String]()
    for a in fact.axioms():
        for p in materialize[_PREMISES]():
            if a == p:
                out.append(a)
    return out^


def _new(s: Session) raises -> NatTheory:
    var budget = Budget(UInt64.MAX)
    declare_profile(s)
    return build_nat(s, recognize(s, budget), budget)


def test_identity_and_premises() raises:
    var budget = Budget(UInt64.MAX)
    var s = dag_session()
    var nt = _new(s)
    var dg = DagTarget(s)
    var first = decl_count(s)
    var dbr = nat_bridge(s, nt, "test.isabelle", dg.ty, dg.zero, dg.suc, dg.inject, dg.distinct, dg.induct, budget)
    assert_equal(decl_count(s) - first, 8, "eight rows")
    var none = List[String]()
    var induction: List[String] = ["Nat.nat.induct"]
    var all = materialize[_PREMISES]()
    assert_equal(_premises_used(dbr.to_zero), none, "to_zero")
    assert_equal(_premises_used(dbr.to_suc), none, "to_suc")
    assert_equal(_premises_used(dbr.to_from), induction, "to_from")
    assert_equal(_premises_used(dbr.from_to), all, "from_to")
    assert_equal(_premises_used(dbr.from_zero), all, "from_zero")
    assert_equal(_premises_used(dbr.from_suc), all, "from_suc")


def test_refusals() raises:
    var s = dag_session()
    var nt = _new(s)
    var dg = DagTarget(s)
    var budget = Budget(UInt64.MAX)
    var before = decl_count(s)
    # Swapped premises: the distinctness axiom offered as injectivity.
    var refused = False
    try:
        _ = nat_bridge(s, nt, "nat.bad", dg.ty, dg.zero, dg.suc, dg.distinct, dg.inject, dg.induct, budget)
    except e:
        refused = e.kind == NatErrorKind.SHAPE
    assert_true(refused, "swapped premises are SHAPE")
    assert_equal(decl_count(s), before, "nothing is declared")
    no_open_transaction(s, "swapped premises")
    # A successor of another type.
    refused = False
    try:
        _ = nat_bridge(s, nt, "nat.bad", dg.ty, dg.zero, dg.zero, dg.inject, dg.distinct, dg.induct, budget)
    except e:
        refused = e.kind == NatErrorKind.SHAPE
    assert_true(refused, "an ill-typed successor is SHAPE")
    assert_equal(decl_count(s), before, "nothing is declared")
    no_open_transaction(s, "an ill-typed successor")
    # A valid bridge follows; its names are then in use.
    _ = nat_bridge(s, nt, "test.good", dg.ty, dg.zero, dg.suc, dg.inject, dg.distinct, dg.induct, budget)
    assert_equal(decl_count(s) - before, 8, "a valid bridge after the refusals")
    refused = False
    try:
        _ = nat_bridge(s, nt, "test.good", dg.ty, dg.zero, dg.suc, dg.inject, dg.distinct, dg.induct, budget)
    except e:
        refused = e.kind == NatErrorKind.NAME
    assert_true(refused, "a name in use is NAME")
    no_open_transaction(s, "a name in use")


def run() raises:
    """Run the test's checks."""
    test_identity_and_premises()
    test_refusals()
    print("dag bridge: ok")


def main() raises:
    run()
