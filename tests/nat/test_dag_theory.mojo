"""`build_nat` over a session (NR1.3)."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Session
from judgment_nat import NatErrorKind, NatName, build_nat, recognize
from scalar._dag_classical import _dag_build_classical

from nat.support.dag_profile import dag_session, decl_count, declare_profile


def test_rows_on_profile() raises:
    var budget = Budget(UInt64.MAX)
    var s = dag_session()
    declare_profile(s)
    var first = decl_count(s)
    var nt = build_nat(s, recognize(s, budget), budget)
    assert_equal(decl_count(s) - first, 36, "36 rows")
    assert_equal(nt.get(NatName.EMBED_INJECT).name, "nat.embed_inject")
    assert_equal(nt.get(NatName.LEAST).name, "nat.least")


def test_rows_on_scalar_classical() raises:
    var budget = Budget(UInt64.MAX)
    var s = dag_session()
    _ = _dag_build_classical(s)
    var first = decl_count(s)
    _ = build_nat(s, recognize(s, budget), budget)
    assert_equal(decl_count(s) - first, 36, "36 rows over the named form")


def test_atomic() raises:
    var s = dag_session()
    declare_profile(s)
    var budget = Budget(UInt64.MAX)
    var inputs = recognize(s, budget)
    var first = decl_count(s)
    var short = Budget(20)
    var refused = False
    try:
        _ = build_nat(s, inputs, short)
    except e:
        refused = e.kind == NatErrorKind.LIMIT
    assert_true(refused, "an exhausted allowance is LIMIT")
    assert_equal(decl_count(s), first, "no row of the call survives")
    _ = build_nat(s, recognize(s, budget), budget)
    assert_equal(decl_count(s) - first, 36, "the session builds the rows afterwards")


def _row_keys(s: Session) raises -> List[String]:
    # Each row's name, then its facts' declaration ids, statement nodes and texts.
    var budget = Budget(UInt64.MAX)
    var nt = build_nat(s, recognize(s, budget), budget)
    var keys = List[String]()
    for row in nt.rows:
        var key = row.name.copy()
        for fact in [row.fact, row.other]:
            if fact:
                var f = fact.value()
                key += String(" | ", f.declaration(), " ", f.statement_node(), " ", f.format())
        keys.append(key^)
    return keys^


def test_deterministic() raises:
    # G1: two sessions over the same profile build the same rows, with the same ids and statement nodes.
    var first = dag_session()
    declare_profile(first)
    var second = dag_session()
    declare_profile(second)
    var a = _row_keys(first)
    var b = _row_keys(second)
    assert_equal(len(a), 36)
    for i in range(len(a)):
        assert_equal(a[i], b[i], String("row ", i + 1))


def run() raises:
    """Run the test's checks."""
    test_rows_on_profile()
    test_rows_on_scalar_classical()
    test_atomic()
    test_deterministic()
    print("dag theory: ok")


def main() raises:
    run()
