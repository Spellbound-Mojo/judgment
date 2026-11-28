"""`build_arithmetic` over a session (NR1.4).

1. **The 41 rows.** On `declare_profile` (witness form) and on Scalar's
   classical profile (named form), `build_arithmetic` declares 41 rows.
2. **Names in use.** A second build is refused (`NAME`) and declares nothing.
3. **Atomicity (G9).** Exhausting either the call budget or the session's own
   allowance leaves no row and no open transaction.
4. **One name in use.** A session already declaring `nat.lt_iff` refuses
   (`NAME`) and declares nothing.
"""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Session
from judgment_nat import NatErrorKind, NatName, NatTheory, build_arithmetic, build_nat, recognize
from scalar._dag_classical import _dag_build_classical

from nat.support.dag_profile import dag_session, decl_count, declare_profile, no_open_transaction


def _new_nat(s: Session) raises -> NatTheory:
    var budget = Budget(UInt64.MAX)
    return build_nat(s, recognize(s, budget), budget)


def test_rows_on_profile() raises:
    var budget = Budget(UInt64.MAX)
    var s = dag_session()
    declare_profile(s)
    var nt = _new_nat(s)
    var first = decl_count(s)
    var ar = build_arithmetic(s, nt, budget)
    assert_equal(decl_count(s) - first, 41, "41 rows")
    assert_equal(len(ar.names), 41)
    assert_true(len(ar.get("nat.lt_iff").axioms()) > 0, "axioms tracked")
    _ = ar.get("nat.lt_iff").statement()


def test_rows_on_scalar_classical() raises:
    var budget = Budget(UInt64.MAX)
    var s = dag_session()
    _ = _dag_build_classical(s)
    var nt = _new_nat(s)
    var first = decl_count(s)
    var ar = build_arithmetic(s, nt, budget)
    assert_equal(decl_count(s) - first, 41, "41 rows over the named form")
    assert_equal(len(ar.names), 41)


def test_names_in_use() raises:
    var s = dag_session()
    declare_profile(s)
    var nt = _new_nat(s)
    var budget = Budget(UInt64.MAX)
    _ = build_arithmetic(s, nt, budget)
    var before = decl_count(s)
    var refused = False
    try:
        _ = build_arithmetic(s, nt, budget)
    except e:
        refused = e.kind == NatErrorKind.NAME
    assert_true(refused, "a second build is NAME")
    assert_equal(decl_count(s), before, "nothing is declared")


def test_atomic() raises:
    var s = dag_session()
    declare_profile(s)
    var nt = _new_nat(s)
    var first = decl_count(s)
    var short = Budget(60)
    var refused = False
    try:
        _ = build_arithmetic(s, nt, short)
    except e:
        refused = e.kind == NatErrorKind.LIMIT
    assert_true(refused, "an exhausted allowance is LIMIT")
    assert_equal(decl_count(s), first, "no row of the call survives")
    var budget = Budget(UInt64.MAX)
    _ = build_arithmetic(s, nt, budget)
    assert_equal(decl_count(s) - first, 41, "the session builds the rows afterwards")


def test_one_name_in_use() raises:
    var s = dag_session()
    declare_profile(s)
    var nt = _new_nat(s)
    var zero = s.import_symbol(nt.get(NatName.ZERO).name)
    _ = s.axiom("nat.lt_iff", zero == zero)
    var before = decl_count(s)
    var budget = Budget(UInt64.MAX)
    var refused = False
    try:
        _ = build_arithmetic(s, nt, budget)
    except e:
        refused = e.kind == NatErrorKind.NAME
    assert_true(refused, "nat.lt_iff in use is NAME")
    assert_equal(decl_count(s), before, "nothing is declared")


def _nat_fits(work: Int) raises -> Bool:
    var s = dag_session(UInt64(work))
    try:
        declare_profile(s)
        _ = _new_nat(s)
        return True
    except:
        return False


def _all_fits(work: Int) raises -> Bool:
    var s = dag_session(UInt64(work))
    try:
        declare_profile(s)
        var nt = _new_nat(s)
        var budget = Budget(UInt64.MAX)
        _ = build_arithmetic(s, nt, budget)
        return True
    except:
        return False


def test_session_allowance_runs_out() raises:
    var hi = 1 << 20
    while not _nat_fits(hi):
        hi *= 2
    var lo = 0
    while hi - lo > hi // 100:
        var mid = (lo + hi) // 2
        if _nat_fits(mid):
            hi = mid
        else:
            lo = mid
    lo = hi
    assert_true(not _all_fits(lo), "the arithmetic does not fit the natural numbers' allowance")
    hi = lo * 2
    while not _all_fits(hi):
        lo = hi
        hi *= 2
    while hi - lo > hi // 100:
        var mid = (lo + hi) // 2
        if _all_fits(mid):
            hi = mid
        else:
            lo = mid
    assert_true(_nat_fits(lo), "the natural numbers fit the allowance")
    var s = dag_session(UInt64(lo))
    declare_profile(s)
    var nt = _new_nat(s)
    var before = decl_count(s)
    var budget = Budget(UInt64.MAX)
    var kind = NatErrorKind.KERNEL
    try:
        _ = build_arithmetic(s, nt, budget)
    except e:
        kind = e.kind
    assert_true(kind == NatErrorKind.LIMIT, "the session's allowance runs out: LIMIT")
    assert_equal(decl_count(s), before, "no row of the call survives")
    no_open_transaction(s, "an exhausted session")


def run() raises:
    """Run the test's checks."""
    test_rows_on_profile()
    test_rows_on_scalar_classical()
    test_names_in_use()
    test_atomic()
    test_one_name_in_use()
    test_session_allowance_runs_out()
    print("dag arithmetic: ok")


def main() raises:
    run()
