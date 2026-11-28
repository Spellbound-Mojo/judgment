"""Recognize common Session errors and recover through the public API."""

from std.testing import assert_true
from judgment import Session
from judgment_shell import LibError, LibErrorKind


def prove_with_budget(work: UInt64) raises LibError -> Bool:
    """Run a small proof in a session with the chosen work budget."""
    var s = Session(work=work)
    var truth = s.true_()
    var proof = s.theorem("truth_refl", truth == truth)
    proof.rfl()
    _ = proof.finish()
    return True


def main() raises:
    var s = Session()
    var prop = s.prop_type()

    # 1. Looking up a fact before it is declared raises NO_MATCH.
    var rejected = False
    try:
        _ = s.fact("P_refl")
    except e:
        rejected = e.kind == LibErrorKind.NO_MATCH
    assert_true(rejected)
    var p = s.prop("P")
    var p_proof = s.theorem("P_refl", p == p)
    p_proof.rfl()
    _ = p_proof.finish()
    assert_true(s.fact("P_refl").statement().same_as(p == p))
    print("NO_MATCH: declare a fact before looking it up")

    # 2. Mixing handles from two different sessions raises WRONG_KERNEL.
    var other = Session()
    var foreign = other.true_()
    rejected = False
    try:
        _ = s.eq_refl(s.base(), foreign)
    except e:
        rejected = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(rejected)
    assert_true(other.eq_refl(other.base(), foreign).statement().same_as(foreign == foreign))
    print("WRONG_KERNEL: use the owning session, or rebuild in the receiving session")

    # 3. Using a handle from a discarded transaction raises KERNEL.
    var tx = s.transaction()
    var old = s.prop("temporary")
    tx.discard()
    rejected = False
    try:
        _ = s.eq_refl(s.base(), old)
    except e:
        rejected = e.kind == LibErrorKind.KERNEL
    assert_true(rejected)
    # Recovery recreates the constant; old cannot be revived.
    var fresh = s.prop("temporary")
    assert_true(s.eq_refl(s.base(), fresh).statement().same_as(fresh == fresh))
    print("KERNEL: rebuild discarded handles, or retain them in commit")

    # 4. Using a fixed local variable in a sibling frame raises KERNEL.
    var root = s.base()
    var x = s.fix(root, "x", prop)
    var y = s.fix(root, "y", prop)
    rejected = False
    try:
        _ = s.eq_refl(y[0], x[1])
    except e:
        rejected = e.kind == LibErrorKind.KERNEL
    assert_true(rejected)
    var valid = s.eq_refl(x[0], x[1])
    var closed = s.forall_intro(x[0], valid)
    assert_true(len(closed.hypotheses()) == 0)
    print("KERNEL: prove in the local's frame, then generalize")

    # 5. Exhausting the session work allowance raises LIMIT.
    rejected = False
    try:
        _ = prove_with_budget(1)
    except e:
        rejected = e.kind == LibErrorKind.LIMIT
    assert_true(rejected)
    assert_true(prove_with_budget(100000))
    print("LIMIT: unfinished; a rebuilt request with more work succeeds")
