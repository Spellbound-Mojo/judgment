"""Retain checked results across transactions, discard scratch work, and check out snapshots."""

from std.testing import assert_true
from judgment import Session
from judgment_shell import LibErrorKind


def main() raises:
    var s = Session()
    var base = s.snapshot()

    var tx = s.transaction()
    var candidate = s.prop("candidate")
    var proof = s.theorem("candidate_refl", candidate == candidate)
    proof.rfl()
    var old_fact = proof.finish()

    var retained = tx.commit(expressions=[candidate], facts=[old_fact])
    var kept_term = retained.expressions()[0]
    var kept_fact = retained.facts()[0]
    var expected = kept_term == kept_term
    assert_true(kept_fact.statement().same_as(expected))
    assert_true(s.fact("candidate_refl").statement().same_as(expected))

    var old_rejected = False
    try:
        _ = old_fact.statement()
    except e:
        old_rejected = e.kind == LibErrorKind.KERNEL
    assert_true(old_rejected)

    var scratch = s.transaction()
    var temporary = s.prop("temporary")
    scratch.discard()

    var discarded_rejected = False
    try:
        _ = temporary.format()
    except e:
        discarded_rejected = e.kind == LibErrorKind.KERNEL
    assert_true(discarded_rejected)

    s.checkout(base)
    var rolled_back = False
    try:
        _ = s.fact("candidate_refl")
    except e:
        rolled_back = e.kind == LibErrorKind.NO_MATCH
    assert_true(rolled_back)
    print("Kept proof: candidate = candidate")
    print("Old transaction handle: rejected")
    print("Discarded transaction handle: rejected")
    print("Checked out base snapshot: candidate_refl absent")
