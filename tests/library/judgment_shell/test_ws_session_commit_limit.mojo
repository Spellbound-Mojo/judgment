"""A commit the session's allowance cannot pay for refuses before anything changes (G9; `Transaction.commit`'s LIMIT).

A commit is charged what the scope spent (the adoption) and the remapping of the session's tables after it. Both are
charged before the commit itself: a LIMIT leaves the scope open, nothing committed, and the transaction can be
discarded. The session here holds many expressions made before the transaction, so remapping costs far more than the
scope's rows. The least allowance under which the scenario commits is found exactly; one unit less, the commit is
reached and refused with LIMIT, the scope stays open, and discarding it leaves no declaration of the scope.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibErrorKind
from judgment_shell.ws_session import Session

from library.support.dag_identity import checked_bank, decl_count


comptime _EXPRESSIONS = 2000
"""Expressions made before the transaction: entries the commit's remapping rewrites."""


struct _Outcome(ImplicitlyCopyable):
    var reached: Bool
    """The scope's work fit, so the commit was attempted."""
    var committed: Bool
    var limit: Bool
    """The commit was refused with LIMIT."""
    var open_after: Bool
    """After a refused commit, the scope was still open: its discard succeeded."""
    var restored: Bool
    """After that discard, the session declares what it did before the transaction."""

    def __init__(out self):
        self.reached = False
        self.committed = False
        self.limit = False
        self.open_after = False
        self.restored = False


def _scenario(work: Int, mut out: _Outcome) raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    var d = Session._over(bank, bv, 0, bv.top(), work=UInt64(work))
    var t = d.declare_type("test.t")
    var c = d.symbol("test.c", t)
    for i in range(_EXPRESSIONS):
        _ = d.bound_var(String("test.v", i), t)
    _ = c == c
    var before = decl_count(d)
    var tx = d.transaction()
    _ = d.axiom("test.ax", c == c)
    out.reached = True
    try:
        _ = tx.commit()
        out.committed = True
        return
    except e:
        out.limit = e.kind == LibErrorKind.LIMIT
    try:
        tx.discard()
        out.open_after = True
    except:
        pass
    out.restored = decl_count(d) == before


def _run(work: Int) raises -> _Outcome:
    var out = _Outcome()
    try:
        _scenario(work, out)
    except:
        pass
    return out


def test_commit_limit_changes_nothing() raises:
    # The least allowance that commits, exactly.
    var hi = 1 << 16
    while not _run(hi).committed:
        hi *= 2
    var lo = 0
    while hi - lo > 1:
        var mid = (lo + hi) // 2
        if _run(mid).committed:
            hi = mid
        else:
            lo = mid
    var short = _run(lo)
    assert_true(short.reached, "one unit short, the scope's work still fits and the commit is attempted")
    assert_true(not short.committed)
    assert_true(short.limit, "the commit is refused with LIMIT")
    assert_true(short.open_after, "a LIMIT leaves the scope open")
    assert_true(short.restored, "nothing of the scope is committed")


def main() raises:
    test_commit_limit_changes_nothing()
    print("ws session commit limit: ok")
