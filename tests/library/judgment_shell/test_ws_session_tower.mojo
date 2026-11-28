"""A session's allowance pays for what it builds, not for a term's tree size (G2, Definition LC-18).

The tower s₀ = x, sᵢ₊₁ = sᵢ ∧ sᵢ has depth + 1 distinct nodes but 2^depth
paths. ∀x. s₄₈ ⇒ s₄₈ is built and proved through the session (fix, assume,
hypothesis, →I, ∀I, then a theorem); the kernel decides and checks every
row, the theory pass included, on the engine's saturating allowance, while
the session's allowance pays per row, so a small allowance suffices. An
oversized build is still refused: a session whose allowance is smaller
than the rows it makes is refused `LIMIT`. The engine's allowance is each
operation's own: a weight saturated past 2^64 (depth 70) is refused
`LIMIT` and the next operation succeeds, and many operations each
charging near 2^60 all succeed.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _tower(depth: Int, work: UInt64) raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top(), work=work)
    _ = d.declare_type("t")
    var fx = d.fix(d.base(), "x", d.prop_type())
    var s = fx[1]
    for _ in range(depth):
        s = s & s
    var a = d.assume(fx[0], s, "h")
    var all = d.forall_intro(fx[0], d.imp_intro(a, d.hypothesis(a)))
    _ = d.prove_step("tower", all)
    _ = bank.committed()


def test_tower() raises:
    # Depth 48: 2^48 paths, about 150 rows; an allowance of 20,000 is far below any per-path charge.
    _tower(48, UInt64(20000))


def _opened(bank: DagBank, w: ArcPointer[DagWriter], work: UInt64) raises -> Session:
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top(), work=work)
    _ = d.declare_type("t")
    _ = d.symbol("p", d.prop_type())
    return d^


def test_oversized_build() raises:
    # A probe measures what opening a session and two declarations cost; a session given that and 40 units more is
    # refused LIMIT building a depth-40 tower (about three rows a level), having paid for the rows it made.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var big = UInt64(1000000)
    var probe = _opened(bank, w, big)
    var used = big - probe._state[].budget.remaining
    var d = _opened(bank, w, used + 40)
    var kind = -1
    try:
        var s = d.import_symbol("p")
        for _ in range(40):
            s = s & s
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.LIMIT.code), "a build larger than the allowance is refused LIMIT")
    assert_true(d._state[].budget.remaining < 40, "the rows the build made were paid for")
    _ = bank.committed()


def test_saturated_tower() raises:
    # Depth 70: a weight past 2^64 saturates and cannot be paid alongside another charge, so the build is refused
    # LIMIT; the allowance is the operation's own, so the next operation, of one row, succeeds.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _opened(bank, w, UInt64(1000000))
    var x = d.import_symbol("p")
    var s = x
    var kind = -1
    var depth = 0
    try:
        for _ in range(70):
            s = s & s
            depth += 1
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.LIMIT.code), "a saturated weight is refused LIMIT")
    assert_true(depth >= 60, String("refused only past 2^60, at depth ", depth))
    _ = x & x
    _ = d.symbol("q", d.prop_type())
    _ = bank.committed()


def test_many_heavy_operations() raises:
    # At depth 58 a fact weighs about 2^60 (each level adds its connective's nodes); every operation over it charges
    # that, several times, to the engine, so sixteen would drain one ledger of 2^64. Each is paid from its own
    # allowance, so all succeed.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _opened(bank, w, UInt64(1000000))
    var s = d.import_symbol("p")
    for _ in range(58):
        s = s & s
    for i in range(16):
        _ = s & d.symbol(String("p", i), d.prop_type())
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_tower()
    test_oversized_build()
    test_saturated_tower()
    test_many_heavy_operations()
    print("test_ws_session_tower: ok")


def main() raises:
    run()
