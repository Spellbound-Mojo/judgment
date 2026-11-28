"""Definitions in a session over a bank snapshot (G6, G9).

`define` declares a closed expression as a constant: its equation prints
as expected, the constant prints and resolves by name (`import_symbol`),
the equation can be cited and proved from, and the definition is
transparent unless asked otherwise (K1.3's operand 3). A used fact name,
a declared constant's name, and a body that is not closed are refused,
each with its expected kind and message, and the session goes on. A definition made in a discarded transaction is stale.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, DeclId
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_handles import Definition, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _opacity(d: Session, defn: Definition) raises -> UInt32:
    return d._state[].engine.w[].view().decl_operand(DeclId(defn._decl), 3)


def test_definitions() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    var dq = d.symbol("q", d.prop_type())
    # A transparent definition of a conjunction: its equation and its constant.
    var dboth = d.define("both", dp & dq)
    assert_equal(dboth.equation().format(), "⊢ both = (p ∧ q)", "the defining equation")
    assert_equal(dboth.symbol().format(), "both", "the defined constant")
    var x = d.bound_var("x", d.prop_type())
    var y = d.bound_var("y", d.prop_type())
    var pair = d.define("pair", dag_lambda(x, dag_lambda(y, x & y)))
    assert_equal(pair(dp, dq).node(), pair.symbol()(dp, dq).node(), "direct application preserves both operands")
    # A definition registers no fact under its name: its equation is the definition's.
    var by_name = -1
    try:
        _ = d.fact("both")
    except e:
        by_name = Int(e.kind.code)
    assert_equal(by_name, Int(LibErrorKind.NO_MATCH.code), "no fact named by the definition")
    assert_equal(_opacity(d, dboth), UInt32(1), "transparent by default")
    # The constant resolves by name, and builds expressions as a declared one does.
    assert_equal(d.import_symbol("both").format(), "both", "the constant by name")
    var dneg = d.define("neither", ~(dboth.symbol() | dp), transparent=False)
    assert_equal(dneg.equation().format(), "⊢ neither = ¬(both ∨ p)", "an opaque definition over another")
    assert_equal(_opacity(d, dneg), UInt32(0), "opaque when asked")
    # The equation is cited, and a theorem proved from it.
    var cited = d.cite(dboth.equation())
    assert_equal(cited.format(), "⊢ both = (p ∧ q)", "a citation of the equation")
    assert_equal(d.prove_step("both_def", cited).format(), "⊢ both = (p ∧ q)", "a theorem from the equation")
    _ = bank.committed()


def _refusal(d: Session, which: Int) -> String:
    """The refusal of definition `which`: its kind, and for a library refusal its message too."""
    try:
        if which == 0:
            _ = d.define("taken", d.true_())
        elif which == 1:
            _ = d.define("p", d.true_())
        else:
            var x = d.bound_var("x", d.prop_type())
            _ = d.define("open", x)
    except e:
        if e.kind == LibErrorKind.KERNEL:
            return String(e.kind)
        return String(e.kind, ": ", e.message)
    return String()


def test_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    _ = d.symbol("p", d.prop_type())
    _ = d.axiom("taken", d.true_())
    assert_equal(_refusal(d, 0), "SHAPE: a fact named taken is already registered", "a used fact name")
    assert_equal(_refusal(d, 1), "SHAPE: the definition p: a constant named p is already declared", "a declared constant's name")
    assert_equal(_refusal(d, 2), "SHAPE: the definition open: the body is not closed", "a body that is not closed")
    # The session goes on, and a definition made in a discarded transaction is stale (G6).
    _ = d.define("after", d.true_())
    var tx = d.transaction()
    var gone = d.define("gone", d.false_())
    tx.discard()
    for k in range(2):
        var stale = False
        try:
            if k == 0:
                _ = gone.symbol()
            else:
                _ = gone.equation()
        except e:
            stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
        assert_true(stale, String("a discarded definition's ", "symbol" if k == 0 else "equation", " is stale"))
    assert_equal(_refusal(d, 0), "SHAPE: a fact named taken is already registered", "the session goes on")
    _ = d.define("gone", d.false_())
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_definitions()
    test_refusals()
    print("test_ws_session_define: ok")


def main() raises:
    run()
