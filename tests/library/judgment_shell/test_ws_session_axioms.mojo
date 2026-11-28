"""Axioms, citation and theorems in a session over a bank snapshot (G6).

Each fact and each step citing axioms prints its expected text, labels
and the summary of assumed axioms included; each refused declaration is
refused with its expected kind and message.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_DECL
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_handles import Expr, Fact, Step, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _err(e: LibError) -> String:
    """A refusal's kind, and for a library (non-KERNEL) refusal its message too."""
    if e.kind == LibErrorKind.KERNEL:
        return String(e.kind)
    return String(e.kind, ": ", e.message)


def test_axioms_and_citation() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    # An axiom's own fact, a citation of it, and a theorem proved by the citation.
    var dp = d.symbol("p", d.prop_type())
    var dax = d.axiom("ax_p", dp)
    assert_equal(dax.format(), "[axiom] ⊢ p\n  axioms: ax_p", "an axiom's fact")
    var cited = d.cite(dax)
    assert_equal(cited.format(), "[assuming 1 axiom] ⊢ p\n  axioms: ax_p", "a citation of an axiom")
    assert_equal(d.prove_step("uses_p", cited).format(), "[assuming 1 axiom] ⊢ p\n  axioms: ax_p", "a theorem assuming one axiom")
    # A chain of five axioms: q₁, q₁ → q₂, …, q₄ → q₅ give q₅ assuming all five; the summary shows four.
    var qs = List[Expr]()
    for i in range(1, 6):
        qs.append(d.symbol(String("q", i), d.prop_type()))
    var dlinks = List[Fact]()
    dlinks.append(d.axiom("a1", qs[0]))
    for i in range(1, 5):
        dlinks.append(d.axiom(String("a", i + 1), implies(qs[i - 1], qs[i])))
    var dstep = d.cite(dlinks[0])
    for i in range(1, 5):
        dstep = d.imp_elim(d.cite(dlinks[i]), dstep)
    assert_equal(dstep.format(), "[assuming 5 axioms] ⊢ q5\n  axioms: a1, a2, a3, a4, … (+1 more)", "a step assuming five axioms")
    assert_equal(d.prove_step("chain", dstep).format(), "[assuming 5 axioms] ⊢ q5\n  axioms: a1, a2, a3, a4, … (+1 more)", "a theorem assuming five axioms")
    # Refusals: a used name; a term that is not a proposition.
    var n = String()
    try:
        _ = d.axiom("ax_p", dp)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: a fact named ax_p is already registered", "a used name")
    var dt = d.declare_type("t")
    n = String()
    try:
        _ = d.axiom("ax_t", d.symbol("c", dt))
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: the axiom ax_t is not a proposition", "not a proposition")
    _ = bank.committed()


def test_stale_fact() raises:
    # A fact handle to a declaration that a discarded transaction truncated is stale (G6), and stays stale once a
    # later axiom takes the id.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var p = d.symbol("p", d.prop_type())
    ref st = d._state[]
    var x = d.bound_var("x", t)
    var dropped = st.ws[][].mark().counts[T_DECL]
    var refused = False
    try:
        _ = d.axiom("bad", x == x)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "an axiom that is not closed is refused before anything is built")
    assert_true(st.ws[][].mark().counts[T_DECL] == dropped, "the refused axiom declared nothing")
    # A discarded transaction truncates the axiom it declared; the axiom's handle is stale from then on.
    var tx = d.transaction()
    var fact = d.axiom("discarded", p)
    assert_true(Int(fact._decl) == Int(dropped), "the axiom takes the next declaration id")
    tx.discard()
    for round in range(2):
        var stale = False
        try:
            _ = fact.declaration()
        except e:
            stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
        assert_true(stale, "a fact handle to a truncated declaration is stale")
        if round == 0:
            var later = d.axiom("good", p)
            _ = later.declaration()
    _ = bank.committed()


def main() raises:
    test_axioms_and_citation()
    test_stale_fact()
    print("test_ws_session_axioms: ok")
