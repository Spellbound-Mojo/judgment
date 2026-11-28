"""Specifications in a session over a bank snapshot (K2.6; G6).

A theorem `∀x y. x = z → y = o → x = z ∧ y = o`, proved through the
session's natural deduction, specifies constants `c` and `d`: their law
prints as expected, `c = z ∧ d = o`, assumes no axiom, and
`cite` gives it. An axiom witness gives a law that assumes it. No names,
a repeated name, a witness with fewer universals than names and a used
name are refused; a specification made in a discarded transaction is
stale, and the session goes on.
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
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Fact, forall, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _witness(d: Session, t: TypeExpr, z: Expr, o: Expr) raises -> Fact:
    # ⊢ ∀x y. x = z → y = o → x = z ∧ y = o, by fix, assume, ∧I, →I, ∀I.
    var fx = d.fix(d.base(), "x", t)
    var fy = d.fix(fx[0], "y", t)
    var ax = d.assume(fy[0], fx[1] == z, "hx")
    var ay = d.assume(ax, fy[1] == o, "hy")
    var both = d.and_intro(d.hypothesis(ax, ay), d.hypothesis(ay))
    var step = d.forall_intro(fx[0], d.forall_intro(fy[0], d.imp_intro(ax, d.imp_intro(ay, both))))
    return d.prove_step("pair_witness", step)


def _kind(d: Session, names: List[String], witness: Fact) -> Int:
    try:
        _ = d.specification(names, witness)
        return -1
    except e:
        return Int(e.kind.code)


def test_specification() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dt = d.declare_type("T")
    var dz = d.symbol("z", dt)
    var do_ = d.symbol("o", dt)
    var dspec = d.specification(["c", "d"], _witness(d, dt, dz, do_))
    var cs = dspec.constants()
    assert_equal(len(cs), 2, "one constant per name")
    assert_equal(cs[0].format(), "c")
    assert_equal(cs[1].format(), "d")
    assert_equal(dspec.law().format(), "⊢ c = z ∧ d = o", "the law")
    assert_equal(d.cite(dspec.law()).format(), "⊢ c = z ∧ d = o", "cited")
    _ = bank.committed()


def test_axiom_witness_and_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var z = d.symbol("z", t)
    var x = d.bound_var("x", t)
    var ax = d.axiom("some_z", forall(x, implies(x == z, x == z)))
    var spec = d.specification(["e"], ax)
    assert_true("axioms: some_z" in spec.law().format(), "a law from an axiom witness assumes it")
    var shape = Int(LibErrorKind.SHAPE.code)
    assert_equal(_kind(d, List[String](), ax), shape, "no names")
    assert_equal(_kind(d, ["f", "f"], ax), shape, "a repeated name")
    assert_equal(_kind(d, ["f", "g"], ax), shape, "fewer universals than names")
    assert_equal(_kind(d, ["e"], ax), Int(LibErrorKind.KERNEL.code), "a used name")
    # A specification made in a discarded transaction is stale; the session goes on.
    var tx = d.transaction()
    var gone = d.specification(["g"], ax)
    tx.discard()
    var stale = False
    try:
        _ = gone.law()
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "a specification made in a discarded transaction is stale")
    _ = d.cite(d.specification(["g"], ax).law())
    # A law retained through a commit keeps its part: citing it reads the law's row, not the declaration's part 0.
    var outer = d.transaction()
    var kept_spec = d.specification(["h"], ax)
    var law = kept_spec.law()
    var before = d.cite(law).format()
    var kept = outer.commit(facts=[law]).facts()[0]
    assert_equal(kept._part, law._part, "the retained law's part")
    assert_equal(d.cite(kept).format(), before, "the retained law cites as the law")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_specification()
    test_axiom_witness_and_refusals()
    print("test_ws_session_specifications: ok")


def main() raises:
    run()
