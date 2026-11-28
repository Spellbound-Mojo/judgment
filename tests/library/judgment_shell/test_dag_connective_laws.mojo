"""The eight connective laws over the bank session (P5.2: `connective_laws`).

Each law is the expected closed statement (its variables in argument
order), rests on no assumption or axiom, and is declared as a theorem; an
exhausted allowance is a library limit and leaves the session usable.
"""
from std.memory import ArcPointer
from std.testing import assert_equal

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_connective_laws import connective_laws
from judgment_shell._ws_handles import Expr, Step, forall, dag_iff
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_laws() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var zero = Budget(0)
    var got = -1
    try:
        _ = connective_laws(d, zero)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "bounded")
    var budget = Budget(1_000_000)
    var laws = connective_laws(d, budget)
    var actual: List[Step] = [
        laws.and_assoc, laws.and_comm, laws.and_idem, laws.and_unit, laws.or_assoc, laws.or_comm, laws.or_idem,
        laws.or_unit,
    ]
    var prop = d.prop_type()
    var names: List[String] = ["and_assoc", "and_comm", "and_idem", "and_unit", "or_assoc", "or_comm", "or_idem",
                               "or_unit"]
    for number in range(8):
        var form = number % 4
        var a = d.bound_var(String("x", number), prop)
        var b = d.bound_var(String("y", number), prop) if form < 2 else a
        var c = d.bound_var(String("z", number), prop) if form == 0 else a
        var disjunction = number >= 4
        var lhs: Expr
        var rhs: Expr
        if form == 0:
            lhs = (a | b) | c if disjunction else (a & b) & c
            rhs = a | (b | c) if disjunction else a & (b & c)
        elif form == 1:
            lhs = a | b if disjunction else a & b
            rhs = b | a if disjunction else b & a
        elif form == 2:
            lhs = a | a if disjunction else a & a
            rhs = a
        else:
            lhs = a | d.false_() if disjunction else a & d.true_()
            rhs = a
        var expected = dag_iff(lhs, rhs)
        if form == 0:
            expected = forall(c, expected)
        if form < 2:
            expected = forall(b, expected)
        expected = forall(a, expected)
        assert_equal(actual[number].statement().node(), expected.node(), String("the shape of ", names[number]))
        assert_equal(len(actual[number].hypotheses()), 0, "no assumptions")
        assert_equal(len(actual[number].axioms()), 0, "constructive: no axioms")
        _ = d.prove_step(names[number], actual[number])
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_laws()
    print("test_dag_connective_laws: ok")


def main() raises:
    run()
