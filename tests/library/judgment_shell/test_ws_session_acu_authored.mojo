"""Statements authored before an operator became ACU, used after it (P5.2; S4's post-ACU case).

A fact and a target authored while `add` was an ordinary constant are
nested spines; once `add` is an ACU operator the kernel's conclusions are
flattened. The session compares an authored statement with the kernel's
node once both are canonical for the current signature, and gives `convert`
its target in that form, keeping the authored text: the facts are used,
and converted to a target authored before the declaration. A target that
differs by more than ACU (another term) is still refused by the kernel.
The session lists add among its ACU constants
once declared. Citing such an axiom as a sequent row is refused by the kernel (its stored
statement is not canonical for the row's signature); `use` restates it.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, acu_constants, dag_arrow, forall
from judgment_shell.ws_session import Session
from judgment_shell._dag_views import dag_view
from library.support.dag_identity import checked_bank


def test_authored_before_acu() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var add = d.symbol("add", dag_arrow(t, dag_arrow(t, t)))
    var zero = d.symbol("zero", t)
    var a = d.symbol("a", t)
    var b = d.symbol("b", t)
    var c = d.symbol("c", t)
    var x = d.bound_var("x", t)
    var y = d.bound_var("y", t)
    var z = d.bound_var("z", t)
    var assoc = d.axiom("assoc", forall(x, forall(y, forall(z, add(add(x, y), z) == add(x, add(y, z))))))
    var comm = d.axiom("comm", forall(x, forall(y, add(x, y) == add(y, x))))
    var unit = d.axiom("unit", forall(x, add(zero, x) == x))
    # Authored while add is an ordinary constant: nested spines.
    var nested = d.axiom("nested", forall(x, forall(y, add(add(x, y), c) == add(c, add(y, x)))))
    var fixed = d.axiom("fixed", add(a, add(b, c)) == c)
    var target = add(add(a, b), c) == c
    var other = add(add(a, b), c) == a
    var budget = Budget(1_000_000)
    var add_decl = dag_view(d, add, budget)._constant_id()
    assert_false(add_decl in acu_constants(d, budget), "not yet ACU")
    var mono = d.define("alias_a", a)
    var header: List[TypeExpr] = [d.type_var("Unused")]
    var generic = d.define("generic_a", a, header_params=Optional(header^))
    var prior_symbol = mono.symbol()
    var prior_generic = generic.symbol([t])
    var captured = d.base()
    var early = dag_theorem(d, "early_reflexivity")
    var old_eq = a == a
    var old_sum = add(zero, a)
    var old_sum_eq = old_sum == old_sum
    _ = d.symbol("unrelated", t)
    d.require_expression_signature(captured, a == a)
    var before_registration = d.snapshot()
    _ = d.acu_operator(add, zero, assoc, comm, unit)
    var first = add(zero, a)
    var occurrences = [mono.symbol(), generic.symbol([t])]
    for occurrence in occurrences:
        var refused = False
        try:
            d.require_expression_signature(captured, occurrence)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "a fresh definition occurrence uses the current signature")
    d.checkout(before_registration)
    for reuse in range(2):
        if reuse:
            _ = d.acu_operator(add, zero, assoc, comm, unit)
        for stale in [first, occurrences[0], occurrences[1]]:
            var invalid = False
            try:
                _ = stale == a
            except e:
                invalid = e.kind == LibErrorKind.KERNEL
            assert_true(invalid, "a dropped construction signature invalidates even a surviving node")
        d.require_expression_signature(captured, prior_symbol)
        d.require_expression_signature(captured, prior_generic)
    var tx = d.transaction()
    var collapsed = add(zero, a)
    var kept = tx.commit(exprs=[collapsed, collapsed == a])
    assert_equal(kept.expressions()[0].node(), a.node())
    assert_equal(kept.expressions()[1].node(), old_eq.node())
    for expr in kept.expressions():
        var refused = False
        try:
            d.require_expression_signature(captured, expr)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "a later normalization needs its own canonical signature")
        d.require_expression_signature(d.base(), expr)
    d.require_expression_signature(captured, old_eq)
    var simple = d.eq_refl(captured, a).statement()
    d.require_expression_signature(captured, simple)
    assert_equal(simple.node(), old_eq.node())
    assert_true(old_sum.node() != kept.expressions()[0].node())
    var original = d.eq_refl(captured, old_sum).statement()
    d.require_expression_signature(captured, original)
    assert_equal(original.node(), old_sum_eq.node())
    assert_equal(original.format(), old_sum_eq.format())
    var rejected_term = False
    try:
        _ = d.eq_refl(captured, kept.expressions()[0])
    except e:
        rejected_term = e.kind == LibErrorKind.SHAPE
    assert_true(rejected_term, "later normalization cannot supply a term to an earlier proof")
    var rejected_goal = False
    try:
        early.goal(kept.expressions()[1])
    except e:
        rejected_goal = e.kind == LibErrorKind.SHAPE
    assert_true(rejected_goal, "a captured proof refuses a later expression with the same canonical node")
    early.goal(old_eq)
    early.rfl()
    assert_equal(early.finish().statement_node(), old_eq.node())
    var acu = acu_constants(d, budget)
    assert_true(add_decl in acu and len(acu) == 1, "add is the one ACU constant")
    # Used and cited after the declaration: the kernel flattens, the authored text stays.
    var used = d.use(d.base(), nested, [a, b])
    assert_equal(used.statement().format(), "add(add(a, b), c) = add(c, add(b, a))", "the authored text is kept")
    # The step's statement is the kernel's node (the authored row rebuilt canonical), its text unchanged.
    var fresh = add(add(a, b), c) == add(c, add(b, a))
    assert_equal(used.statement().node(), fresh.node(), "a canonical node, as an expression built after it")
    _ = d.prove_step("nested_ab", used)
    var cited = d.use(d.base(), fixed)
    # Converted to a target authored before the declaration: its canonical form is the row's.
    assert_equal(d.convert(cited, target).statement().format(), "add(add(a, b), c) = c", "a pre-ACU target")
    # A target that differs by more than ACU is the kernel's refusal.
    var got = -1
    try:
        _ = d.convert(cited, other)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "another term")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_authored_before_acu()
    print("test_ws_session_acu_authored: ok")


def main() raises:
    run()
