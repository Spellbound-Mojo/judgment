"""Definition transport over the bank session (P5.2: `transport`).

A polymorphic definition's equation transports an application under a
fixed variable's frame, and unfolds it at the head; eta contraction needs
an explicit extensionality fact and contracts only a scoped redex; a wrong
extensionality fact and an exhausted allowance are refused; an ACU
operator's flattened spine rebuilds as a right fold of a binary
replacement. Every result is proved as a theorem where it is closed.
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
from judgment_shell._dag_transport import replace_definitions, unfold_definition
from judgment_shell._dag_views import TermView, dag_view
from judgment_shell._ws_handles import Expr, Fact, dag_arrow, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_transport() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var a = d.type_var("a")
    var z = d.type_var("b")
    # Extensionality, and a wrong one (its conclusion another function).
    var f = d.bound_var("f", dag_arrow(a, z))
    var g = d.bound_var("g", dag_arrow(a, z))
    var x = d.bound_var("x", a)
    var pointwise = forall(x, f(x) == g(x))
    var ext = d.axiom("extensionality", forall(f, forall(g, implies(pointwise, f == g))))
    _ = d.symbol("arbitrary", dag_arrow(a, z))
    var arbitrary = d.import_symbol("arbitrary", [a, z])
    var wrong = d.axiom("wrong_extensionality", forall(f, forall(g, implies(pointwise, f == arbitrary))))
    # A polymorphic identity definition, at Prop on a fixed p.
    var y = d.bound_var("y", a)
    var identity = d.define("identity", dag_lambda(y, y))
    var p = d.fix(d.base(), "p", prop)
    var input = identity.symbol([prop])(p[1])
    var budget = Budget(1_000_000)
    var equations: List[Tuple[Expr, Fact]] = [(identity.symbol([prop]), identity.equation())]
    var result = replace_definitions(d, p[0], input, equations, budget)
    assert_equal(result.left.node(), input.node(), "the original")
    assert_equal(result.right.node(), p[1].node(), "a polymorphic definition's equation transports an application")
    var unfolded = unfold_definition(d, p[0], input, identity, budget)
    assert_equal(unfolded.right.node(), p[1].node(), "unfolded at the head")
    var refused = -1
    try:
        _ = unfold_definition(d, p[0], p[1], identity, budget)
    except e:
        refused = Int(e.kind.code)
    assert_equal(refused, Int(LibErrorKind.SHAPE.code), "another head")
    # Eta: λarg. function(arg) under a fixed function.
    var function = d.fix(d.base(), "function", dag_arrow(prop, prop))
    var arg = d.fix(function[0], "argument", prop)
    var expanded = dag_lambda(arg[1], function[1](arg[1]))
    var none = List[Tuple[Expr, Fact]]()
    var unchanged = replace_definitions(d, function[0], expanded, none, budget)
    assert_equal(unchanged.right.node(), expanded.node(), "eta needs explicit extensionality")
    var contracted = replace_definitions(d, function[0], expanded, none, budget, ext)
    assert_equal(contracted.right.node(), function[1].node(), "explicit extensionality contracts a scoped eta redex")
    var capturing = dag_lambda(arg[1], arg[1] & arg[1])
    var kept = replace_definitions(d, function[0], capturing, none, budget, ext)
    assert_equal(kept.right.node(), capturing.node(), "eta cannot export a function containing the binder")
    var closed = dag_lambda(arg[1], arg[1] & d.true_())
    _ = d.prove_step("closed_refl", replace_definitions(d, d.base(), closed, none, budget, ext).proof)
    refused = -1
    try:
        _ = replace_definitions(d, function[0], expanded, none, budget, wrong)
    except e:
        refused = Int(e.kind.code)
    assert_true(refused >= 0, "a wrong extensionality fact is refused")
    var short = Budget(0)
    refused = -1
    try:
        _ = replace_definitions(d, p[0], input, equations, short)
    except e:
        refused = Int(e.kind.code)
    assert_equal(refused, Int(LibErrorKind.LIMIT.code), "transport is bounded")
    # The session goes on after the refusals.
    assert_equal(replace_definitions(d, p[0], input, equations, budget).right.node(), p[1].node(), "again")
    _ = bank.committed()


def test_flattened() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var add = d.symbol("add", dag_arrow(t, dag_arrow(t, t)))
    var zero = d.symbol("zero", t)
    var x = d.bound_var("x", t)
    var y = d.bound_var("y", t)
    var z = d.bound_var("z", t)
    var assoc = d.axiom("assoc", forall(x, forall(y, forall(z, add(add(x, y), z) == add(x, add(y, z))))))
    var comm = d.axiom("comm", forall(x, forall(y, add(x, y) == add(y, x))))
    var unit = d.axiom("unit", forall(x, add(zero, x) == x))
    _ = d.acu_operator(add, zero, assoc, comm, unit)
    var binary = d.symbol("binary", dag_arrow(t, dag_arrow(t, t)))
    var replace = d.axiom("replace", add == binary)
    var p = d.symbol("p", t)
    var q = d.symbol("q", t)
    var r = d.symbol("r", t)
    var input = add(add(p, q), r)
    var allowance = Budget(1_000_000)
    var inspected = dag_view(d, input, allowance)
    assert_equal(inspected.kind(), TermView.APPLY, "an application")
    var args = inspected.apply()[1].copy()
    assert_equal(len(args), 3, "a flattened three-argument spine")
    var expected = binary(args[0], binary(args[1], args[2]))
    var equations: List[Tuple[Expr, Fact]] = [(add, replace)]
    var budget = Budget(1_000_000)
    var result = replace_definitions(d, d.base(), input, equations, budget, binary=[add], monomorphic=True)
    assert_equal(result.right.node(), expected.node(), "a right fold of the binary replacement")
    _ = d.prove_step("folded", result.proof)
    var used = 1_000_000 - budget.remaining
    # Every insufficient allowance is a library limit, and the session goes on.
    for limit in range(0, Int(used), 7):
        var attempt = Budget(UInt64(limit))
        var refused = -1
        try:
            _ = replace_definitions(d, d.base(), input, equations, attempt, binary=[add], monomorphic=True)
        except e:
            refused = Int(e.kind.code)
        assert_equal(refused, Int(LibErrorKind.LIMIT.code), String("an allowance of ", limit))
    var again = Budget(1_000_000)
    _ = replace_definitions(d, d.base(), input, equations, again, binary=[add], monomorphic=True)
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_transport()
    test_flattened()
    print("test_dag_transport: ok")


def main() raises:
    run()
