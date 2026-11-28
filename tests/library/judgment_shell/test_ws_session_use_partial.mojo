"""`Session.use` of a generic fact at type arguments that are partly type variables (P5.2).

Two facts over two type variables `a b`: an axiom `∀(x:a)(y:b). x = x ∧ y = y`, whose binders are bound variables, and
a theorem `∀(x:a)(y:b)(f:a → b). x = x ∧ y = y ∧ f = f` proved under fix frames and discharged, whose binders are those
frames' fixed variables. Each is used at one concrete type and one type variable, in both positions, the variable
either one of the fact's own parameters or a fresh one; at two concrete types; and at the parameters swapped and kept.
Every instance is used at the base frame and under a fixed frame.

The theorem at `[t, b]` was refused (SCOPE, DETAIL_CONTEXT): `x` is made again at its new type and `y` kept, so the
instance mixed `y`'s old fix frame chain with another.
"""
from std.memory import ArcPointer
from std.testing import assert_equal

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Fact, dag_arrow, forall
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _session(mut bank: DagBank) raises -> Session:
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    return Session._over(bank, view, 0, view.top())


def _instances(d: Session, fact: Fact, cases: List[List[TypeExpr]], names: List[String],
               expected: List[String]) raises -> Int:
    var failures = 0
    for i in range(len(cases)):
        for under in [False, True]:
            var frame = d.base()
            if under:
                frame = d.fix(frame, String("z", i), cases[i][0])[0]
            var where = "fixed" if under else "base"
            try:
                var text = d.use(frame, fact, List[Expr](), cases[i]).statement().format()
                if text != expected[i]:
                    print("WRONG", names[i], where, text)
                    failures += 1
            except e:
                print("FAIL", names[i], where, e)
                failures += 1
    return failures


def test_axiom_partial_instances() raises:
    var bank = DagBank()
    var d = _session(bank)
    var t = d.declare_type("t")
    var a = d.type_var("a")
    var b = d.type_var("b")
    var x = d.bound_var("x", a)
    var y = d.bound_var("y", b)
    var ax = d.axiom("ax", forall(x, forall(y, (x == x) & (y == y))))
    var g = d.type_var("g")
    var cases: List[List[TypeExpr]] = [[t, a], [t, b], [t, g], [b, t], [a, t], [g, t], [t, t], [b, a]]
    var names: List[String] = ["[t, a]", "[t, b]", "[t, g]", "[b, t]", "[a, t]", "[g, t]", "[t, t]", "[b, a]"]
    var expected = List[String]()
    for c in names:
        var ab = c[byte=1 : c.byte_length() - 1].split(", ")
        expected.append(String("∀x:", ab[0], ". ∀y:", ab[1], ". x = x ∧ y = y"))
    assert_equal(_instances(d, ax, cases, names, expected), 0, "every partial instance of the axiom is usable")


def test_theorem_partial_instances() raises:
    var bank = DagBank()
    var d = _session(bank)
    var t = d.declare_type("t")
    var u = d.declare_type("u")
    var a = d.type_var("a")
    var b = d.type_var("b")
    var fx = d.fix(d.base(), "x", a)
    var fy = d.fix(fx[0], "y", b)
    var ff = d.fix(fy[0], "f", dag_arrow(a, b))
    var p = d.and_intro(d.eq_refl(ff[0], fx[1]), d.and_intro(d.eq_refl(ff[0], fy[1]), d.eq_refl(ff[0], ff[1])))
    var th = d.prove_step("th", d.discharge(p, [ff[0], fy[0], fx[0]]))
    var g = d.type_var("g")
    var cases: List[List[TypeExpr]] = [[t, a], [t, b], [t, g], [b, t], [a, t], [g, t], [t, u], [b, a], [a, b]]
    var names: List[String] = ["[t, a]", "[t, b]", "[t, g]", "[b, t]", "[a, t]", "[g, t]", "[t, u]", "[b, a]",
                               "[a, b]"]
    var expected = List[String]()
    for c in names:
        var ab = c[byte=1 : c.byte_length() - 1].split(", ")
        expected.append(String("∀x:", ab[0], ". ∀y:", ab[1], ". ∀f:(", ab[0], " → ", ab[1],
                               "). x = x ∧ (y = y ∧ f = f)"))
    assert_equal(_instances(d, th, cases, names, expected), 0, "every partial instance of the theorem is usable")


def main() raises:
    test_axiom_partial_instances()
    test_theorem_partial_instances()
    print("ws session use partial: ok")
