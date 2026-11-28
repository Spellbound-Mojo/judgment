"""A class-level fact used at a type its declaration does not apply to (P5.2; the checker's `use`; K2.9).

A class-level ACU operator `combine[z]` sorts its operands at `z` but not at
the function type `F = Prop → Prop → z` (an instance of z's class). A fact
stated at `z` is stored in its normal form there, so its instance at `F` is
that order, which the authored statement rebuilt at `F` need not be: `use`
then authors the kernel's conclusion, keeping the terms as written and
naming a remaining universal `x·k`, fixed under the frame.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell._ws_handles import dag_arrow, forall
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_class_level_use() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var cb = d.class_("cu.Result")
    _ = cb.type_var("r")
    var result = cb.finish(d.true_())
    var a = d.type_var("a")
    var z = d.type_var("z", [result])
    _ = d.symbol("cu.combine", dag_arrow(a, dag_arrow(a, a)))
    _ = d.symbol("cu.zero", a)
    _ = d.symbol("cu.f", a)
    _ = d.symbol("cu.g", a)
    var witness = d.axiom("cu.function", result.membership(dag_arrow(a, z)))
    var plus = d.import_symbol("cu.combine", [z])
    var zero = d.import_symbol("cu.zero", [z])
    var u = d.bound_var("u", z)
    var v = d.bound_var("v", z)
    var x3 = d.bound_var("x3", z)
    var assoc = d.axiom("cu.assoc", forall(u, forall(v, forall(x3, plus(plus(u, v), x3)
                                                                                 == plus(u, plus(v, x3))))))
    var comm = d.axiom("cu.comm", forall(u, forall(v, plus(u, v) == plus(v, u))))
    var unit_law = d.axiom("cu.unit", forall(u, plus(zero, u) == u))
    _ = d.acu_operator(plus, zero, assoc, comm, unit_law)
    var arrow = UInt64(d._state[].ws[][].view().core().arrow)
    d._declare_instance(arrow, [List[UInt64](), [UInt64(result._decl)]], result, witness)
    # Stated after the declaration, so stored in the normal form at z.
    var fz = d.import_symbol("cu.f", [z])
    var gz = d.import_symbol("cu.g", [z])
    var swap = d.axiom("cu.swap", plus(gz, fz) == plus(fz, gz))
    var both = d.axiom("cu.both", forall(u, forall(v, plus(u, v) == plus(v, u))))
    var prop = d.prop_type()
    var carrier = dag_arrow(prop, dag_arrow(prop, z))
    var op = d.import_symbol("cu.combine", [carrier])
    var f = d.import_symbol("cu.f", [carrier])
    var g = d.import_symbol("cu.g", [carrier])
    var fx = d.fix(d.base(), "y", carrier)
    # At z the authored statement is the conclusion, as written.
    var at_z = d.use(d.base(), swap, type_args=[z]).statement().format()
    assert_equal(at_z, "cu.combine(cu.g, cu.f) = cu.combine(cu.f, cu.g)", "at z, as written")
    # At F the kernel keeps both orders, so the instance is the conclusion authored: one order on both sides.
    assert_true(op(f, g).node() != op(g, f).node(), "the kernel does not sort at F")
    var at_f = d.use(d.base(), swap, type_args=[carrier])
    var node = at_f.statement().node()
    assert_true(node == (op(f, g) == op(f, g)).node() or node == (op(g, f) == op(g, f)).node(), "the stored order")
    _ = d.prove_step("cu.swap_f", at_f)
    # With a fixed term: the term as written, the remaining universal as x·1 under the frame.
    var at_y = d.use(fx[0], both, [fx[1]], [carrier])
    assert_equal(at_y.statement().format(), "∀x·1:(Prop → Prop → z). cu.combine(x·1, y) = cu.combine(x·1, y)",
                 "the term as written, the remaining universal as x·1")
    _ = d.forall_intro(fx[0], at_y)


def run() raises:
    """Run the test's checks."""
    test_class_level_use()
    print("test_ws_session_class_use: ok")


def main() raises:
    run()
