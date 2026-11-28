"""Transformation.apply retains the old checked function-ACU statement adaptation and its dependencies.

The class/law setup follows test_dag_function_acu: the operator stays unsorted at function type F, while checked
class laws prove its rearrangement. The transformation's input is the rearranged proposition; its supplied proof
starts with the distinct reflexivity proposition. Only the checked bridge may connect them.
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Fact, dag_arrow, forall
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._dag_proof_rules import _exhausted
from library.support.dag_identity import checked_bank


def _laws(d: Session, op: Expr, zero: Expr, kind: TypeExpr) raises -> List[Fact]:
    var x = d.bound_var("acu.x", kind)
    var y = d.bound_var("acu.y", kind)
    var z = d.bound_var("acu.z", kind)
    var assoc = d.axiom("acu.assoc", forall(x, forall(y, forall(z,
                                        op(op(x, y), z) == op(x, op(y, z))))))
    var comm = d.axiom("acu.comm", forall(x, forall(y, op(x, y) == op(y, x))))
    var unit = d.axiom("acu.unit", forall(x, op(zero, x) == x))
    return [assoc, comm, unit]


def test_checked_function_acu_apply() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=100000000)
    var builder = d.class_("acu.Result")
    _ = builder.type_var("r")
    var result_class = builder.finish(d.true_())
    var a = d.type_var("a")
    var z = d.type_var("z", [result_class])
    _ = d.symbol("acu.combine", dag_arrow(a, dag_arrow(a, a)))
    _ = d.symbol("acu.zero", a)
    _ = d.symbol("acu.f", a)
    _ = d.symbol("acu.g", a)
    var witness = d.axiom("acu.function", result_class.membership(dag_arrow(a, z)))
    var plus = d.import_symbol("acu.combine", [z])
    var zero = d.import_symbol("acu.zero", [z])
    var arrow = UInt64(d._state[].ws[][].view().core().arrow)
    d._declare_instance(arrow, [List[UInt64](), [UInt64(result_class._decl)]], result_class, witness)
    var prop = d.prop_type()
    var carrier = dag_arrow(prop, dag_arrow(prop, z))
    var op = d.import_symbol("acu.combine", [carrier])
    var f = d.import_symbol("acu.f", [carrier])
    var g = d.import_symbol("acu.g", [carrier])
    var left = op(f, g)
    var right = op(g, f)
    assert_true(left.node() != right.node())
    var wanted = left == right
    var earlier = dag_theorem(d, "before_laws", wanted)
    var captured_before_laws = earlier.transform(wanted)
    var earlier_input = d.eq_refl(earlier._state[].goals[earlier._goal].frame, left)
    var laws = _laws(d, plus, zero, z)
    var before_registration = dag_theorem(d, "before_registration", wanted)
    var captured_before_registration = before_registration.transform(wanted)
    var registration_frame = before_registration._state[].goals[before_registration._goal].frame
    var registration_input = d.eq_refl(registration_frame, left)
    for law in laws:
        d._require_step_scope(d.cite(law), registration_frame)
    _ = d.acu_operator(plus, zero, laws[0], laws[1], laws[2])
    assert_true(left.node() != right.node(), "the registered operator does not normalize at function type")
    var earlier_rows = d._state[].ws[][].view().top()
    var earlier_revision = captured_before_laws._proof[].goals[0].revision
    var refused = False
    try:
        _ = captured_before_laws.apply(earlier_input)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "later ACU laws cannot enter a captured transformation through statement adaptation")
    assert_equal(d._state[].ws[][].view().top(), earlier_rows)
    assert_equal(captured_before_laws._proof[].goals[0].revision, earlier_revision)
    assert_equal(captured_before_laws.output().node(), wanted.node())
    var registration_rows = d._state[].ws[][].view().top()
    var registration_revision = captured_before_registration._proof[].goals[0].revision
    refused = False
    try:
        _ = captured_before_registration.apply(registration_input)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "available laws do not expose an ACU registration made after capture")
    assert_equal(d._state[].ws[][].view().top(), registration_rows)
    assert_equal(captured_before_registration._proof[].goals[0].revision, registration_revision)
    assert_equal(captured_before_registration.output().node(), wanted.node())
    # A fresh capture sees the registration and must prove the same mismatch with those same laws.
    var parent = dag_theorem(d, "adapted", wanted)
    var change = parent.transform(wanted)
    var original = d.eq_refl(parent._state[].goals[parent._goal].frame, left)
    assert_true(original.statement().node() != wanted.node(), "the input evidence needs checked adaptation")
    var adapted = change.apply(original)
    assert_equal(adapted.statement().node(), wanted.node())
    var comm_used = False
    for name in adapted.axioms():
        comm_used = comm_used or name == "acu.comm"
    assert_true(comm_used, "the adaptation retains its checked commutativity dependency")

    # Measure the warmed authoring path. Constructor allowance is separate and ample, as in the other limit tests.
    d._state[].work.remaining = UInt64(1) << 40
    d._state[].budget.remaining = 100000000
    var before = d._state[].budget.remaining
    _ = change.apply(original)
    var cost = before - d._state[].budget.remaining
    assert_true(cost > 0)
    var rows = d._state[].ws[][].view().top()
    var context = change.context().format()
    var revision = change._proof[].goals[0].revision
    d._state[].work.remaining = UInt64(1) << 40
    d._state[].budget.remaining = cost - 1
    var exhausted = False
    try:
        _ = change.apply(original)
    except e:
        exhausted = _exhausted(e)
    d._state[].budget.remaining = 100000000
    assert_true(exhausted, "a short function-ACU application allowance must refuse")
    assert_equal(d._state[].ws[][].view().top(), rows, "failed adaptation leaves no row")
    assert_equal(change.context().format(), context)
    assert_equal(change._proof[].goals[0].revision, revision)
    var retry = change.apply(original)
    assert_equal(retry.statement().node(), wanted.node())
    parent.exact(retry)
    var theorem = parent.finish()
    comm_used = False
    for name in theorem.axioms():
        comm_used = comm_used or name == "acu.comm"
    assert_true(comm_used, "finishing the enclosing proof does not drop the adaptation's law")
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
