"""`function_acu_move`: ACU rearrangement at a function type is closed by the operator's laws (K2.9, Y-15; P5.2).

A class-level ACU operator `combine[z]` does not apply at a function type `F = Prop → Prop → z`, so the kernel keeps
`f ⊕ g` and `g ⊕ f` apart there. The bridge moves `f ⊕ g = f ⊕ g` to `f ⊕ g = g ⊕ f`, to the curried
`(f ⊕ g) True = (g ⊕ f) True`, under binders, with the unit dropped, and through regrouping and insertion, by the
laws at `F`, and through a let reduced by ζ (convert with no unfolding list). A statement that is
not a rearrangement is refused with no rows left (G9), and exhaustion is `LIMIT`. The steps are built in the session
directly (`eq_refl`, `forall_intro`) rather than by `use` of a stored class-level theorem, as the old test's
`fa.swap` did.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, HeadId, NodeId, T_PROOF
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_rows import TypeExpr, _atom_row, _settle
from judgment_shell._ws_handles import Expr, Fact, Step, dag_arrow, compare, forall, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_function_acu import function_acu_move
from library.support.dag_identity import checked_bank


def _laws(d: Session, f: Expr, unit: Expr, kind: TypeExpr, tag: String) raises -> List[Fact]:
    var u = d.bound_var(String(tag, "_u"), kind)
    var v = d.bound_var(String(tag, "_v"), kind)
    var w = d.bound_var(String(tag, "_w"), kind)
    var law = f(f(u, v), w) == f(u, f(v, w))
    var assoc = d.axiom(String(tag, ".assoc"), forall(u, forall(v, forall(w, law))))
    var comm = d.axiom(String(tag, ".comm"), forall(u, forall(v, f(u, v) == f(v, u))))
    var unit_law = d.axiom(String(tag, ".unit_law"), forall(u, f(unit, u) == u))
    return [assoc, comm, unit_law]


def _let(d: Session, lam: Expr, value: Expr) raises -> Expr:
    # The DAG sessions author no let: intern `let:τ = v. body` from a λ's type and body, as a test may, and settle it.
    ref st = d._state[]
    var view = st.ws[][].view()
    var node = NodeId(lam.node())
    var children: List[NodeId] = [view.child(node, 0), NodeId(value.node()), view.child(node, 1)]
    var b = Budget(UInt64.MAX)
    var made = st.engine.w[].intern_node(HeadId(view.core().let_), 0, Span(children), b)
    _settle(st)
    return Expr(d._state, st.epoch, _atom_row(st, made.index, String("let"), -1))


def _proofs(d: Session) raises -> Int:
    var view = d._state[].ws[][].view()
    return Int(view.counts_at(view.top())[T_PROOF])


def _reaches(d: Session, step: Step, statement: Expr, mut budget: Budget, what: String) raises:
    var moved = function_acu_move(d, step, statement, budget)
    assert_true(Bool(moved), what)
    assert_equal(moved.value().statement().node(), statement.node(), what)


def _refused(d: Session, step: Step, statement: Expr, mut budget: Budget, what: String) raises:
    var rows = _proofs(d)
    assert_true(not function_acu_move(d, step, statement, budget), what)
    assert_equal(_proofs(d), rows, String(what, ": no rows are left"))


def test_function_acu() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    # Every symbol is declared before any variable is fixed: frames see earlier declarations only. The rearrangements
    # below scan a larger unrelated foundation, keeping law selection in declaration order.
    for i in range(40):
        _ = d.declare_type(String("fa.unrelated", i))
    var cb = d.class_("fa.Result")
    _ = cb.type_var("r")
    var result = cb.finish(d.true_())
    var a = d.type_var("a")
    var z = d.type_var("z", [result])
    _ = d.symbol("fa.combine", dag_arrow(a, dag_arrow(a, a)))
    _ = d.symbol("fa.zero", a)
    _ = d.symbol("fa.f", a)
    _ = d.symbol("fa.g", a)
    var witness = d.axiom("fa.function", result.membership(dag_arrow(a, z)))
    var plus = d.import_symbol("fa.combine", [z])
    var zero = d.import_symbol("fa.zero", [z])
    var laws = _laws(d, plus, zero, z, "fa")
    _ = d.acu_operator(plus, zero, laws[0], laws[1], laws[2])
    var arrow = UInt64(d._state[].ws[][].view().core().arrow)
    d._declare_instance(arrow, [List[UInt64](), [UInt64(result._decl)]], result, witness)
    var prop = d.prop_type()
    var carrier = dag_arrow(prop, dag_arrow(prop, z))
    var op = d.import_symbol("fa.combine", [carrier])
    var f = d.import_symbol("fa.f", [carrier])
    var g = d.import_symbol("fa.g", [carrier])
    var zf = d.import_symbol("fa.zero", [carrier])
    var t = d.true_()
    var bx = d.bound_var("bx", carrier)
    var by = d.bound_var("by", carrier)
    var hb = d.bound_var("hb", carrier)
    var base = d.base()
    var budget = Budget(100_000_000)
    # At F the kernel keeps both orders.
    var instance = d.eq_refl(base, op(f, g))
    assert_true(op(f, g).node() != op(g, f).node(), "the kernel does not sort at a function type")
    # f ⊕ g = g ⊕ f.
    _reaches(d, instance, op(f, g) == op(g, f), budget, "the laws at F move it to f ⊕ g = g ⊕ f")
    # The curried application (f ⊕ g) True = (g ⊕ f) True.
    var applied = d.congruence(instance, [d.eq_refl(base, t)])
    _reaches(d, applied, op(f, g)(t) == op(g, f)(t), budget, "and the curried (f ⊕ g) True = (g ⊕ f) True")
    # Under binders: ∀x y:F. x ⊕ y = y ⊕ x.
    var fx = d.fix(base, "x", carrier)
    var fy = d.fix(fx[0], "y", carrier)
    var scheme = d.forall_intro(fx[0], d.forall_intro(fy[0], d.eq_refl(fy[0], op(fx[1], fy[1]))))
    _reaches(d, scheme, forall(bx, forall(by, op(bx, by) == op(by, bx))), budget,
             "and under binders, ∀x y:F. x ⊕ y = y ⊕ x")
    # The unit drops: zero ⊕ (f ⊕ g) = g ⊕ f from the same instance.
    _reaches(d, instance, op(zf, op(f, g)) == op(g, f), budget, "the unit law closes zero ⊕ (f ⊕ g) = g ⊕ f")
    # A nontrivial left spine exercises merge-frame push and unwind.
    var left_chain = op(op(f, g), f)
    _reaches(d, d.eq_refl(base, left_chain), left_chain == op(f, op(f, g)), budget,
             "a nontrivial left chain merges by the laws")
    # A high atom, by the structural order, inserted past two low atoms: the insertion-frame path.
    var low = f
    var high = g
    if compare(d, low, high) > 0:
        low = g
        high = f
    var insertion_left = op(high, op(low, low))
    _reaches(d, d.eq_refl(base, insertion_left), insertion_left == op(low, op(low, high)), budget,
             "a high atom inserts through the lower-first chain")
    # Nested binders and a refusal under one.
    _reaches(d, scheme, forall(bx, forall(by, op(by, bx) == op(bx, by))), budget,
             "∀x y:F. y ⊕ x = x ⊕ y is reached")
    _refused(d, scheme, forall(bx, forall(by, op(bx, by) == op(bx, bx))), budget,
             "∀x y:F. x ⊕ y = x ⊕ x is refused")
    # Through a let: (let h = f ⊕ g in h) = g ⊕ f. The module reduces the let by `convert` (ζ, C1.5, which the
    # checker takes whatever the unfolding list is) and then moves the rearrangement.
    var let_term = _let(d, dag_lambda(hb, hb), op(f, g))
    _reaches(d, instance, let_term == op(g, f), budget, "a let is reduced by ζ, then rearranged")
    # convert itself: a let and its instance, with no unfolding list, accepted; an unrelated mismatch still refused.
    _ = d.convert(d.eq_refl(base, let_term), let_term == op(f, g))
    var mismatch = False
    try:
        _ = d.convert(d.eq_refl(base, let_term), let_term == op(g, g))
    except e:
        mismatch = e.kind == LibErrorKind.KERNEL
    assert_true(mismatch, "an unrelated mismatch is still refused")
    # Exhaustion is LIMIT, and leaves no rows.
    var rows = _proofs(d)
    var poor = Budget(3)
    var limited = False
    try:
        _ = function_acu_move(d, instance, op(f, g) == op(g, f), poor)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "exhaustion inside the bridge is LIMIT")
    assert_equal(_proofs(d), rows, "exhaustion leaves no rows")
    # A statement that is not a rearrangement is refused; so is one with no operator at a function type.
    _refused(d, instance, op(f, g) == op(g, g), budget, "f ⊕ g = g ⊕ g is refused")
    _refused(d, d.eq_refl(base, f), f == g, budget, "no operator at a function type")
    # The same statement is the step itself.
    _reaches(d, instance, op(f, g) == op(f, g), budget, "the step's own statement")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_function_acu()
    print("test_dag_function_acu: ok")


def main() raises:
    run()
