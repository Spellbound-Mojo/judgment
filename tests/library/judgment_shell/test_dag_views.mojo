"""Views over a `Session` on a proof-DAG bank (L1.2, L1.3).

Terms built in a session are read through the views recursively into a shape — form, declaration names, arity,
children, binder types, let values and opened bodies — and each shape is checked against its expected text. Then
locals by identity, heads, atomicity and refusals.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, HeadId, NodeId, DeclId as DagDecl
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_state import _pool_string
from judgment_shell._ws_rows import TypeExpr, _atom_row, _settle
from judgment_shell._ws_handles import Expr, Frame, dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._ws_handles import forall, implies
from judgment_core.checker_base import (
    K_APPLY, K_CONSTANT, K_LAMBDA, K_LET, K_LITERAL, K_LOCAL, K_TVAR, K_TYPE_CONSTRUCTOR, LOCAL_FLAG,
)
import judgment_shell._dag_views as dv
from judgment_shell._dag_views import (
    HeadIndex, TermView, TypeView, let_value, open_binder, dag_type_view, dag_view,
)
from library.support.dag_identity import checked_bank


# ------------------------------------------------------------------ shapes


struct _New:
    var d: Session
    var opened: Int

    def __init__(out self, var d: Session):
        self.d = d^
        self.opened = 0

    def type_shape(mut self, t: TypeExpr, mut budget: Budget) raises -> String:
        var v = dag_type_view(self.d, t, budget)
        if v.kind() == TypeView.VARIABLE:
            return String("'", v.variable()[0])
        if v.kind() == TypeView.ARROW:
            var a = v.arrow()[0]
            var c = v.arrow()[1]
            return String("(", self.type_shape(a, budget), " -> ", self.type_shape(c, budget), ")")
        var text = String(_decl_name(self.d, v._constructor_id()), "[")
        var args = v.constructor()[1].copy()
        for a in args:
            text += self.type_shape(a, budget) + ";"
        return text + "]"

    def shape(mut self, t: Expr, frame: Frame, mut budget: Budget) raises -> String:
        var v = dag_view(self.d, t, budget)
        if v.kind() == TermView.CONSTANT:
            var text = String("C:", _decl_name(self.d, v._constant_id()), "[")
            var types = v.constant()[1].copy()
            for a in types:
                text += self.type_shape(a, budget) + ";"
            return text + "]"
        if v.kind() == TermView.APPLY:
            var f = v.apply()[0]
            var args = v.apply()[1].copy()
            var text = String("A(", self.shape(f, frame, budget), " |")
            for a in args:
                text += " " + self.shape(a, frame, budget)
            return text + ")"
        if v.kind() == TermView.LOCAL:
            return "V"
        if v.kind() == TermView.LAMBDA or v.kind() == TermView.LET:
            self.opened += 1
            var opened = open_binder(self.d, frame, t, String("o", self.opened), budget)
            if v.kind() == TermView.LAMBDA:
                var ty = v.lambda_()[0]
                return String("L:", self.type_shape(ty, budget), ".", self.shape(opened[2], opened[0], budget))
            var value = let_value(self.d, t, budget)
            return String("T:", self.type_shape(v.let_(), budget), "=", self.shape(value, frame, budget), ".",
                          self.shape(opened[2], opened[0], budget))
        return "literal"


def _decl_name(d: Session, decl: UInt32) raises -> String:
    var view = d._state[].ws[][].view()
    return _pool_string(view, view.decl(DagDecl(decl)).name)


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


def test_view_shapes() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    var n = _New(Session._over(bank, bv, 0, bv.top()))
    var budget = Budget(1000000)
    var dt = n.d.declare_type("t")
    var da = n.d.symbol("a", dt)
    var dg = n.d.symbol("g", dag_arrow(dt, dag_arrow(dt, dt)))
    var dx = n.d.bound_var("x", dt)
    var dy = n.d.bound_var("y", dt)
    var df = n.d.bound_var("f", dag_arrow(dt, dt))
    var new_terms: List[Expr] = [
        da,
        dg,
        dg(da, da),
        dg(da),
        da == dg(da, da),
        dag_lambda(dx, dg(dx, da)),
        dag_lambda(dx, dag_lambda(dy, dg(dx, dy))),
        _let(n.d, dag_lambda(dy, dg(dy, da)), da),
        df(da),
    ]
    var shapes: List[String] = [
        "C:a[]",
        "C:g[]",
        "A(C:g[] | C:a[] C:a[])",
        "A(C:g[] | C:a[])",
        "A(C:core.eq[t[];] | C:a[] A(C:g[] | C:a[] C:a[]))",
        "L:t[].A(C:g[] | V C:a[])",
        "L:t[].L:t[].A(C:g[] | V V)",
        "T:t[]=C:a[].A(C:g[] | V C:a[])",
        "A(V | C:a[])",
    ]
    for i in range(len(new_terms)):
        assert_equal(n.shape(new_terms[i], n.d.base(), budget), shapes[i], String("term ", i))


def test_identity_heads_and_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    var d = Session._over(bank, bv, 0, bv.top())
    var budget = Budget(1000000)
    var dt = d.declare_type("t")
    var da = d.symbol("a", dt)
    var dx = d.bound_var("x", dt)
    # A local by identity: the bound variable's own row.
    var lv = dag_view(d, dx, budget)
    assert_true(lv.kind() == TermView.LOCAL, "a variable views as a local")
    assert_equal(lv._local_id(), d._state[].syntax[dx._row].local, "a local is its own row")
    # Heads resolve to their declarations; a structural head to none.
    var heads = HeadIndex(d, budget)
    var view = d._state[].ws[][].view()
    var head = view.node(NodeId(da.node())).head.index
    var cv = dag_view(d, da, budget)
    assert_equal(heads.declaration(UInt64(head)).value(), cv._constant_id(), "a constant's head names its declaration")
    assert_true(not heads.declaration(UInt64(view.core().app)), "a structural head names no declaration")
    # Opening a binder: a fresh local over the frame, and the body at it.
    var lam = dag_lambda(dx, dx == da)
    var opened = open_binder(d, d.base(), lam, "z", budget)
    assert_equal(opened[2].format(), "…", "an opened body is a session term")
    var bv2 = dag_view(d, opened[2], budget)
    assert_true(bv2.kind() == TermView.APPLY, "the opened body is the equation")
    var lhs = dag_view(d, bv2.apply()[1][0], budget)
    assert_equal(lhs._local_id(), d._state[].syntax[opened[1]._row].local, "the body is opened at the fresh local")
    # Refusals: each leaves the session as it was.
    var dy = d.bound_var("y", dt)
    var open_y = dag_lambda(dx, dx == dy)
    var rows = len(d._state[].syntax)
    var refused = False
    try:
        _ = open_binder(d, d.base(), da, "q", budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "opening a constant is SHAPE")
    refused = False
    try:
        _ = open_binder(d, d.base(), lam, "z", budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a used name is SHAPE")
    refused = False
    try:
        _ = let_value(d, lam, budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "let_value of a λ is SHAPE")
    refused = False
    try:
        _ = open_binder(d, d.base(), open_y, "w", budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a frame without the term's locals is SHAPE")
    assert_equal(len(d._state[].syntax), rows, "refusals author nothing")
    var other = Session._over(bank, bv, 0, bv.top())
    refused = False
    try:
        _ = dag_view(other, da, budget)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "a foreign handle is WRONG_KERNEL")
    var tiny = Budget(1)
    refused = False
    try:
        _ = dag_view(d, dx == da, tiny)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused, "an exhausted allowance is LIMIT")


def test_classes_are_the_kernels() raises:
    # The views' copies of the node classes are the kernel's.
    assert_equal(dv.K_LOCAL, K_LOCAL)
    assert_equal(dv.K_LAMBDA, K_LAMBDA)
    assert_equal(dv.K_LET, K_LET)
    assert_equal(dv.K_APPLY, K_APPLY)
    assert_equal(dv.K_TVAR, K_TVAR)
    assert_equal(dv.K_CONSTANT, K_CONSTANT)
    assert_equal(dv.K_TYPE_CONSTRUCTOR, K_TYPE_CONSTRUCTOR)
    assert_equal(dv.K_LITERAL, K_LITERAL)
    assert_equal(dv.LOCAL_FLAG, LOCAL_FLAG)


def test_views_go_stale() raises:
    # A view names declarations and locals by raw ids, which a discarded transaction frees and later rows reuse: its
    # accessors refuse them as stale, as a handle's operations do (G6).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    var d = Session._over(bank, bv, 0, bv.top())
    var budget = Budget(1000000)
    var dt = d.declare_type("t")
    var tx = d.transaction()
    var s1 = d.symbol("s1", dt)
    var v1 = dag_view(d, s1, budget)
    var x1 = d.bound_var("x1", dt)
    var l1 = dag_view(d, x1, budget)
    var t1 = dag_type_view(d, d.declare_type("u"), budget)
    var held_decl = v1._constant_id()
    _ = l1._local_id()
    _ = t1._constructor_id()
    tx.discard()
    var s2 = d.symbol("s2", dt)
    _ = d.bound_var("x2", dt)
    assert_equal(dag_view(d, s2, budget)._constant_id(), held_decl, "the next declaration reuses the freed id")
    var stale = 0
    try:
        _ = v1.constant()
    except e:
        stale += 1 if e.kind == LibErrorKind.KERNEL else 0
    try:
        _ = l1._local_id()
    except e:
        stale += 1 if e.kind == LibErrorKind.KERNEL else 0
    try:
        _ = t1.constructor()
    except e:
        stale += 1 if e.kind == LibErrorKind.KERNEL else 0
    assert_equal(stale, 3, "a held view's declaration, local and type constructor are stale (KERNEL)")


def _kind_of_name(v: TermView, mut budget: Budget) -> Int:
    # The refusal's kind code of `constant_name`, or -1 when it answers.
    try:
        _ = v.constant_name(budget)
        return -1
    except e:
        return Int(e.kind.code)


def test_constant_name() raises:
    # A constant's declaration by name: a plain and a polymorphic constant at type arguments (a composite child, which
    # `format`s as `…`); a specification's constant, an unnamed declaration, answers empty (as `dag_declarations`).
    # One unit and the name's bytes, charged before the read; a local is SHAPE, a discarded declaration KERNEL (G6),
    # an exhausted allowance LIMIT.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    var d = Session._over(bank, bv, 0, bv.top())
    var budget = Budget(1000000)
    var dt = d.declare_type("t")
    var sym = d.symbol("sym", dt)
    var before = budget.remaining
    assert_equal(dag_view(d, sym, budget).constant_name(budget), "sym", "a constant's name")
    assert_equal(before - budget.remaining, UInt64(1 + 1 + 3), "the view's unit, then one unit and three bytes")
    var a = d.type_var("a")
    _ = d.symbol("poly", dag_arrow(a, a))
    var at_t = d.import_symbol("poly", [dt])
    assert_equal(at_t.format(), "poly", "a constant at type arguments formats as its name")
    assert_equal(dag_view(d, at_t, budget).constant_name(budget), "poly", "named at type arguments")
    var z = d.symbol("z", dt)
    var x = d.bound_var("x", dt)
    var spec = d.specification(["e"], d.axiom("some_z", forall(x, implies(x == z, x == z))))
    var chosen = spec.constants()[0]
    assert_equal(dag_view(d, chosen, budget).constant_name(budget), "", "a specification's constant: unnamed")
    var shape = Int(LibErrorKind.SHAPE.code)
    assert_equal(_kind_of_name(dag_view(d, x, budget), budget), shape, "a local is SHAPE")
    var tx = d.transaction()
    var gone = dag_view(d, d.symbol("gone", dt), budget)
    tx.discard()
    _ = d.symbol("next", dt)
    assert_equal(_kind_of_name(gone, budget), Int(LibErrorKind.KERNEL.code), "a discarded declaration is stale")
    var held = dag_view(d, sym, budget)
    var tiny = Budget(3)
    assert_equal(_kind_of_name(held, tiny), Int(LibErrorKind.LIMIT.code), "an allowance short of the bytes is LIMIT")


def main() raises:
    test_classes_are_the_kernels()
    test_view_shapes()
    test_identity_heads_and_refusals()
    test_views_go_stale()
    test_constant_name()
    print("dag views: ok")
