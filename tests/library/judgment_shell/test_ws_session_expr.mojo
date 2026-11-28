"""Expression building in a session over a bank snapshot (G6, G9).

Each expression prints its expected text, and each refused construction is
refused with its expected kind and, for a library refusal, message. A session
over a bank snapshot and a fresh public session author alike. An operation
that fails truncates the workspace; a type or expression handle to a row it
dropped is stale.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_NODE
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import Session
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_state import _DagTypeSyntax
from judgment_shell._ws_rows import TypeExpr, _atom_row
from judgment_shell._ws_handles import Expr, dag_arrow, compare, dag_exists, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _err(e: LibError) -> String:
    return String(e.kind, ": ", e.message)


def test_expressions() raises:
    """Types, constants, connectives and binders print with the session's precedence and grouping."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    # Types and constants.
    var dnat = d.declare_type("nat")
    var dnn = dag_arrow(dnat, dnat)
    assert_equal(dnn.format(), "nat → nat", "an arrow")
    assert_equal(dag_arrow(dnn, dnat).format(), "(nat → nat) → nat", "an arrow in a domain is grouped")
    var dzero = d.symbol("zero", dnat)
    var dsuc = d.symbol("suc", dnn)
    var dp = d.symbol("p", d.prop_type())
    var dq = d.symbol("q", d.prop_type())
    assert_equal(dsuc(dsuc(dzero)).format(), "suc(suc(zero))", "applications")
    assert_equal((dzero == dsuc(dzero)).format(), "zero = suc(zero)", "an equation")
    assert_equal((dp & dq | ~dp).format(), "p ∧ q ∨ ¬p", "connectives by precedence")
    assert_equal((dp & (dq | dp)).format(), "p ∧ (q ∨ p)", "authored grouping")
    assert_equal(implies(implies(dp, dq), dp).format(), "(p → q) → p", "→ groups its left")
    assert_equal(implies(dp, implies(dq, dp)).format(), "p → q → p", "→ to the right")
    assert_equal((d.true_() & ~d.false_()).format(), "True ∧ ¬False", "truth values")
    # Binders.
    var dx = d.bound_var("x", dnat)
    assert_equal(forall(dx, dx == dx).format(), "∀x:nat. x = x", "a universal")
    assert_equal(dag_exists(dx, dsuc(dx) == dzero).format(), "∃x:nat. suc(x) = zero", "an existential")
    assert_equal(dag_lambda(dx, dsuc(dx)).format(), "λx:nat. suc(x)", "a function")
    assert_equal((dp & forall(dx, dx == dzero)).format(), "p ∧ (∀x:nat. x = zero)", "a binder inside ∧")
    # Refusals: the kind, and the message of a library refusal.
    assert_equal(_refusal(d, 0), "SHAPE: Prop is reserved for the built-in proposition type", "a type named Prop")
    assert_equal(_refusal(d, 1), "KERNEL", "a symbol name declared twice")
    assert_equal(_refusal(d, 2), "KERNEL", "a conjunction with a term that is not a proposition")
    assert_equal(_refusal(d, 3), "KERNEL", "an ill-typed application")
    assert_equal(_refusal(d, 4), "KERNEL", "an equation across types")
    _ = bank.committed()


def _refusal(d: Session, which: Int) raises -> String:
    """The refusal of construction `which`: its kind, and for a library refusal its message too."""
    try:
        if which == 0:
            _ = d.declare_type("Prop")
        elif which == 1:
            _ = d.symbol("zero", d.declare_type("other"))
        elif which == 2:
            _ = d.symbol("zero.p", d.prop_type()) & d.symbol("one", d.declare_type("t2"))
        elif which == 3:
            var t3 = d.declare_type("t3")
            _ = d.symbol("f3", dag_arrow(t3, t3))(d.true_())
        else:
            var t4 = d.declare_type("t4")
            _ = d.symbol("a4", t4) == d.true_()
    except e:
        if e.kind == LibErrorKind.KERNEL:
            return String(e.kind)
        return _err(e)
    return String()


def _author(mut s: Session) raises -> List[String]:
    """Author a small theory, expressions and steps in `s` and return their printed forms."""
    var out = List[String]()
    var nat = s.declare_type("nat")
    var nn = dag_arrow(nat, nat)
    var zero = s.symbol("zero", nat)
    var suc = s.symbol("suc", nn)
    var p = s.symbol("p", s.prop_type())
    var q = s.symbol("q", s.prop_type())
    var x = s.bound_var("x", nat)
    out.append(dag_arrow(nn, nat).format())
    out.append(suc(suc(zero)).format())
    out.append((p & q | ~p).format())
    out.append(implies(implies(p, q), p).format())
    out.append(forall(x, suc(x) == zero).format())
    out.append(dag_lambda(x, suc(x)).format())
    var truth = s.prove_step("alike.truth", s.truth(s.base()))
    out.append(truth.format())
    var ax = s.axiom("alike.ax", forall(x, x == x))
    out.append(s.cite(ax).statement().format())
    return out^


def test_snapshot_and_fresh_sessions_author_alike() raises:
    """A session over a bank snapshot and a fresh public session author the same theory, expressions and steps
    alike: each prints the same text."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var fresh = _author(s)
    var over = _author(d)
    assert_equal(len(fresh), len(over), "the same number of printed forms")
    for i in range(len(fresh)):
        assert_equal(fresh[i], over[i], String("printed form ", i))
    _ = bank.committed()


def test_stale_handles() raises:
    # An ill-typed application builds its node, then is refused and truncated (G9). A type handle and an expression
    # handle to that node, made at the generation before, are stale (G6), and stay stale after a later expression
    # reuses the node's id.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var f = d.symbol("f", dag_arrow(t, t))
    var a = d.symbol("a", t)
    ref st = d._state[]
    var generation = st.epoch
    var dropped = st.ws[][].mark().counts[T_NODE]
    var refused = False
    try:
        _ = f(d.true_())
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "f(True) is ill-typed")
    st.types.append(_DagTypeSyntax(dropped, String("dropped"), -1, -1, List[Int]()))
    var type_handle = TypeExpr(d._state, generation, len(st.types) - 1)
    var dropped_row = _atom_row(st, dropped, String("dropped"))
    var expr_handle = Expr(d._state, generation, dropped_row)
    for round in range(2):
        var stale_type = False
        try:
            _ = type_handle.format()
        except e:
            stale_type = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
        var stale_expr = False
        try:
            _ = expr_handle.node()
        except e:
            stale_expr = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
        assert_true(stale_type, "a type handle to a truncated node is stale")
        assert_true(stale_expr, "an expression handle to a truncated node is stale")
        var rejected = 0
        try:
            _ = type_handle.same_as(t)
        except e:
            rejected += Int(e.kind == LibErrorKind.KERNEL)
        try:
            _ = a.same_as(expr_handle)
        except e:
            rejected += Int(e.kind == LibErrorKind.KERNEL)
        assert_equal(rejected, 2, "identity checks both operands for staleness")
        if round == 0:
            # A later expression reuses the dropped id.
            var fa = f(a)
            assert_equal(fa.node(), dropped, "the dropped id is reused")
    _ = bank.committed()


def test_identity_and_format_limit() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var other = Session._over(bank, view, 0, view.top())
    var p = d.true_()
    var t = d.prop_type()
    assert_true(p.same_as(d.true_()) and t.same_as(d.prop_type()))
    assert_true(not p.same_as(d.false_()) and not t.same_as(dag_arrow(t, t)))
    assert_true(not p.same_as(other.true_()) and not t.same_as(other.prop_type()))
    var refused = False
    try:
        _ = compare(d, other.true_(), p)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "structural comparison authenticates the session's operands")
    var fact = d.prove_step("identity.truth", d.truth(d.base()))
    var text = fact.format()
    d.spend(d.work_remaining())
    var limited = False
    try:
        _ = fact.format()
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "formatting preserves the exhausted library allowance's error kind")
    d.add_work(10000)
    assert_equal(fact.format(), text)


def _warm_expression(which: Int, p: Expr, f: Expr) raises LibError -> Expr:
    if which == 0:
        return p == p
    if which == 1:
        return ~p
    return f(p)


def test_warm_authored_rows() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.prop_type()
    var p = d.symbol("p", t)
    var f = d.symbol("f", dag_arrow(t, t))
    # An authored atom costs label bytes + 1; an application costs label bytes + arity + 1.
    var costs: List[UInt64] = [6, 8, 2]
    for which in range(len(costs)):
        d.add_work(10000)
        var warmed = _warm_expression(which, p, f)
        var top = d._state[].ws[][].view().top()
        var rows = len(d._state[].syntax)
        d.spend(d.work_remaining() - (costs[which] - 1))
        var limited = False
        try:
            _ = _warm_expression(which, p, f)
        except e:
            limited = e.kind == LibErrorKind.LIMIT
        assert_true(limited, "even an interned application needs its authored rows")
        assert_equal(len(d._state[].syntax), rows, "no partial head or application")
        assert_equal(d.work_remaining(), costs[which] - 1)
        d.add_work(1)
        var repeated = _warm_expression(which, p, f)
        assert_true(repeated.same_as(warmed))
        assert_equal(d.work_remaining(), UInt64(0))
        assert_equal(d._state[].ws[][].view().top(), top)
        assert_equal(len(d._state[].syntax) - rows, 1 if which == 2 else 2)


def main() raises:
    test_expressions()
    test_snapshot_and_fresh_sessions_author_alike()
    test_stale_handles()
    test_identity_and_format_limit()
    test_warm_authored_rows()
    print("test_ws_session_expr: ok")
