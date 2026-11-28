"""`show(session, Expr, budget)` over a `Session` on a proof-DAG bank.

1. **The text.** Constants, applications (whole and partial), an equation, a λ and nested λs, a let, a local
   applied, and a ∀ over an equation are printed by `show` at the default bound and at bounds 0, 1 and 3, and each
   text is checked against its expected text, with a non-core declaration's `#index` suffix renamed by first
   occurrence so the expectation does not depend on the core's declaration count. A local prints as `v<i>`, `i` its
   first occurrence in the printout from 0 (L1.5): one local prints alike wherever it recurs, and distinct locals
   apart. Bound variables, core names, infix and prefix connectives, delimiters and ellipses are checked as printed.
2. **Locals in a fork.** The fork's local and the parent's local read in the fork each print `v0` alone: the text
   depends on no row.
3. **The index overload** prints the same text, and refuses another session's index. An index needs no `refresh`:
   the session's signature grows under it, and it resolves and prints what is declared after it was made.
4. **Refusals:** another session's term is `WRONG_KERNEL`, a stale handle `KERNEL`, a negative bound `SHAPE`, an
   exhausted allowance `LIMIT`; a refusal authors nothing.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, HeadId, NodeId
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_rows import _atom_row, _settle
from judgment_shell._ws_handles import Expr, dag_arrow, forall, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_show import show
from judgment_shell._dag_views import HeadIndex
from library.support.dag_identity import checked_bank


def _let(d: Session, lam: Expr, value: Expr) raises -> Expr:
    # The DAG sessions author no let: intern `let:τ = v. body` from a λ's type and body, as test_dag_views does.
    ref st = d._state[]
    var view = st.ws[][].view()
    var node = NodeId(lam.node())
    var children: List[NodeId] = [view.child(node, 0), NodeId(value.node()), view.child(node, 1)]
    var b = Budget(UInt64.MAX)
    var made = st.engine.w[].intern_node(HeadId(view.core().let_), 0, Span(children), b)
    _settle(st)
    return Expr(d._state, st.epoch, _atom_row(st, made.index, String("let"), -1))


def _is_digit(b: UInt8) -> Bool:
    return b >= UInt8(ord("0")) and b <= UInt8(ord("9"))


def _numbered(text: String) -> String:
    # The declaration numbering renamed by first occurrence: `name#<index>` to `name#<k>`. Everything else,
    # locals included, is kept as printed.
    var decls = List[String]()
    var out = String()
    var bytes = text.as_bytes()
    var i = 0
    while i < len(bytes):
        if bytes[i] == UInt8(ord("#")):
            var j = i + 1
            while j < len(bytes) and _is_digit(bytes[j]):
                j += 1
            var key = String(StringSlice(unsafe_from_utf8=bytes[i + 1:j]))
            var k = -1
            for n in range(len(decls)):
                if decls[n] == key:
                    k = n
            if k < 0:
                k = len(decls)
                decls.append(key)
            out += String("#", k)
            i = j
            continue
        out += String(StringSlice(unsafe_from_utf8=bytes[i:i + 1]))
        i += 1
    return out^


def test_text() raises:
    var budget = Budget(100000000)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    var d = Session._over(bank, bv, 0, bv.top())
    var dt = d.declare_type("t")
    var da = d.symbol("a", dt)
    var dg = d.symbol("g", dag_arrow(dt, dag_arrow(dt, dt)))
    var dx = d.bound_var("x", dt)
    var dy = d.bound_var("y", dt)
    var df = d.bound_var("f", dag_arrow(dt, dt))
    var news: List[Expr] = [
        da,
        dg,
        dg(da, da),
        dg(da),
        da == dg(da, da),
        dag_lambda(dx, dg(dx, da)),
        dag_lambda(dx, dag_lambda(dy, dg(dx, dy))),
        _let(d, dag_lambda(dy, dg(dy, da)), da),
        df(da),
        forall(dx, dx == da),
    ]
    # Per term: the text at the default bound, then at bounds 0, 1 and 3.
    var texts: List[List[String]] = [
        ["a#0", "…", "a#0", "a#0"],
        ["g#0", "…", "g#0", "g#0"],
        ["g#0(a#1, a#1)", "…", "g#0(…)", "g#0(a#1, a#1)"],
        ["g#0(a#1)", "…", "g#0(…)", "g#0(a#1)"],
        ["(a#0 = g#1(a#0, a#0))", "…", "(… = …)", "(a#0 = g#1(…))"],
        ["(λx0:t#0. g#1(x0, a#2))", "…", "(λx0:…. …)", "(λx0:t#0. g#1(…))"],
        ["(λx0:t#0. (λx1:t#0. g#1(x0, x1)))", "…", "(λx0:…. …)", "(λx0:t#0. (λx1:…. …))"],
        ["(let x0:t#0 = a#1 in g#2(x0, a#1))", "…", "(let x0:… = … in …)", "(let x0:t#0 = a#1 in …)"],
        ["v0(a#0)", "…", "…(…)", "v0(a#0)"],
        ["forall[t#0]((λx0:t#0. (x0 = a#1)))", "…", "forall[…](…)", "forall[t#0]((λx0:…. …))"],
    ]
    var bounds: List[Int] = [0, 1, 3]
    var heads = HeadIndex(d, budget)
    for i in range(len(news)):
        var text = show(d, news[i], budget)
        assert_equal(_numbered(text), texts[i][0], String("term ", i))
        for k in range(len(bounds)):
            assert_equal(_numbered(show(d, news[i], budget, bounds[k])), texts[i][k + 1],
                         String("term ", i, " at bound ", bounds[k]))
        # The index overload prints as the session does.
        assert_equal(show(d, heads, news[i], budget), text, String("term ", i, " by index"))
    # Locals by first occurrence, left to right: f, then y, then x; a repeated local keeps its number.
    assert_equal(_numbered(show(d, dg(df(dy), dx), budget)), "g#0(v0(v1), v2)", "locals by first occurrence")
    assert_equal(_numbered(show(d, dg(dx, dx), budget)), "g#0(v0, v0)", "a repeated local")
    assert_equal(show(d, dy, budget), "v0", "a local alone")


def test_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    var d = Session._over(bank, bv, 0, bv.top())
    var other = Session._over(bank, bv, 0, bv.top())
    var budget = Budget(1000000)
    var dt = d.declare_type("t")
    var da = d.symbol("a", dt)
    var dx = d.bound_var("x", dt)
    var term = dag_lambda(dx, dx == da)
    var rows = len(d._state[].syntax)
    var top = d._state[].ws[][].view().top()
    var refused = False
    try:
        _ = show(other, term, budget)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "another session's term is WRONG_KERNEL")
    refused = False
    try:
        _ = show(d, HeadIndex(other, budget), term, budget)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "another session's index is WRONG_KERNEL")
    refused = False
    try:
        _ = show(d, term, budget, -1)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a negative bound is SHAPE")
    var tiny = Budget(3)
    refused = False
    try:
        _ = show(d, term, tiny)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused, "an exhausted allowance is LIMIT")
    assert_equal(len(d._state[].syntax), rows, "show authors nothing")
    assert_true(d._state[].ws[][].view().top() == top, "show writes no row")
    # A stale handle: its row was discarded with its transaction.
    var tx = d.transaction()
    var s = d.symbol("s", dt)
    tx.discard()
    refused = False
    try:
        _ = show(d, s, budget)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "a stale handle is KERNEL")


def test_fork_locals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    var d = Session._over(bank, bv, 0, bv.top())
    var budget = Budget(1000000)
    var dt = d.declare_type("t")
    var dx = d.bound_var("x", dt)
    assert_equal(show(d, dx, budget), "v0", "the session's local")
    var f = d.fork()
    var ft = f.declare_type("u")
    var fz = f.bound_var("z", ft)
    assert_equal(show(f, fz, budget), "v0", "the fork's local")
    # The parent's local, read in the fork, prints by its occurrence too.
    ref st = f._state[]
    var parent_x = Expr(f._state, st.epoch, _atom_row(st, dx.node(), String("x"), -1))
    assert_equal(show(f, parent_x, budget), "v0", "the parent's local in the fork")


def test_index_sees_later_declarations() raises:
    # A session's index reads the session's current rows, so a declaration made after the index resolves through it
    # and prints through it.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    var d = Session._over(bank, bv, 0, bv.top())
    var budget = Budget(1000000)
    var heads = HeadIndex(d, budget)
    var dt = d.declare_type("t")
    var da = d.symbol("late", dt)
    var view = d._state[].ws[][].view()
    var head = view.node(NodeId(da.node())).head.index
    assert_true(Bool(heads.declaration(UInt64(head))), "a later declaration's head resolves through an earlier index")
    var text = show(d, heads, da, budget)
    assert_equal(text, show(d, da, budget), "an earlier index prints a later term as the session does")
    assert_true(text.startswith("late#"), "printed by its name and the session's declaration index")


def main() raises:
    test_text()
    test_index_sees_later_declarations()
    test_fork_locals()
    test_refusals()
    print("dag show: ok")
