"""Type substitution over authored syntax in a session over a bank snapshot (P5.2; Definition Q-8's θ; G3, G9).

`_substitute_types` rebuilds an authored expression with type variables
replaced: `∀x:lst(a). append(x, x) = x` at `a := N` is the node authored
directly at `N`, and prints with its labels; a constant `pick[s]` of a
sorted parameter `s ∈ C` is rebuilt at `N`, which is not of `C`, as
import_symbol builds it: typing checks no sort, the row that applies θ
does (admissibility); a fixed variable whose type mentions the variable
is refused `SHAPE`; a type of exponentially many paths is substituted over
its distinct nodes. `cite(fact, type_args)` gives a generic axiom at `N`
and a generic subset's laws at `N` (its open law row, `inst`, then
`convert` to the closed law); another number of type arguments is
`SHAPE`, a type outside a parameter's sort is refused by the `inst` row
(admissibility) and accepted once it is of the sort.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell._authored_format import format_syntax
from judgment_shell.errors import LibErrorKind, _is_limit
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_terms import _substitute_types
from judgment_shell._ws_handles import Expr, dag_arrow, dag_exists, forall, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _at(d: Session, e: Expr, alpha: TypeExpr, tau: TypeExpr) raises -> Int:
    ref st = d._state[]
    return _substitute_types(st, e._row, [st.types[alpha._row].node], [tau._row])


def test_substitute_types() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var N = d.declare_type("N")
    var lst = d.type_constructor("lst", 1)
    var a = d.type_var("a")
    _ = d.symbol("append", dag_arrow(lst.apply([a]), dag_arrow(lst.apply([a]), lst.apply([a]))))
    var x = d.bound_var("x", lst.apply([a]))
    var ap = d.import_symbol("append", [a])
    var generic = forall(x, ap(x, x) == x)
    var out = _at(d, generic, a, N)
    var y = d.bound_var("y", lst.apply([N]))
    var direct = forall(y, d.import_symbol("append", [N])(y, y) == y)
    ref st = d._state[]
    assert_equal(st.syntax[out].node, direct.node(), "the instance is the node authored at N")
    assert_equal(format_syntax(st, out), "∀x:lst(N). append(x, x) = x", "with its labels")
    # A sorted variable at a type outside its sort: refused; inside it, accepted.
    var cb = d.class_("C")
    _ = cb.type_var("c")
    var cls = cb.finish(d.true_())
    var sv = d.type_var("s", [cls])
    _ = d.symbol("pick", sv)
    var pick = d.import_symbol("pick", [sv])
    var member = pick == pick
    # Typing does not check sorts: the instance at N is built before N is of C, as import_symbol builds it; the row
    # that applies θ checks admissibility (Definition Y-11).
    var early = _at(d, member, sv, N)
    assert_equal(st.syntax[early].node, (d.import_symbol("pick", [N]) == d.import_symbol("pick", [N])).node(),
                 "pick[N] = pick[N]")
    # A fixed variable whose type mentions a: SHAPE.
    var f = d.fix(d.base(), "f", lst.apply([a]))
    var fixed = f[1] == f[1]
    var shape = False
    try:
        _ = _at(d, fixed, a, N)
    except e:
        shape = "SHAPE" in String(e)
    assert_true(shape, "a fixed variable cannot be retyped")
    # A shared type: τᵢ₊₁ = pair(τᵢ, τᵢ) over a, depth 40, substituted over its 41 distinct nodes.
    var pair = d.type_constructor("pair", 2)
    var tower = a
    for _ in range(40):
        tower = pair.apply([tower, tower])
    var z = d.bound_var("z", tower)
    var big = _at(d, forall(z, z == z), a, N)
    assert_true(st.syntax[big].node != forall(z, z == z).node(), "rebuilt at N")
    var alphas = List[UInt32]()
    var values = List[Int]()
    for i in range(32):
        var unused = d.type_var(String("unused", i))
        alphas.append(st.types[unused._row].node)
        values.append(N._row)
    var truth = d.true_()
    var before = d.work_remaining()
    _ = _substitute_types(st, truth._row, [], [])
    var base_cost = before - d.work_remaining()
    before = d.work_remaining()
    var unchanged = _substitute_types(st, truth._row, alphas, values)
    assert_equal(st.syntax[unchanged].node, truth.node())
    assert_equal(before - d.work_remaining(), base_cost + UInt64(len(alphas)))
    d.spend(d.work_remaining() - UInt64(len(alphas) - 1))
    var syntax_size = len(st.syntax)
    var limited = False
    try:
        _ = _substitute_types(st, truth._row, alphas, values)
    except e:
        limited = _is_limit(e)
    assert_true(limited, "the header index is charged before construction")
    assert_equal(len(st.syntax), syntax_size)
    d.add_work(1000)
    _ = _substitute_types(st, truth._row, alphas, values)
    _ = bank.committed()


def test_cite_at_types() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var N = d.declare_type("N")
    var lst = d.type_constructor("lst", 1)
    var a = d.type_var("a")
    _ = d.symbol("append", dag_arrow(lst.apply([a]), dag_arrow(lst.apply([a]), lst.apply([a]))))
    var x = d.bound_var("x", lst.apply([a]))
    var ap = d.import_symbol("append", [a])
    var ax = d.axiom("append_self", forall(x, ap(x, x) == x))
    # A generic axiom at N.
    var at_n = d.cite(ax, [N]).format()
    assert_true("⊢ ∀x:lst(N). append(x, x) = x" in at_n, at_n)
    # A generic subset's laws at N: the open law row, inst, then convert to the closed law.
    var tt = d.type_var("t")
    var m = d.bound_var("m", lst.apply([tt]))
    var inhabited = d.axiom("list_inhabited", dag_exists(m, m == m))
    var sb = d.subset("pointed_list")
    var r = sb.type_var("r")
    var lv = sb.bound_var("l", lst.apply([r]))
    var sub = sb.finish(dag_lambda(lv, lv == lv), inhabited)
    var law = d.cite(sub.abs_rep(), [N]).format()
    assert_true("∀value:pointed_list(N). pointed_list_abs(pointed_list_rep(value)) = value" in law, law)
    var back = d.cite(sub.rep_abs(), [N]).format()
    assert_true("∀value:lst(N). (λl:lst(N). l = l)(value) = (pointed_list_rep(pointed_list_abs(value)) = value)" in back
                or "pointed_list_rep(pointed_list_abs(value)) = value" in back, back)
    # A generic theorem, stored in key form (Definition I-5): its parameters are found positionally, the authored
    # statement's first-occurring variables matching the stored key's.
    var fy = d.fix(d.base(), "y", lst.apply([a]))
    var thm = d.prove_step("lst_refl", d.forall_intro(fy[0], d.eq_refl(fy[0], fy[1])))
    var thm_n = d.cite(thm, [N]).format()
    assert_true("∀y:lst(N). y = y" in thm_n, thm_n)
    # Two parameters made in one order and occurring in the other: the type arguments follow first occurrence (S-3).
    var M = d.declare_type("M")
    var pair = d.type_constructor("pair", 2)
    var b = d.type_var("b")
    var fp = d.fix(d.base(), "q", pair.apply([b, a]))
    var swap = d.prove_step("pair_refl", d.forall_intro(fp[0], d.eq_refl(fp[0], fp[1])))
    var swap_nm = d.cite(swap, [N, M]).format()
    assert_true("∀q:pair(N, M). q = q" in swap_nm, swap_nm)
    # A generic subset over pair(v, u) with parameters [u, v]: abs_rep's first occurrence follows κ's (u, v), rep_abs's
    # the carrier's (v, u); both laws take the declared constructor order [u, v].
    var u0 = d.type_var("u0")
    var v0 = d.type_var("v0")
    var mp = d.bound_var("mp", pair.apply([u0, v0]))
    var pair_inhabited = d.axiom("pair_inhabited", dag_exists(mp, mp == mp))
    var pb = d.subset("swapped")
    var u = pb.type_var("u")
    var v = pb.type_var("v")
    var pv = pb.bound_var("w", pair.apply([v, u]))
    var swapped = pb.finish(dag_lambda(pv, pv == pv), pair_inhabited)
    var sw_ar = d.cite(swapped.abs_rep(), [N, M]).format()
    assert_true("∀value:swapped(N, M). swapped_abs(swapped_rep(value)) = value" in sw_ar, sw_ar)
    var sw_ra = d.cite(swapped.rep_abs(), [N, M]).format()
    assert_true("∀value:pair(M, N)." in sw_ra, sw_ra)
    # Another number of type arguments: SHAPE.
    var kind = -1
    try:
        _ = d.cite(ax, [N, N])
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.SHAPE.code), "another number of type arguments")
    # A type outside a parameter's sort: refused by the inst row (admissibility), then accepted once it is of the sort.
    var cb = d.class_("C")
    _ = cb.type_var("c")
    var cls = cb.finish(d.true_())
    var sv = d.type_var("s", [cls])
    _ = d.symbol("pick", sv)
    var pick = d.import_symbol("pick", [sv])
    var refl_pick = d.axiom("pick_refl", pick == pick)
    var sort_kind = -1
    try:
        _ = d.cite(refl_pick, [N])
    except e:
        sort_kind = Int(e.kind.code)
    assert_equal(sort_kind, Int(LibErrorKind.KERNEL.code), "N is not of C: the inst row refuses it")
    d.instance(N, cls, d.axiom("N_in_C", cls.membership(N)))
    _ = d.cite(refl_pick, [N])
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_substitute_types()
    test_cite_at_types()
    print("test_ws_session_type_subst: ok")


def main() raises:
    run()
