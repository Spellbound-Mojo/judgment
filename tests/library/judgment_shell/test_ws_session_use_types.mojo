"""A generic fact used at types in a session over a bank snapshot (P5.2; the checker's `use`; Definition Q-8's θ).

`use(frame, fact, terms, type_args)` instantiates the fact's own parameters
(its statement's type variables in first-occurrence order) at the types,
then its leading universals at the terms: the authored instance prints as
written at the types and is the kernel's conclusion. A wrong number of
type arguments is `SHAPE`; a type outside a parameter's sort is refused by
the row (`KERNEL`, admissibility), since authoring checks no sort; a later
part of a declaration is `UNSUPPORTED`. Several universals take their
instances at once, so a fixed variable can instantiate an outer one.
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
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import dag_arrow, forall, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_use_at_types() raises:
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
    var idem = d.axiom("idem", forall(x, d.import_symbol("append", [a])(x, x) == x))
    var t = d.symbol("t", lst.apply([N]))
    # At N with no term: the universal stays, over lst(N).
    var whole = d.use(d.base(), idem, type_args=[N])
    assert_equal(whole.statement().format(), "∀x:lst(N). append(x, x) = x", "at N")
    # At N and t: the instance; a theorem from it.
    var at_t = d.use(d.base(), idem, [t], [N])
    assert_equal(at_t.statement().format(), "append(t, t) = t", "at N and t")
    _ = d.prove_step("idem_t", at_t)
    # The same through the parameter itself: the identity instance.
    var same = d.use(d.base(), idem, type_args=[a])
    assert_equal(same.statement().format(), "∀x:lst(a). append(x, x) = x", "at a")
    # Refusals: a wrong number of type arguments (SHAPE), a term of the generic type at N (KERNEL).
    var got = -1
    try:
        _ = d.use(d.base(), idem, type_args=[N, N])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "two type arguments for one parameter")
    var u = d.symbol("u", lst.apply([a]))
    got = -1
    try:
        _ = d.use(d.base(), idem, [u], [N])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "a term of another type")
    # A sorted parameter at a type outside its sort: built, then refused by the row (admissibility).
    var cb = d.class_("C")
    _ = cb.type_var("c")
    var cls = cb.finish(d.true_())
    var sv = d.type_var("s", [cls])
    _ = d.symbol("pick", sv)
    var refl = d.axiom("pick_refl", d.import_symbol("pick", [sv]) == d.import_symbol("pick", [sv]))
    got = -1
    try:
        _ = d.use(d.base(), refl, type_args=[N])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "N is not of C")
    # Several universals at once, one instance a fixed variable: substituted simultaneously, so no intermediate term
    # mixes the fixed variable with a remaining bound one (a SCOPE refusal before).
    var fv = d.bound_var("fv", dag_arrow(N, N))
    var vn = d.bound_var("vn", N)
    var refl2 = d.axiom("refl2", forall(fv, forall(vn, fv(vn) == fv(vn))))
    var n0 = d.symbol("n0", N)
    # A universal left standing over a fixed instance (∀-elimination at x over ∀x∀y, S4's case): its binder is made
    # again on the instance's chain.
    var va = d.bound_var("va", N)
    var vb = d.bound_var("vb", N)
    var pair_eq = d.axiom("pair_eq", forall(va, forall(vb, va == vb)))
    # A binder rebinding one of the stripped variables: ∀x y. (∀x. Q(x)) ∧ R(x, y), the inner x untouched.
    _ = d.symbol("Q", dag_arrow(N, d.prop_type()))
    _ = d.symbol("R", dag_arrow(N, dag_arrow(N, d.prop_type())))
    var qq = d.import_symbol("Q")
    var rr = d.import_symbol("R")
    var sx = d.bound_var("sx", N)
    var sy = d.bound_var("sy", N)
    var shadow = d.axiom("shadow", forall(sx, forall(sy, forall(sx, qq(sx)) & rr(sx, sy))))
    var n1 = d.symbol("n1", N)
    var g = d.fix(d.base(), "g", dag_arrow(N, N))
    assert_equal(d.use(g[0], refl2, [g[1], n0]).statement().format(), "g(n0) = g(n0)", "a fixed instance")
    var xf = d.fix(d.base(), "xf", N)
    var one = d.forall_elim(d.cite(pair_eq), xf[1])
    assert_equal(one.statement().format(), "∀vb:N. xf = vb", "∀-elimination at a fixed variable")
    assert_equal(d.forall_elim(one, n0).statement().format(), "xf = n0", "and the next universal")
    assert_equal(d.use(xf[0], pair_eq, [xf[1]]).statement().format(), "∀vb:N. xf = vb", "use at a fixed variable")
    var inner = d.use(d.base(), shadow, [n0, n1])
    assert_equal(inner.statement().node(), (forall(sx, qq(sx)) & rr(n0, n1)).node(), "a rebinding binder")
    # Theorems, stored in key form (other type variable nodes, possibly reordered): the arguments follow the authored
    # statement's first occurrences. ∀y:lst(a). y = y at N, and ∀p:pair(b, a). p = p at N, M gives pair(N, M).
    var M = d.declare_type("M")
    var pair = d.type_constructor("pair", 2)
    var b = d.type_var("b")
    var fy = d.fix(d.base(), "ly", lst.apply([a]))
    var lst_refl = d.prove_step("lst_refl", d.forall_intro(fy[0], d.eq_refl(fy[0], fy[1])))
    assert_equal(d.use(d.base(), lst_refl, type_args=[N]).statement().format(), "∀ly:lst(N). ly = ly", "a theorem")
    var fp = d.fix(d.base(), "lp", pair.apply([b, a]))
    var pair_refl = d.prove_step("pair_refl", d.forall_intro(fp[0], d.eq_refl(fp[0], fp[1])))
    assert_equal(d.use(d.base(), pair_refl, type_args=[N, M]).statement().format(), "∀lp:pair(N, M). lp = lp",
                 "reordered variables")
    # A definition: its parameters are its type's first occurrences, the order its authored equation shows them in.
    # cdef over pair(b, a) at N, M is cdef over pair(N, M).
    var lp2 = d.bound_var("lp2", pair.apply([b, a]))
    var cdef = d.define("cdef", dag_lambda(lp2, d.true_()))
    var at_def = d.use(d.base(), cdef.equation(), type_args=[N, M]).statement().format()
    assert_true("pair(N, M)" in at_def and "pair(M, N)" not in at_def, String("a definition: ", at_def))
    # Rows shared under several binders are rebuilt once (G3): T₀ = q, Tₖ₊₁ = (∀cₖ. Tₖ) ∧ (∀dₖ. Tₖ), depth 20, has
    # 2²⁰ paths to q and 60 distinct rows; its instance at p is built within a small allowance.
    var pq = d.bound_var("pq", d.prop_type())
    var tower = pq
    for k in range(20):
        var ck = d.bound_var(String("c", k), d.prop_type())
        var dk = d.bound_var(String("d", k), d.prop_type())
        tower = forall(ck, tower) & forall(dk, tower)
    var tower_allowance = d.work_remaining()
    var shared = d.axiom("shared", forall(pq, tower))
    # Declaring it reads the statement's free locals once per distinct row, not once per path.
    var tower_charge = tower_allowance - d.work_remaining()
    assert_true(tower_charge < 2000, String("the closed-statement check is linear in distinct rows: ", tower_charge))
    var pp = d.symbol("pp", d.prop_type())
    var before = len(d._state[].syntax)
    _ = d.use(d.base(), shared, [pp])
    assert_true(len(d._state[].syntax) - before < 400, "each shared row rebuilt once")
    # The same at a fixed variable: every binder is made again on its chain, each row still rebuilt once.
    var fp2 = d.fix(d.base(), "fp2", d.prop_type())
    before = len(d._state[].syntax)
    _ = d.use(fp2[0], shared, [fp2[1]])
    assert_true(len(d._state[].syntax) - before < 400, "each shared row rebuilt once at a fixed variable")
    # Binders that mention their own variable, made again at a fixed instance: Uₖ₊₁ = (∀xₖ. xₖ ∧ Uₖ) ∧
    # (∀xₖ. Uₖ ∧ xₖ), depth 20. The two binders of xₖ share one fresh variable and one memo, so Uₖ is rebuilt once,
    # not once per path (2²⁰), in rows and in the session's allowance (180 rows, about 23k units here).
    var pu = d.bound_var("pu", d.prop_type())
    var small = pu
    var tall = pu
    for k in range(20):
        var xk = d.bound_var(String("x", k), d.prop_type())
        tall = forall(xk, xk & tall) & forall(xk, tall & xk)
        if k == 0:
            small = tall
    var own_small = d.axiom("own_small", forall(pu, small))
    var own = d.axiom("own_shared", forall(pu, tall))
    var fp3 = d.fix(d.base(), "fp3", d.prop_type())
    var at_small = d.use(fp3[0], own_small, [fp3[1]]).statement().format()
    assert_equal(at_small, "(∀x0:Prop. x0 ∧ fp3) ∧ (∀x0:Prop. fp3 ∧ x0)", "re-made binders of one variable")
    before = len(d._state[].syntax)
    var allowance = d._state[].budget.remaining
    _ = d.use(fp3[0], own, [fp3[1]])
    var rows = len(d._state[].syntax) - before
    var charged = allowance - d._state[].budget.remaining
    assert_true(rows < 400, String("shared rows under re-made binders rebuilt once: ", rows))
    assert_true(charged < 200000, String("and charged once: ", charged))
    # A bound variable mixed with a fixed one builds (its copy on the fixed variable's chain) and binds;
    # fixed variables of sibling frames are SHAPE, not a bare SCOPE.
    var fxx = d.fix(d.base(), "fxx", N)
    var vv = d.bound_var("vv", N)
    assert_equal(forall(vv, vv == fxx[1]).format(), "∀vv:N. vv = fxx", "a bound variable with a fixed one")
    var fyy = d.fix(d.base(), "fyy", N)
    var mixed = -1
    try:
        _ = fyy[1] == fxx[1]
    except e:
        mixed = Int(e.kind.code)
    assert_equal(mixed, Int(LibErrorKind.SHAPE.code), "fixed variables of sibling frames")
    # The session goes on after the refusals.
    assert_equal(d.use(d.base(), idem, [t], [N]).statement().format(), "append(t, t) = t", "again")
    _ = bank.committed()


def test_use_explicit_headers_and_unused_sort_obligations() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var N = d.declare_type("N")
    var M = d.declare_type("M")
    var pair = d.type_constructor("pair", 2)
    var cb = d.class_("C")
    _ = cb.type_var("c")
    var cls = cb.finish(d.true_())
    var witness = d.axiom("n_of_c", cls.membership(N))
    d.instance(N, cls, witness)
    var unused_s = d.type_var("u", [cls])
    var a = d.type_var("a")
    var b = d.type_var("b")
    var x = d.bound_var("x", pair.apply([a, b]))
    # Explicit header with unused sorted first param + reversed occurring order [u:C, b, a].
    var hdr: List[TypeExpr] = [unused_s, b, a]
    var explicit = d.axiom("explicit_hdr", forall(x, x == x), header_params=Optional(hdr^))
    var params = explicit.type_params()
    assert_equal(len(params), 3, "explicit header keeps all 3 params")
    assert_equal(params[0].node(), unused_s.node())
    assert_equal(params[1].node(), b.node())
    assert_equal(params[2].node(), a.node())
    # Satisfied sort on unused param + reversed order: b -> M, a -> N gives pair(N, M).
    var step = d.use(d.base(), explicit, type_args=[N, M, N])
    assert_equal(step.statement().format(), "∀x:pair(N, M). x = x")
    var has_witness = False
    for dep in step.dependencies():
        if dep.declaration == witness.declaration():
            has_witness = True
    assert_true(has_witness, "unused sorted type argument records its class instance witness dependency")
    # Unsatisfied sort on unused first param refuses (KERNEL).
    var got = -1
    try:
        _ = d.use(d.base(), explicit, type_args=[M, M, N])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "unsatisfied sort on unused header param refuses")
    # Omitting type_args on an explicit polymorphic header refuses (KERNEL).
    got = -1
    try:
        _ = d.use(d.base(), explicit)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "omitted type_args on polymorphic explicit header refuses")
    # Wrong arity refuses (SHAPE).
    got = -1
    try:
        _ = d.use(d.base(), explicit, type_args=[M, N])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "wrong arity on explicit header refuses")
    # Budget exhaustion rolls back cleanly and retries.
    var saved = d.work_remaining()
    d.spend(saved)
    got = -1
    try:
        _ = d.use(d.base(), explicit, type_args=[N, M, N])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "exhausted work refuses cleanly")
    d.add_work(saved)
    assert_equal(d.use(d.base(), explicit, type_args=[N, M, N]).statement().format(), "∀x:pair(N, M). x = x")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_use_at_types()
    test_use_explicit_headers_and_unused_sort_obligations()
    print("test_ws_session_use_types: ok")


def main() raises:
    run()
