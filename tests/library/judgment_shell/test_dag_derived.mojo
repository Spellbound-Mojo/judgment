"""The private derived rules over the bank session.

Group A: move_to, chain, conjunction, conjunct. Group B: apply_theorem with evidence, the ⇔ rules and
∃-introduction and elimination, each proving a theorem. Group C: contradiction, ¬-introduction, cases and
by-contradiction from an excluded-middle axiom. Positions: rewrite and congruence at raw-slot positions (type slots
excluded, a binder's body through its λ), the result printed as authored; bad positions refused. The derived
positions cases (constants, nested paths, a local function's slot 0, a λ body, simultaneous and reordered
rewriting): each result is the expected node, built here. Then n-ary disjunction elimination, the convertible
contradiction, the conditional's branch laws from a choice law, and group E: classical cases, equal_of_iff,
funext_of and guarded_export. A conjunction of three hypotheses, its members, apply_theorem and contradiction print
their expected facts; a chain of equations states its ends; a step moved into a deeper frame keeps its statement.
Refusals are checked by their kinds.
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
from judgment_shell._ws_handles import Expr, Frame, Step, dag_arrow, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_derived import (
    apply_theorem, by_contradiction, _cases, _chain, classical_cases, conditional_branch_fast, congruence, conjunct,
    conjunction, _contradiction, contradiction_convertible, disjunction_elim, equal_of_iff, exists_elim,
    exists_intro, funext_of, guarded_export, iff_intro, iff_left, iff_right, move_to, not_intro, _rewrite,
)
from library.support.dag_identity import checked_bank


def test_conjunction() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    var dq = d.symbol("q", d.prop_type())
    var dr = d.symbol("r", d.prop_type())
    var a1 = d.assume(d.base(), dp, "hp")
    var a2 = d.assume(a1, dq, "hq")
    var a3 = d.assume(a2, dr, "hr")
    var dc = conjunction(d, a3, [d.hypothesis(a1, a3), d.hypothesis(a2, a3), d.hypothesis(a3)])
    assert_equal(dc.format(), "[local] ⊢ p ∧ (q ∧ r)", "a conjunction of three")
    assert_equal(conjunct(d, dc, 1, 3).format(), "[local] ⊢ q", "the middle member")
    assert_equal(conjunct(d, dc, 2, 3).format(), "[local] ⊢ r", "the last member")
    assert_equal(conjunction(d, d.base(), List[Step]()).statement().format(), "True", "no conjunct: True")
    var shape = -1
    try:
        _ = conjunct(d, dc, 3, 3)
    except e:
        shape = Int(e.kind.code)
    assert_equal(shape, Int(LibErrorKind.SHAPE.code), "an index out of bounds")
    _ = bank.committed()


def test_chain_and_move() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var nat = d.declare_type("nat")
    var a = d.symbol("a", nat)
    var b = d.symbol("b", nat)
    var c = d.symbol("c", nat)
    var ab = d.cite(d.axiom("ab", a == b))
    var bc = d.cite(d.axiom("bc", b == c))
    var ca = d.cite(d.axiom("ca", c == a))
    assert_equal(_chain(d, [ab, bc, ca]).statement().format(), "a = a", "a chain of three")
    assert_equal(_chain(d, [ab]).statement().format(), "a = b", "a singleton")
    var p = d.symbol("p", d.prop_type())
    var shape = Int(LibErrorKind.SHAPE.code)
    for which in range(2):
        var got = -1
        try:
            if which == 0:
                _ = _chain(d, List[Step]())
            else:
                _ = _chain(d, [d.hypothesis(d.assume(d.base(), p))])
        except e:
            got = Int(e.kind.code)
        assert_equal(got, shape, String("chain refusal ", which))
    # move_to: a step under an assumption into a deeper frame; a frame elsewhere refused.
    var a1 = d.assume(d.base(), p, "h")
    var deeper = d.assume(a1, a == a, "k")
    var moved = move_to(d, d.hypothesis(a1), deeper)
    assert_equal(moved.statement().format(), "p", "moved")
    _ = d.prove_step("moved", d.imp_intro(a1, d.imp_intro(deeper, moved)))
    var elsewhere = d.assume(d.base(), a == b, "e")
    var got = -1
    try:
        _ = move_to(d, d.hypothesis(a1), elsewhere)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, shape, "a frame that does not extend the step's")
    _ = bank.committed()


def test_group_b() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    var dq = d.symbol("q", d.prop_type())
    # apply_theorem: p → p used under a new assumption, discharged by its hypothesis.
    var a = d.assume(d.base(), dp, "h")
    var dself = d.prove_step("self_imp", d.imp_intro(a, d.hypothesis(a)))
    var a2 = d.assume(d.base(), dp, "h2")
    assert_equal(apply_theorem(d, a2, dself, List[Expr](), [d.hypothesis(a2)]).format(), "[local] ⊢ p", "apply_theorem with evidence")
    # No evidence for an implication: True is offered as its antecedent, which p is not (refused).
    var refused = -1
    try:
        _ = apply_theorem(d, d.base(), dself, List[Expr](), List[Step]())
    except e:
        refused = Int(e.kind.code)
    assert_equal(refused, Int(LibErrorKind.KERNEL.code), "no evidence for an antecedent other than True")
    # ⇔: from q → q twice; its two directions.
    var aq = d.assume(d.base(), dq, "k")
    var qq = d.imp_intro(aq, d.hypothesis(aq))
    var iff = iff_intro(d, qq, qq)
    assert_equal(iff.statement().format(), "q ↔ q", "⇔-introduction")
    assert_equal(iff_left(d, iff).statement().format(), "q → q", "the forward direction")
    assert_equal(iff_right(d, iff).statement().format(), "q → q", "the reverse direction")
    _ = d.prove_step("iff_refl", iff)
    # ∃: zero = zero gives ∃x. x = x; eliminated into True.
    var nat = d.declare_type("nat")
    var zero = d.symbol("zero", nat)
    var x = d.bound_var("x", nat)
    var ex = exists_intro(d, d.base(), x, x == x, zero, d.eq_refl(d.base(), zero))
    assert_equal(ex.statement().format(), "∃x:nat. x = x", "∃-introduction")
    _ = d.prove_step("exists_refl", ex)
    var fx = d.fix(d.base(), "n", nat)
    var hn = d.assume(fx[0], fx[1] == fx[1], "hn")
    var out = exists_elim(d, ex, fx[0], hn, d.truth(hn))
    assert_equal(out.statement().format(), "True", "∃-elimination")
    _ = d.prove_step("exists_elim", out)
    # ∃ over a body that holds a fixed variable, its own variable fixed on that chain: ∃w. w = m under m, eliminated
    # into True there (its q fixed on the body's chain, not a bound variable).
    var fm = d.fix(d.base(), "m", nat)
    var fw = d.fix(fm[0], "w", nat)
    var exm = exists_intro(d, fm[0], fw[1], fw[1] == fm[1], fm[1], d.eq_refl(fm[0], fm[1]))
    assert_equal(exm.statement().format(), "∃w:nat. w = m", "∃ over a fixed variable")
    # A bound variable over a body that does not mention it but holds a fixed one: made again on that chain.
    var vb = d.bound_var("vb", nat)
    assert_equal(forall(vb, fm[1] == fm[1]).format(), "∀vb:nat. m = m", "a vacuous binder over a fixed body")
    var fk = d.fix(fm[0], "k", nat)
    var hk = d.assume(fk[0], fk[1] == fm[1], "hk")
    assert_equal(exists_elim(d, exm, fk[0], hk, d.truth(hk)).statement().format(), "True", "and eliminated")
    # Refusals: shapes.
    var shape = Int(LibErrorKind.SHAPE.code)
    for which in range(2):
        var got = -1
        try:
            if which == 0:
                _ = iff_left(d, qq)
            else:
                _ = exists_elim(d, qq, fx[0], hn, d.truth(hn))
        except e:
            got = Int(e.kind.code)
        assert_equal(got, shape, String("group B refusal ", which))
    _ = bank.committed()


def test_group_c() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    var dq = d.symbol("q", d.prop_type())
    # contradiction: ¬p, p ⊢ False.
    var an = d.assume(d.base(), ~dp, "hn")
    var ap = d.assume(an, dp, "hp")
    var dc = _contradiction(d, d.hypothesis(an, ap), d.hypothesis(ap))
    assert_equal(dc.format(), "[local] ⊢ False", "contradiction")
    # ¬-introduction: from False under p, ¬p under ¬p's frame.
    var np = not_intro(d, ap, dc)
    assert_equal(np.statement().format(), "¬p", "¬-introduction")
    _ = d.prove_step("not_not", d.imp_intro(an, np))
    # cases: from p ∨ q, q ∨ p.
    var ao = d.assume(d.base(), dp | dq, "h")
    var lp = d.assume(ao, dp, "l")
    var rq = d.assume(ao, dq, "r")
    var swapped = _cases(d, d.hypothesis(ao), lp, d.or_right(dq, d.hypothesis(lp)), rq, d.or_left(d.hypothesis(rq), dp))
    assert_equal(swapped.statement().format(), "q ∨ p", "cases")
    _ = d.prove_step("or_swap", d.imp_intro(ao, swapped))
    # by contradiction, from an excluded-middle axiom: p under p, through ¬p ⊢ False.
    var pv = d.bound_var("P", d.prop_type())
    var em = d.axiom("em", forall(pv, pv | ~pv))
    # Declared before the frames: a frame's theory is the one it was made in, and a later fact is not visible there.
    var notem = d.axiom("not_em", forall(pv, pv | pv))
    var a = d.assume(d.base(), dp, "h")
    var n = d.assume(a, ~dp, "n")
    var f = _contradiction(d, d.hypothesis(n), d.hypothesis(a, n))
    var r = by_contradiction(d, em, a, n, f)
    assert_equal(r.statement().format(), "p", "by contradiction")
    _ = d.prove_step("by_contradiction", d.imp_intro(a, r))
    # Shapes: a positive step as the negative; an assumption that is not a negation; a fact that is not excluded middle.
    var shape = Int(LibErrorKind.SHAPE.code)
    for which in range(3):
        var got = -1
        try:
            if which == 0:
                _ = _contradiction(d, d.hypothesis(a), d.hypothesis(a))
            elif which == 1:
                _ = by_contradiction(d, em, d.base(), a, f)
            else:
                _ = by_contradiction(d, notem, a, n, f)
        except e:
            got = Int(e.kind.code)
            if got != shape:
                print("group C refusal", which, ":", e)
        assert_equal(got, shape, String("group C refusal ", which))
    _ = bank.committed()


def test_positions() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var nat = d.declare_type("nat")
    var a = d.symbol("a", nat)
    var b = d.symbol("b", nat)
    var c = d.symbol("c", nat)
    var f = d.symbol("f", dag_arrow(nat, nat))
    var pr = d.symbol("P", dag_arrow(nat, d.prop_type()))
    var y = d.bound_var("y", nat)
    var ab = d.cite(d.axiom("ab", a == b))
    var pa = d.cite(d.axiom("pa", pr(a)))
    var fa = d.cite(d.axiom("fa", f(a) == a))
    var all = d.cite(d.axiom("all", forall(y, f(a) == y)))
    # P(a): its argument is slot 0.
    assert_equal(_rewrite(d, ab, pa, [[0]]).statement().format(), "P(b)", "under an application")
    # f(a) = a: eq's slot 0 is its type; slot 1 is f(a) (its argument at 0), slot 2 is a.
    var both = _rewrite(d, ab, fa, [[1, 0], [2]])
    assert_equal(both.statement().format(), "f(b) = b", "two positions")
    _ = d.prove_step("rewritten", both)
    assert_equal(_rewrite(d, ab, fa, [[2]]).statement().format(), "f(a) = b", "one of two occurrences")
    # Under a binder: ∀ is slot 1 (its λ), the λ's body slot 1.
    assert_equal(_rewrite(d, ab, all, [[1, 1, 1, 0]]).statement().format(), "∀y:nat. f(b) = y", "under ∀")
    assert_equal(_rewrite(d, ab, pa, List[List[Int]]()).statement().format(), "P(a)", "no position")
    # Congruence: f(a) = f(b), and c = c unchanged in a sum of slots.
    var cong = congruence(d, ab, f(a), [0])
    assert_equal(cong.statement().format(), "f(a) = f(b)", "congruence")
    _ = d.prove_step("congruence", cong)
    # Refusals: a type slot, an occurrence that is not a, overlapping positions, a slot outside the term.
    var shape = Int(LibErrorKind.SHAPE.code)
    var cases: List[List[List[Int]]] = [[[0]], [[1]], [[1], [1, 0]], [[3]]]
    for which in range(len(cases)):
        var got = -1
        try:
            _ = _rewrite(d, ab, fa, cases[which])
        except e:
            got = Int(e.kind.code)
            if got != shape:
                print("positions refusal", which, ":", e)
        assert_equal(got, shape, String("positions refusal ", which))
    _ = c
    _ = bank.committed()


def _expect(got: Step, want: Expr, what: String) raises:
    assert_equal(got.statement().format(), want.format(), what)
    assert_equal(got.statement().node(), want.node(), what)


def test_derived_positions() raises:
    # The derived positions cases (constants, nested paths, a local function's slot 0, a λ
    # body, simultaneous and reordered rewriting, and its refusals), without its ACU and let cases.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var tt = dag_arrow(t, dag_arrow(t, t))
    var f = d.symbol("f", tt)
    var a = d.symbol("a", t)
    var b = d.symbol("b", t)
    var c = d.symbol("c", t)
    var h = d.assume(d.base(), a == b, "h")
    var eq = d.hypothesis(h)
    var term = f(a, c)
    var target = f(b, c)
    _expect(congruence(d, eq, term, [0]), term == target, "constant argument congruence")
    var nested = f(term, a)
    _expect(congruence(d, eq, nested, [0, 0]), nested == f(target, a), "nested argument path")
    var g = d.fix(h, "g", tt)
    var application = g[1](a, c)
    var moved = move_to(d, eq, g[0])
    _expect(congruence(d, moved, application, [1]), application == g[1](b, c),
            "nonconstant applications include the function in slot zero")
    var hf = d.assume(g[0], g[1] == f, "hf")
    _expect(congruence(d, d.hypothesis(hf), application, [0]), application == term, "function-position congruence")
    var x = d.bound_var("x", t)
    var lam = dag_lambda(x, f(a, x))
    _expect(congruence(d, eq, lam, [1, 0]), lam == dag_lambda(x, f(b, x)), "lambda congruence")
    var original = f(a, a) == f(a, c)
    var hp = d.assume(h, original, "hp")
    var jp = d.hypothesis(hp)
    var expected = f(b, b) == f(b, c)
    _expect(_rewrite(d, eq, jp, [[1, 0], [1, 1], [2, 0]]), expected, "simultaneous occurrences use one motive")
    _expect(_rewrite(d, eq, jp, [[2, 0], [1, 1], [1, 0]]), expected, "position order does not change the result")
    _expect(_rewrite(d, eq, jp, List[List[Int]]()), original, "empty replacement set retains the proposition")
    var shape = Int(LibErrorKind.SHAPE.code)
    var invalid: List[List[List[Int]]] = [[[0]], [[99]], [[1, -1]], [[1, 0], [1, 0]], [[1], [1, 0]]]
    for which in range(len(invalid)):
        var got = -1
        try:
            _ = _rewrite(d, eq, jp, invalid[which])
        except e:
            got = Int(e.kind.code)
            if got != shape:
                print("invalid positions", which, ":", e)
        assert_equal(got, shape, String("invalid, type, duplicate and overlapping positions are SHAPE ", which))
    var bound = -1
    try:
        _ = congruence(d, eq, lam, [1, 1])
    except e:
        bound = Int(e.kind.code)
    assert_equal(bound, shape, "a bound variable is not the selected constant")
    _ = bank.committed()


def test_cases_n() raises:
    # disjunction_elim over p ∨ (q ∨ r) into s, one implication per alternative, and over one alternative; then the
    # convertible contradiction from p → False and from ¬p.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var q = d.symbol("q", d.prop_type())
    var r = d.symbol("r", d.prop_type())
    var t = d.symbol("t", d.prop_type())
    var ps = d.cite(d.axiom("ps", implies(p, t)))
    var qs = d.cite(d.axiom("qs", implies(q, t)))
    var rs = d.cite(d.axiom("rs", implies(r, t)))
    var h = d.assume(d.base(), p | (q | r), "h")
    var out = disjunction_elim(d, d.hypothesis(h), [p, q, r], [ps, qs, rs])
    assert_equal(out.statement().format(), "t", "three alternatives")
    _ = d.prove_step("cases3", d.imp_intro(h, out))
    var one = d.assume(d.base(), p, "one")
    var single = disjunction_elim(d, d.hypothesis(one), [p], [ps])
    assert_equal(single.statement().format(), "t", "one alternative")
    var shape = Int(LibErrorKind.SHAPE.code)
    var got = -1
    try:
        _ = disjunction_elim(d, d.hypothesis(h), [p, q], [ps])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, shape, "branch count")
    got = -1
    try:
        _ = disjunction_elim(d, d.hypothesis(h), List[Expr](), List[Step]())
    except e:
        got = Int(e.kind.code)
    assert_equal(got, shape, "no alternatives")
    # Convertible contradiction: p → False (not authored as ¬p) and ¬p both refute p.
    var imp = d.assume(d.base(), implies(p, d.false_()), "imp")
    var hp = d.assume(imp, p, "hp")
    var f1 = contradiction_convertible(d, d.hypothesis(imp, hp), d.hypothesis(hp))
    assert_equal(f1.statement().format(), "False", "from p → False")
    var neg = d.assume(d.base(), ~p, "neg")
    var hp2 = d.assume(neg, p, "hp2")
    var f2 = contradiction_convertible(d, d.hypothesis(neg, hp2), d.hypothesis(hp2))
    assert_equal(f2.statement().format(), "False", "from ¬p")
    _ = d.prove_step("refute", d.imp_intro(neg, d.imp_intro(hp2, f2)))
    # A negative premise about another proposition is the kernel's refusal.
    var hq = d.assume(neg, q, "hq")
    got = -1
    try:
        _ = contradiction_convertible(d, d.hypothesis(neg, hq), d.hypothesis(hq))
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "another proposition")
    _ = bank.committed()


def test_conditional() raises:
    # A generic choice operator and its law, a conditional defined from it (conditional_body's form), and both branch
    # laws at N, compared by node with the laws written directly.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var a = d.type_var("a")
    var pa = dag_arrow(a, d.prop_type())
    _ = d.symbol("eps", dag_arrow(pa, a))
    var q = d.bound_var("Q", pa)
    var v = d.bound_var("v", a)
    var eps = d.import_symbol("eps", [a])
    var choice = d.axiom("choice", forall(q, forall(v, implies(q(v), q(eps(q))))))
    var bp = d.bound_var("P", d.prop_type())
    var bx = d.bound_var("x", a)
    var by = d.bound_var("y", a)
    var bz = d.bound_var("z", a)
    var pred = dag_lambda(bz, implies(bp, bz == bx) & implies(~bp, bz == by))
    _ = d.define("ite", dag_lambda(bp, dag_lambda(bx, dag_lambda(by, eps(pred)))))
    var N = d.declare_type("N")
    var ite = d.import_symbol("ite", [N])
    var cp = d.bound_var("cP", d.prop_type())
    var cx = d.bound_var("cx", N)
    var cy = d.bound_var("cy", N)
    var then_law = forall(cp, forall(cx, forall(cy, implies(cp, ite(cp, cx, cy) == cx))))
    var else_law = forall(cp, forall(cx, forall(cy, implies(~cp, ite(cp, cx, cy) == cy))))
    var pos = conditional_branch_fast(d, d.base(), ite, choice, N, True)
    assert_equal(pos.statement().node(), then_law.node(), "the first branch")
    _ = d.prove_step("ite_then", pos)
    var neg = conditional_branch_fast(d, d.base(), ite, choice, N, False)
    assert_equal(neg.statement().node(), else_law.node(), "the second branch")
    _ = d.prove_step("ite_else", neg)
    _ = bank.committed()


def test_group_e() raises:
    # classical cases from excluded middle, a biconditional to an equality by propext, extensionality from a pointwise
    # equation, and a hypothesis suffix discharged into one conjunction guard.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var q = d.symbol("q", d.prop_type())
    var pv = d.bound_var("P", d.prop_type())
    var em = d.axiom("em", forall(pv, pv | ~pv))
    var pq = d.cite(d.axiom("pq", implies(p, q)))
    var qp = d.cite(d.axiom("qp", implies(q, p)))
    var nat = d.declare_type("nat")
    var fv = d.bound_var("fv", dag_arrow(nat, nat))
    var gv = d.bound_var("gv", dag_arrow(nat, nat))
    var xv = d.bound_var("xv", nat)
    var fe = d.axiom("fe", forall(fv, forall(gv, implies(forall(xv, fv(xv) == gv(xv)), fv == gv))))
    var F = d.symbol("F", dag_arrow(nat, nat))
    var G = d.symbol("G", dag_arrow(nat, nat))
    var yv = d.bound_var("yv", nat)
    var ptw = d.cite(d.axiom("ptw", forall(yv, F(yv) == G(yv))))
    # Classical cases: True either way, under p and under ¬p.
    var l = d.assume(d.base(), p, "l")
    var r = d.assume(d.base(), ~p, "r")
    var both = classical_cases(d, em, d.base(), l, d.truth(l), r, d.truth(r))
    assert_equal(both.statement().format(), "True", "classical cases")
    var shape = Int(LibErrorKind.SHAPE.code)
    var rq = d.assume(d.base(), ~q, "rq")
    var got = -1
    try:
        _ = classical_cases(d, em, d.base(), l, d.truth(l), rq, d.truth(rq))
    except e:
        got = Int(e.kind.code)
    assert_equal(got, shape, "a right assumption that is not the left one's negation")
    # A biconditional to an equality.
    var eq = equal_of_iff(d, iff_intro(d, pq, qp))
    assert_equal(eq.statement().format(), "p = q", "equal_of_iff")
    _ = d.prove_step("p_eq_q", eq)
    assert_equal(equal_of_iff(d, iff_intro(d, qp, pq)).statement().format(), "q = p", "propext used again")
    # Extensionality: F(x) = G(x) under a fixed x gives F = G.
    var x = d.fix(d.base(), "x", nat)
    var fg = funext_of(d, fe, List[TypeExpr](), F, G, x[0], d.forall_elim(ptw, x[1]))
    assert_equal(fg.statement().format(), "F = G", "funext_of")
    _ = d.prove_step("F_eq_G", fg)
    # A guard: p ∧ q under p, q gives p ∧ q → p ∧ q; no frames give the step; a fix frame is SHAPE.
    var a1 = d.assume(d.base(), p, "a1")
    var a2 = d.assume(a1, q, "a2")
    var pq_both = d.and_intro(d.hypothesis(a1, a2), d.hypothesis(a2))
    var guarded = guarded_export(d, pq_both, [a2, a1])
    assert_equal(guarded.statement().format(), "p ∧ q → p ∧ q", "guarded export")
    _ = d.prove_step("guarded", guarded)
    assert_equal(guarded_export(d, pq_both, List[Frame]()).statement().format(), "p ∧ q", "no frames")
    got = -1
    try:
        _ = guarded_export(d, d.eq_refl(x[0], x[1]), [x[0]])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, shape, "a fix frame")
    # Frames out of order, or skipping one, are not a suffix: SHAPE.
    got = -1
    try:
        _ = guarded_export(d, pq_both, [a1, a2])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, shape, "frames out of order")
    got = -1
    try:
        _ = guarded_export(d, pq_both, [a1])
    except e:
        got = Int(e.kind.code)
    assert_equal(got, shape, "a frame that is not the step's")
    # Classical cases on a fix frame: SHAPE.
    got = -1
    try:
        _ = classical_cases(d, em, d.base(), x[0], d.eq_refl(x[0], x[1]), r, d.truth(r))
    except e:
        got = Int(e.kind.code)
    assert_equal(got, shape, "classical cases over a fix frame")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_conjunction()
    test_chain_and_move()
    test_group_b()
    test_group_c()
    test_positions()
    test_derived_positions()
    test_cases_n()
    test_conditional()
    test_group_e()
    print("test_dag_derived: ok")


def main() raises:
    run()
