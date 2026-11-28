"""The rules that touch locals, with binding sites shared across sibling branches (Proposition LC-30), and the
engine's internal names (D10).

Two sibling frames `p` and `q` over the engine's top each fix `x : nat`: one
name and one type over two parents, so two locals (Lemma LC-29). In each
branch `absThm`, `forall_intro`, `export`, `inst` and ∃-elimination give the
same conclusion as in the other, every row passes the checker, and a row
placing a term that mixes the two `x` is refused `SCOPE`. Two runs of
`_guard_erased` over one top share their locals and rows, and the locals the
engine fixes for itself carry reserved names.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, LocalId, ProofId, T_LOCAL
from judgment_core.checker_base import (
    Chunk, RefusalKind, DETAIL_CONTEXT, RULE_REFL, RULE_HYPOTHESIS, RULE_FORALL_INTRO, RULE_TRUTH, RULE_EQ_REFL,
    RULE_EXPORT, RULE_ABS_THM, RULE_SUBST,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Derivations, Constructor, DagCheckView, check_dag_chunk, core_prefix
from judgment_core.checker.theory import check_theory
from checker_support import _name


def _check_all(mut bank: DagBank, mut w: ArcPointer[DagWriter]) raises:
    # The theory pass, then the checker over the whole bank: nothing refused.
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts every produced declaration")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every produced row passes")
    assert_true(not verdict.stop, "nothing stops the chunk")


def _conclusion(w: ArcPointer[DagWriter], p: UInt32) raises -> UInt32:
    return w[].view().proof(ProofId(p)).conclusion.index


def _named(w: ArcPointer[DagWriter], local: UInt32, text: String) raises -> Bool:
    var view = w[].view()
    var bytes = List[UInt8]()
    view.append_bytes(view.local(LocalId(local)).name, bytes)
    var want = text.as_bytes()
    if len(bytes) != len(want):
        return False
    for i in range(len(bytes)):
        if bytes[i] != want[i]:
            return False
    return True


def test_sibling_branches() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var nat_prop = c.type_application(arrow, [nat, bool_], b)
    var eq_nat = c.constant_term(c.constant(_name(w, "="), b), c.type_application(arrow, [nat, nat_prop], b), b)
    var top = c.top
    var p = c.nd_fix(top, _name(w, "p"), bool_, b)
    var q = c.nd_fix(top, _name(w, "q"), bool_, b)
    var xp = c.nd_fix(p[1], _name(w, "x"), nat, b)
    var xq = c.nd_fix(q[1], _name(w, "x"), nat, b)
    assert_true(xp[0] != xq[0], "one name and type over two parents: two locals")
    assert_equal(c.nd_fix(p[1], _name(w, "x"), nat, b)[0], xp[0], "the same binding site again: the same local")
    var branches = [(p[1], xp[0], xp[1]), (q[1], xq[0], xq[1])]
    var seen = List[List[UInt32]]()
    var der = Derivations()
    var pred_x = c.nd_fix(top, _name(w, "y"), nat, b)
    var yt = c.variable_term(UInt64(pred_x[0]), b)
    var pred = c.abstraction(UInt64(pred_x[0]), c.application(c.application(eq_nat, yt, b), yt, b), b)
    var refl_zero = der.eq_refl(c, zero, nat, b)
    var ex_row = Derivations.exists_intro(c, pred, nat, zero, refl_zero, b)
    for br in branches:
        var parent = br[0]
        var x = br[1]
        var fx = br[2]
        var xt = c.variable_term(UInt64(x), b)
        var xx = c.application(c.application(eq_nat, xt, b), xt, b)
        var out = List[UInt32]()
        # forall_intro over x = x at x's frame.
        var r = c.nd_row(RULE_EQ_REFL, [UInt64(fx), xt], b)
        out.append(_conclusion(w, c.nd_row(RULE_FORALL_INTRO, [UInt64(x), UInt64(r)], b)))
        # absThm over the sequent refl x: (λx. x) = (λx. x).
        var rs = c.nd_row(RULE_REFL, [xt], b, at=Optional(fx))
        out.append(_conclusion(w, c.nd_row(RULE_ABS_THM, [UInt64(x), UInt64(rs)], b)))
        # inst of refl x at zero.
        out.append(_conclusion(w, c.nd_row(RULE_SUBST, [UInt64(rs), 0, 1, UInt64(x), zero], b, at=Optional(fx))))
        # export of the hypothesis x = x to the branch's parent: ∀x. x = x → x = x.
        var hf = c.nd_assume(fx, xx, b)
        var h = c.nd_row(RULE_HYPOTHESIS, [UInt64(hf), UInt64(hf)], b)
        out.append(_conclusion(w, c.nd_row(RULE_EXPORT, [UInt64(h), UInt64(parent)], b)))
        # ∃-elimination with x as the witness variable: True from ∃y. y = y.
        var hz = c.nd_assume(fx, c.application(pred, xt, b), b)
        var branch = c.nd_row(RULE_TRUTH, [UInt64(hz)], b)
        out.append(_conclusion(w, Derivations.exists_elim(c, ex_row, x, hz, branch, b)))
        seen.append(out^)
    for i in range(len(seen[0])):
        assert_equal(seen[0][i], seen[1][i], String("rule ", i, " concludes alike in both branches"))
    # A row that places a term over both x is refused: they lie on different chains.
    var both = c.application(c.application(eq_nat, c.variable_term(UInt64(xp[0]), b), b), c.variable_term(UInt64(xq[0]), b), b)
    var refused = False
    try:
        _ = c.nd_row(RULE_REFL, [both], b, at=Optional(xp[1]))
    except e:
        refused = String(RefusalKind.SCOPE) in String(e)
    assert_true(refused, "a term over locals of two chains: SCOPE")
    _check_all(bank, w)


def test_guard_erased_shares() raises:
    # _guard_erased fixes ·parameter over the top for each erased type variable: two runs over one top share the
    # locals, and so the guard's rows and its guarded predicate (D10, 4.7). The first run's ·carrier, a cache
    # miss, moves the top as every engine variable does; the runs after it are over one top.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var ta = c.type_variable(_name(w, "A"), b)
    var truth = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_, b)
    var x = c.variable(_name(w, "x"), nat, b)
    var pred = c.abstraction(x, truth, b)
    _ = arrow
    var proof = c.nd_row(RULE_TRUTH, [UInt64(c.top)], b)
    var erased: List[UInt32] = [UInt32(ta)]
    var warm = c._guard_erased(UInt32(pred), UInt32(nat), erased, proof, b)
    var first = c._guard_erased(UInt32(pred), UInt32(nat), erased, proof, b)
    var locals_after = w[].view().count[T_LOCAL]()
    var second = c._guard_erased(UInt32(pred), UInt32(nat), erased, proof, b)
    assert_equal(first[0], warm[0], "one guarded predicate")
    assert_equal(first[0], second[0], "one guarded predicate")
    assert_equal(first[1], second[1], "one proof row")
    assert_equal(w[].view().count[T_LOCAL](), locals_after, "the third run fixes no new local")
    # The engine's own locals carry reserved names: ·parameter and ·carrier.
    var view = w[].view()
    var reserved = 0
    for l in range(Int(view.count[T_LOCAL]())):
        if _named(w, UInt32(l), "·parameter") or _named(w, UInt32(l), "·carrier"):
            reserved += 1
    assert_equal(reserved, 3, "·carrier once; ·parameter over the first top and over the next")
    _check_all(bank, w)


def run() raises:
    """Run the test's checks."""
    test_sibling_branches()
    test_guard_erased_shares()


def main() raises:
    run()
