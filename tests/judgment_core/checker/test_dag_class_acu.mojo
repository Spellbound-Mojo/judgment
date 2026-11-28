"""ACU operators at a class in the DAG theory pass and the construction engine (K2.9; Definitions Y-15, Y-15a).

`cplus : α → α → α` gets an ACU declaration at `α^C`, its laws class-level
theorem schemes over `α^C`. A spine at `α^C` is then one flattened ACU
spine. At `nat` it is not, until `nat :: C` is declared. That instance is
relevant to the signature (its class C lies below the ACU-relevant class
C), so the theory just after it is its own signature theory, and the engine
enters it: `cplus[nat]` spines flatten from then on. The theory pass accepts
it all, with the same signature theory.

A join of a branch with the class-level declaration and a branch with
`nat :: C` (not canonical there) has the join itself as its signature
theory: the closure adds the other side's relevant instance.

Refused: a second ACU declaration of `cplus` at `β^D`, which overlaps the
first once sorts are ignored (`SIDE_CONDITION`).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_PROVEN, DagBank, DagWriter, HeadId, NodeId, TheoryId
from judgment_core.checker_base import Chunk, DETAIL_SIGNATURE, NONE, RULE_EQ_REFL, Refusal, RefusalKind
from judgment_core.checker_answers import in_theory
from judgment_core.checker import check_dag_chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Constructor, DagCheckView, core_prefix
from judgment_core.checker.theory import check_theory
from checker_support import _arrow, _name, _theory


def _bool(mut c: Constructor, mut w: ArcPointer[DagWriter]) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    return c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)


def _class(mut c: Constructor, mut w: ArcPointer[DagWriter], name: String) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var true_t = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), _bool(c, w), b)
    return UInt64(c.declare_class(_name(w, name), List[UInt64](), List[UInt64](), true_t, b).index)


def _of_class(mut c: Constructor, mut w: ArcPointer[DagWriter], name: String, tau: UInt64) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var itself = c.type_application(c.type_operator(_name(w, "core.itself"), b), [tau], b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var pred = c.constant_term(c.constant(_name(w, String("class.", name)), b), c.type_application(arrow, [itself, _bool(c, w)], b), b)
    var type_t = c.constant_term(c.constant(_name(w, "core.TYPE"), b), itself, b)
    return c.application(pred, type_t, b)


def _ap2(mut c: Constructor, f: UInt64, x: UInt64, y: UInt64) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    return c.application(c.application(f, x, b), y, b)


def _acu_at(mut c: Constructor, mut w: ArcPointer[DagWriter], cplus: UInt64, sorted: UInt64, tag: String) raises -> UInt32:
    # cplus[α^S] declared ACU with class-level associativity and commutativity over α^S, and no unit.
    var b = Budget(UInt64.MAX)
    var prop = UInt64(w[].view().core().prop)
    var f = c.constant_term(cplus, _arrow(w, sorted, _arrow(w, sorted, sorted)), b)
    var eq = c.constant_term(UInt64(w[].view().core().eq), _arrow(w, sorted, _arrow(w, sorted, prop)), b)
    var all = c.constant_term(UInt64(w[].view().core().forall_), _arrow(w, _arrow(w, sorted, prop), prop), b)
    var xa = c.variable(_name(w, String(tag, "a")), sorted, b)
    var xb = c.variable(_name(w, String(tag, "b")), sorted, b)
    var xc = c.variable(_name(w, String(tag, "c")), sorted, b)
    var a = c.variable_term(xa, b)
    var bb = c.variable_term(xb, b)
    var cc = c.variable_term(xc, b)

    def q(x: UInt64, body: UInt64) capturing raises -> UInt64:
        return c.application(all, c.abstraction(x, body, b), b)

    var assoc = q(xa, q(xb, q(xc, _ap2(c, eq, _ap2(c, f, _ap2(c, f, a, bb), cc), _ap2(c, f, a, _ap2(c, f, bb, cc))))))
    var comm = q(xa, q(xb, _ap2(c, eq, _ap2(c, f, a, bb), _ap2(c, f, bb, a))))
    var d1 = c.axiom_named(_name(w, String(tag, ".assoc")), assoc, b).index
    var d2 = c.axiom_named(_name(w, String(tag, ".comm")), comm, b).index
    return c.declare_acu_operator(f, UInt64.MAX, d1, d2, NONE, b).index


def test_class_acu() raises:
    for k in range(2):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var cls = _class(c, w, "C")
        var cls_d = _class(c, w, "D")
        var alpha = c.type_variable(_name(w, "a"), b)
        var cplus = c.constant(_name(w, "cplus"), b)
        _ = c.constant_term(cplus, _arrow(w, alpha, _arrow(w, alpha, alpha)), b)
        var sorted = c.sorted_type_variable(_name(w, "s"), [cls], b)
        var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
        # The witness of nat :: C, stated before the ACU declaration.
        var witness = c.axiom(List[UInt64](), _of_class(c, w, "C", nat), b)
        var root = c.sig
        _ = _acu_at(c, w, cplus, sorted, "cp")
        assert_true(c.sig != root and c.sig == c.theory, "the class-level declaration's theory is the signature")
        var fnat = c.constant_term(cplus, _arrow(w, nat, _arrow(w, nat, nat)), b)
        var x = c.variable_term(c.variable(_name(w, "x"), nat, b), b)
        var y = c.variable_term(c.variable(_name(w, "y"), nat, b), b)
        var z = c.variable_term(c.variable(_name(w, "z"), nat, b), b)
        assert_true(_ap2(c, fnat, _ap2(c, fnat, x, y), z) != _ap2(c, fnat, x, _ap2(c, fnat, y, z)),
                    "at nat, not yet a member of C, no ACU spine")
        if k == 1:
            # A second declaration of cplus at β^D: unifies with α^C once sorts are ignored.
            var sorted_d = c.sorted_type_variable(_name(w, "t"), [cls_d], b)
            _ = _acu_at(c, w, cplus, sorted_d, "cd")
            var stop = _theory(bank, w)
            assert_true(Bool(stop), "an overlapping class-level declaration is refused")
            if stop.value().kind != RefusalKind.SIDE_CONDITION:
                print("refused as", stop.value())
            assert_equal(UInt8(stop.value().kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "SIDE_CONDITION")
            continue
        var before = c.sig
        _ = c.declare_instance(c.type_operator(_name(w, "nat"), b), List[UInt64](), cls, UInt64(witness.index), b)
        assert_true(c.sig != before and c.sig == c.theory, "the relevant instance is canonical: the engine enters it")
        var left = _ap2(c, fnat, _ap2(c, fnat, x, y), z)
        assert_equal(left, _ap2(c, fnat, x, _ap2(c, fnat, y, z)), "at nat :: C, one ACU spine")
        var sig = c.sig
        var stop = _theory(bank, w)
        if stop:
            print("stopped", stop.value())
        assert_true(not stop, "the theory pass accepts the class-level declaration and the canonical instance")
        var v = DagCheckView(w[].view())
        assert_equal(v.signature_of(sig), sig, "the instance's theory is its own signature theory in the pass too")
    print("class acu: a class-level declaration; a relevant instance is canonical; an overlapping declaration refused")


def test_join_closure() raises:
    # Branch 1 declares cplus ACU at α^C; branch 2 declares nat :: C, not canonical there (no class-level ACU in its
    # signature). Their join's signature theory is closed under branch 2's instance, relevant to branch 1's
    # declaration (Definition Y-15a): it is the join itself.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var cls = _class(c, w, "C")
    var alpha = c.type_variable(_name(w, "a"), b)
    var cplus = c.constant(_name(w, "cplus"), b)
    _ = c.constant_term(cplus, _arrow(w, alpha, _arrow(w, alpha, alpha)), b)
    var sorted = c.sorted_type_variable(_name(w, "s"), [cls], b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var witness = c.axiom(List[UInt64](), _of_class(c, w, "C", nat), b)
    c.close_segment()
    var root = c.theory
    var vec = c.base.copy()
    var top = c.top
    var anchor = c.anchor
    var sig0 = c.sig
    _ = _acu_at(c, w, cplus, sorted, "cp")
    var first = c.segment
    var first_count = c.count
    var branch1_sig = c.sig
    c.segment = UInt32(0xFFFF_FFFF)
    c.count = 0
    c.theory = root
    c.top = top
    c.anchor = anchor
    c.sig = sig0
    _ = c.declare_instance(c.type_operator(_name(w, "nat"), b), List[UInt64](), cls, UInt64(witness.index), b)
    assert_true(c.sig == sig0, "in branch 2 the instance is not canonical")
    vec.append(first)
    vec.append(first_count)
    vec.append(c.segment)
    vec.append(c.count)
    var joined = w[].intern_theory(Span(vec), 1, TheoryId.none(), b).index
    var stop = _theory(bank, w)
    if stop:
        print("stopped", stop.value())
    assert_true(not stop, "the join passes")
    var v = DagCheckView(w[].view())
    assert_true(v.signature_of(branch1_sig) == branch1_sig, "branch 1's declaration theory is its own signature")
    assert_equal(v.signature_of(joined), joined, "the join's signature theory gains branch 2's relevant instance")
    print("class acu: a join's signature theory is closed under the other side's relevant instance")


def test_conversion_keeps_its_instance() raises:
    # S2's condition on member_answer: a conversion at nat that rests on nat :: C must not reach a theory without it.
    # A row stating the flattened spine cplus[nat](a, b, c) = itself is made after the instance: its home holds the
    # instance (LC-10: the home joins the signature theory, which holds AFTER(i)). A Proven of it in a sibling branch
    # without the instance is refused: ILL_TYPED for the flattened three-argument spine, and for a two-argument one
    # MISMATCH at the proof's signature, ahead of the home check (SCOPE) that would also refuse it.
    for k in range(3):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var cls = _class(c, w, "C")
        var alpha = c.type_variable(_name(w, "a"), b)
        var cplus = c.constant(_name(w, "cplus"), b)
        _ = c.constant_term(cplus, _arrow(w, alpha, _arrow(w, alpha, alpha)), b)
        var sorted = c.sorted_type_variable(_name(w, "s"), [cls], b)
        var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
        var na = c.constant_term(c.constant(_name(w, "na"), b), nat, b)
        var nb = c.constant_term(c.constant(_name(w, "nb"), b), nat, b)
        var nc = c.constant_term(c.constant(_name(w, "nc"), b), nat, b)
        var witness = c.axiom(List[UInt64](), _of_class(c, w, "C", nat), b)
        _ = _acu_at(c, w, cplus, sorted, "cp")
        c.close_segment()
        var root = c.theory
        var top = c.top
        var anchor = c.anchor
        var sig_root = c.sig
        var inst = c.declare_instance(c.type_operator(_name(w, "nat"), b), List[UInt64](), cls, UInt64(witness.index), b).index
        var fnat = c.constant_term(cplus, _arrow(w, nat, _arrow(w, nat, nat)), b)
        var t = _ap2(c, fnat, _ap2(c, fnat, na, nb), nc)
        assert_equal(t, _ap2(c, fnat, na, _ap2(c, fnat, nb, nc)), "the spine is flattened after the instance")
        # k = 2: the two-argument spine, well typed in both signatures, so the Proven reaches its home check.
        var row = c.nd_row(RULE_EQ_REFL, [UInt64(c.top), t if k != 2 else _ap2(c, fnat, nb, na)], b)
        var v = DagCheckView(w[].view())
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        assert_true(in_theory(v, ts, UInt64(v.proof_home(row)), inst), "the row's home holds nat :: C")
        if k >= 1:
            # A sibling branch over the theory before the instance declares a Proven of the row.
            c.close_segment()
            c.segment = UInt32(0xFFFF_FFFF)
            c.count = 0
            c.theory = root
            c.top = top
            c.anchor = anchor
            c.sig = sig_root
            _ = c._declare(DECL_PROVEN, [UInt32(_name(w, "flat")), v.proof_conclusion(row), 0, row], b)
        var stop = _theory(bank, w)
        if k == 0:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "with the instance, the pass accepts")
            var cv = DagCheckView(w[].view())
            var ks = Scratch(ScratchLimits(1 << 16, 1 << 28))
            var verdict = check_dag_chunk(cv, Chunk(UInt64(0), cv.top()), Budget(UInt64.MAX), ks)
            for f in verdict.refused:
                print("refused", f)
            assert_true(not verdict.stop and len(verdict.refused) == 0, "the checker accepts the flattened row")
        else:
            # The flattened three-argument spine does not even type without ACU at nat (ILL_TYPED). The two-argument
            # one types, and is refused because the proof's signature, which holds the instance, is not the branch's
            # (MISMATCH, DETAIL_SIGNATURE), before the home check, whose home holds the instance as asserted above.
            assert_true(Bool(stop), "a Proven of it without the instance is refused")
            var want = RefusalKind.ILL_TYPED if k == 1 else RefusalKind.MISMATCH
            if stop.value().kind != want:
                print("refused as", stop.value())
            assert_equal(UInt8(stop.value().kind.code), UInt8(want.code), "the refusal's kind")
            if k == 2:
                assert_equal(stop.value().detail, DETAIL_SIGNATURE, "at the proof's signature")
    print("class acu: a conversion at nat keeps nat :: C in its home; without the instance its Proven is refused")


def test_relation_after_declaration() raises:
    # S1's F1 (Definition Y-15a's "every later class-relation declaration"): cplus ACU at α^C, then a class D, the
    # relation D ≤ C, and nat :: D. In the theory nat : C, so cplus[nat] spines are ACU; the signature theory holds the
    # relation, so nat :: D is relevant to it, and the engine and the pass both normalize them.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var cls = _class(c, w, "C")
    var alpha = c.type_variable(_name(w, "a"), b)
    var cplus = c.constant(_name(w, "cplus"), b)
    _ = c.constant_term(cplus, _arrow(w, alpha, _arrow(w, alpha, alpha)), b)
    var sorted = c.sorted_type_variable(_name(w, "s"), [cls], b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    _ = _acu_at(c, w, cplus, sorted, "cp")
    var cls_d = _class(c, w, "D")
    # D ≤ C, witnessed by an axiom of_class_D(TYPE[a]) → of_class_C(TYPE[a]).
    var a = c.type_variable(_name(w, "ra"), b)
    var bb = _bool(c, w)
    var arrow = c.type_operator(_name(w, "->"), b)
    var imp = c.constant_term(c.constant(_name(w, "Data.Bool.==>"), b),
                              c.type_application(arrow, [bb, c.type_application(arrow, [bb, bb], b)], b), b)
    var rel_stmt = c.application(c.application(imp, _of_class(c, w, "D", a), b), _of_class(c, w, "C", a), b)
    var rel_ax = c.axiom(List[UInt64](), rel_stmt, b)
    _ = c.class_relation(cls_d, cls, UInt64(rel_ax.index), b)
    var witness = c.axiom(List[UInt64](), _of_class(c, w, "D", nat), b)
    _ = c.declare_instance(c.type_operator(_name(w, "nat"), b), List[UInt64](), cls_d, UInt64(witness.index), b)
    assert_true(c.sig == c.theory, "nat :: D, relevant through D ≤ C, is canonical for the engine")
    var fnat = c.constant_term(cplus, _arrow(w, nat, _arrow(w, nat, nat)), b)
    var x = c.variable_term(c.variable(_name(w, "x"), nat, b), b)
    var y = c.variable_term(c.variable(_name(w, "y"), nat, b), b)
    var z = c.variable_term(c.variable(_name(w, "z"), nat, b), b)
    assert_equal(_ap2(c, fnat, _ap2(c, fnat, x, y), z), _ap2(c, fnat, x, _ap2(c, fnat, y, z)),
                 "cplus[nat] spines are one ACU spine")
    var sig = c.sig
    var stop = _theory(bank, w)
    if stop:
        print("stopped", stop.value())
    assert_true(not stop, "the theory pass accepts")
    assert_equal(DagCheckView(w[].view()).signature_of(sig), sig, "the pass's signature theory is the engine's")
    print("class acu: a later class relation joins the signature theory; an instance at the subclass is relevant")


def run() raises:
    """Run the test's checks."""
    test_class_acu()
    test_join_closure()
    test_conversion_keeps_its_instance()
    test_relation_after_declaration()


def main() raises:
    run()
