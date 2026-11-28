"""K2.7 instance definitions through the construction engine: accepted, an overlap refused, a wrong type refused.

An overloaded constant `k : A` gets instance definitions at `nat`, `bool`
and `A → nat`, each `defineInstance` row concluding `⊢ k[τ] = t`; the
theory pass and the checker accept them. Then an instance at `bool → A`
is refused by the theory pass: renamed apart, its type arguments unify
with those of `A → nat` (orthogonality, Definition Y-5b), which they would
not if the two `A` were one variable. A body of another type is refused by
the engine. The overloading check (Lemma Y-3b) refuses a cyclic
`k[bool] := ¬k[bool]`, a cycle through a definition `D := k[bool]` with
`k[bool] := ¬D`, the same through an end `k[bool → bool]` that only the
scratch holds (`D := k[bool → bool](True)`), and `k[bool → B]` once a definition's end `k[A → nat]`
overlaps it (composability); it accepts `k[nat] := E` for a definition
`E := zero`. Two segments that each define `k[bool]`, orthogonal within
each, are refused when a theory joins them.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import CtxId, DECL_CLASS, DECL_DEFINITION, DECL_INSTANCE_DEFINITION, DSetId, DeclId, SegId, DagBank, DagWriter, HSetId, NodeId, TheoryId
from judgment_core.checker_base import Chunk, DETAIL_DECL_FORM, NO_OPERAND, Refusal, RefusalKind, RULE_DEFINE_INSTANCE
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Constructor, DagCheckView, check_dag_chunk, core_prefix
from judgment_core.checker.theory import check_theory
from checker_support import _arrow, _commit, _name


def _provided(mut c: Constructor, mut w: ArcPointer[DagWriter], d: UInt32, part: UInt32, row: UInt64) raises:
    # provided_statement(d, part) is the statement of the Proven the engine declares from the row [d, part]: the key
    # of its closure (Definitions I-5, Q-17), which a library writes for the part's statement identity.
    var b = Budget(UInt64.MAX)
    var conclusion = UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(row)))
    var thm = c.theorem(row, List[UInt64](), conclusion, b)
    var provided = c.provided_statement(d, b, part=part)
    assert_equal(DagCheckView(w[].view()).decl_operand(thm[0].index, 1), provided.index, "the provided statement")


def _instance(mut c: Constructor, mut w: ArcPointer[DagWriter], k: UInt64, type: UInt64, body: UInt64) raises:
    # defineInstance k[type] := body, and its row.
    var b = Budget(UInt64.MAX)
    var types: List[UInt64] = [type]
    var d = c.define_instance(k, Span(types), body, b)
    _ = _commit(c, w, RULE_DEFINE_INSTANCE, [UInt64(d[0].index), UInt64(d[1])])


def run() raises:
    """Run the test's checks."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = c.type_variable(_name(w, "A"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var truth = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_, b)
    var pick = c.constant_term(c.constant(_name(w, "pick"), b), a, b)
    var k = c.overloaded_constant(_name(w, "k"), a, b)
    _instance(c, w, k, nat, zero)
    _instance(c, w, k, bool_, truth)
    var xa = c.variable(_name(w, "x"), a, b)
    var poly: List[UInt64] = [_arrow(c, w, a, nat)]
    var pd = c.define_instance(k, Span(poly), c.abstraction(xa, zero, b), b)
    var pd_row = _commit(c, w, RULE_DEFINE_INSTANCE, [UInt64(pd[0].index), 0])
    _provided(c, w, pd[0].index, 0, pd_row)
    # A body of another type: refused by the engine.
    var wrong = False
    try:
        var types: List[UInt64] = [nat]
        _ = c.define_instance(k, Span(types), truth, b)
    except:
        wrong = True
    assert_true(wrong, "a body of another type is refused")
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, "the theory pass accepts the three instance definitions")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every defineInstance row passes")
    assert_true(not verdict.stop, "nothing stops the chunk")
    # k[bool → A] overlaps k[A → nat] once the two are renamed apart: refused.
    var xb = c.variable(_name(w, "y"), bool_, b)
    var types: List[UInt64] = [_arrow(c, w, bool_, a)]
    _ = c.define_instance(k, Span(types), c.abstraction(xb, pick, b), b)
    var bad_view = w[].view()
    var bs = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var bad = check_theory(bad_view, bad_view.theory_mark(), bad_view.top(), Budget(UInt64.MAX), bs)
    assert_true(Bool(bad.stop), "an overlapping instance definition stops the pass")
    var r = bad.stop.value()
    assert_equal(UInt8(r.kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "refusal kind")
    assert_equal(r.detail, DETAIL_DECL_FORM, "refusal detail")


def _stop(mut bank: DagBank, mut w: ArcPointer[DagWriter]) raises -> Refusal:
    # The theory pass over everything since the mark must stop; its refusal.
    var v = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(v, v.theory_mark(), v.top(), Budget(UInt64.MAX), ts)
    assert_true(Bool(tv.stop), "the theory pass stops")
    return tv.stop.value()


def cyclic() raises:
    """`k[bool] := ¬k[bool]` would prove False: refused."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = c.type_variable(_name(w, "A"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var k = c.overloaded_constant(_name(w, "k"), a, b)
    var not_ = c.constant_term(c.constant(_name(w, "Data.Bool.~"), b), _arrow(c, w, bool_, bool_), b)
    _instance(c, w, k, bool_, c.application(not_, c.constant_term(k, bool_, b), b))
    assert_equal(UInt8(_stop(bank, w).kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "a cyclic instance is refused")


def _world(mut bank: DagBank) raises -> ArcPointer[DagWriter]:
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    return w


def through_definition() raises:
    """D := k[bool], then k[bool] := ¬D: a cycle through a definition."""
    var bank = DagBank()
    var w = _world(bank)
    var b = Budget(UInt64.MAX)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = c.type_variable(_name(w, "A"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var k = c.overloaded_constant(_name(w, "k"), a, b)
    var dd = c.define_constant(_name(w, "D"), c.constant_term(k, bool_, b), b)
    _ = dd
    var not_ = c.constant_term(c.constant(_name(w, "Data.Bool.~"), b), _arrow(c, w, bool_, bool_), b)
    var d_t = c.constant_term(c.constant(_name(w, "D"), b), bool_, b)
    _instance(c, w, k, bool_, c.application(not_, d_t, b))
    assert_equal(UInt8(_stop(bank, w).kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "a cycle through D is refused")


def scratch_end() raises:
    """D := k[bool → bool](True), then k[bool → bool] := λx. ¬D: a cycle whose cached end k[bool → bool] is no view
    node, read in a later row of the same pass."""
    var bank = DagBank()
    var w = _world(bank)
    var b = Budget(UInt64.MAX)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = c.type_variable(_name(w, "A"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var bb = _arrow(c, w, bool_, bool_)
    var truth = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_, b)
    var k = c.overloaded_constant(_name(w, "k"), a, b)
    _ = c.define_constant(_name(w, "D"), c.application(c.constant_term(k, bb, b), truth, b), b)
    var not_ = c.constant_term(c.constant(_name(w, "Data.Bool.~"), b), bb, b)
    var d_t = c.constant_term(c.constant(_name(w, "D"), b), bool_, b)
    var x = c.variable(_name(w, "x"), bool_, b)
    _instance(c, w, k, bb, c.abstraction(x, c.application(not_, d_t, b), b))
    assert_equal(UInt8(_stop(bank, w).kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "the cycle through D's end is refused")


def overlapping_end() raises:
    """D : A → nat := k[A → nat] ends in k[A → nat]; k[bool → B] overlaps it: refused (composability)."""
    var bank = DagBank()
    var w = _world(bank)
    var b = Budget(UInt64.MAX)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = c.type_variable(_name(w, "A"), b)
    var bt = c.type_variable(_name(w, "B"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var k = c.overloaded_constant(_name(w, "k"), a, b)
    _ = c.define_constant(_name(w, "D"), c.constant_term(k, _arrow(c, w, a, nat), b), b)
    var pick = c.constant_term(c.constant(_name(w, "pick"), b), bt, b)
    var y = c.variable(_name(w, "y"), bool_, b)
    _instance(c, w, k, _arrow(c, w, bool_, bt), c.abstraction(y, pick, b))
    assert_equal(UInt8(_stop(bank, w).kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "an overlapping end is refused")


def through_definitions_accepted() raises:
    """E := zero, then k[nat] := E and k[bool] := (E = E): no cycle, nothing overlaps; accepted and checked."""
    var bank = DagBank()
    var w = _world(bank)
    var b = Budget(UInt64.MAX)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = c.type_variable(_name(w, "A"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var k = c.overloaded_constant(_name(w, "k"), a, b)
    _ = c.define_constant(_name(w, "E"), zero, b)
    var e = c.constant_term(c.constant(_name(w, "E"), b), nat, b)
    _instance(c, w, k, nat, e)
    var eq = c.constant_term(c.constant(_name(w, "="), b), _arrow(c, w, nat, _arrow(c, w, nat, bool_)), b)
    _instance(c, w, k, bool_, c.application(c.application(eq, e, b), c.constant_term(k, nat, b), b))
    var v = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(v, v.theory_mark(), v.top(), Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, "instances through definitions are accepted")
    var top = v.top()
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    assert_equal(len(verdict.refused), 0, "and their rows check")


def headless() raises:
    """The theory pass over a view that holds a definition's row, and a class's, but not yet the heads the producer
    registers just after them: the overloading check builds a declaration's own unit from its operands, so it
    decides it rather than reading a head the view lacks (INTERNAL, BROKEN, 1 in 20 convert-dag runs before)."""
    var bank = DagBank()
    var w = _world(bank)
    var b = Budget(UInt64.MAX)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var truth = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_, b)
    _ = c.constant_term(c.constant(_name(w, "headless.q"), b), bool_, b)  # opens the engine's segment
    var def_ops: List[UInt32] = [UInt32(_name(w, "headless.d")), UInt32(bool_), UInt32(truth), 0, 0]
    var d = w[].declare(DECL_DEFINITION, SegId(c.segment), TheoryId(c.theory), Span(def_ops))
    var cls_ops: List[UInt32] = [UInt32(_name(w, "headless.c")), 0, 0, UInt32(truth)]
    var parent = w[].view().decl(d).parent
    var vec = List[UInt32]()
    var pv = w[].view()
    for i in range(pv.theory_count(parent)):
        var e = pv.theory_entry(parent, i)
        vec.append(e[0].index)
        vec.append(e[1] if e[0].index != c.segment else pv.decl(d).position)
    var after_d = w[].intern_theory(Span(vec), 0, TheoryId(0xFFFF_FFFF), b)
    _ = w[].declare(DECL_CLASS, SegId(c.segment), after_d, Span(cls_ops))
    var v = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(v, v.theory_mark(), v.top(), Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, "a definition and a class are checked before their heads are registered")


def joined() raises:
    """Two sibling segments define k[bool] differently; each is orthogonal alone, their join is refused."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = c.type_variable(_name(w, "A"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var truth = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_, b)
    var q = c.constant_term(c.constant(_name(w, "q"), b), bool_, b)
    var k = c.overloaded_constant(_name(w, "k"), a, b)
    # The theory both segments extend: the one a further declaration in the engine's segment would have.
    var probe = c.constant_term(c.constant(_name(w, "probe"), b), bool_, b)
    _ = probe
    var cv = DagCheckView(w[].view())
    var kd = cv.head_decl(UInt32(k))
    var view = w[].view()
    var base = view.decl(DeclId(kd)).parent
    var entries = List[UInt32]()
    for i in range(view.theory_count(base)):
        var e = view.theory_entry(base, i)
        entries.append(e[0].index)
        entries.append(e[1])
    # base holds k only if k's segment is counted up to it: extend the engine's segment's count to k's position.
    var seg_k = cv.decl_segment(kd)
    var pos_k = cv.decl_position(kd)
    var found = False
    for i in range(0, len(entries), 2):
        if entries[i] == seg_k:
            entries[i + 1] = pos_k
            found = True
    if not found:
        entries.append(seg_k)
        entries.append(pos_k)
    var after_k = w[].intern_theory(Span(entries), 0, TheoryId(0xFFFF_FFFF), b)
    var s1 = w[].new_segment(after_k)
    var s2 = w[].new_segment(after_k)
    var ops1: List[UInt32] = [kd, 1, UInt32(bool_), UInt32(truth)]
    var ops2: List[UInt32] = [kd, 1, UInt32(bool_), UInt32(q)]
    _ = w[].declare(DECL_INSTANCE_DEFINITION, s1, after_k, Span(ops1))
    _ = w[].declare(DECL_INSTANCE_DEFINITION, s2, after_k, Span(ops2))
    var both = entries.copy()
    both.append(s1.index)
    both.append(1)
    both.append(s2.index)
    both.append(1)
    _ = w[].intern_theory(Span(both), 0, TheoryId(0xFFFF_FFFF), b)
    var r = _stop(bank, w)
    assert_equal(UInt8(r.kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "the join is refused")
    assert_equal(r.operand, NO_OPERAND, "by the theory row, not by either declaration")


def main() raises:
    run()
    cyclic()
    through_definition()
    scratch_end()
    overlapping_end()
    through_definitions_accepted()
    headless()
    joined()
    print("define instance: three orthogonal instance definitions check; an overlap and a wrong type are refused")
