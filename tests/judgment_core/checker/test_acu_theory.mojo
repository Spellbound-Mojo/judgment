"""ACU declarations in the DAG theory pass (K1.3's `AcuOperator`, Definition T-6; TD1.6's signature answers).

A ground ACU declaration of `plus : nat → nat → nat` with unit `zero` and
its three laws is accepted. Its theory is its own signature theory, with
one `ACU_OPERATORS` answer. A later axiom built in the root signature is
not canonical in the new one, so it is refused, which shows that later rows
of the same pass read the signature the pass decided.

Refused: a wrong law, a unit without a unit law, a logic-core constant, a
missing answer set (`MISMATCH`, a lookup miss), a second declaration that unifies with the
first, and a declaration at a class whose laws are not its class-level schemes (`MISMATCH`). A signature
answer read before the theory pass has published its signature is
`UNREADY`.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from std.collections import Dict
from termbank.dag import ANSWER_ACU_OPERATORS, AnswerKey, AnswerRow, DECL_ACU_OPERATOR, DagBank, DagWriter, HeadId, NodeId, TheoryId
from judgment_core.checker_base import (
    CheckFail, DETAIL_DECL_FORM, DETAIL_LOOKUP_MISS, DETAIL_NOT_CANONICAL, DETAIL_SIGNATURE, Refusal, RefusalKind,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Constructor, DagCheckView, core_prefix
from judgment_core.checker.theory import check_theory
from checker_support import _arrow, _name, _theory


struct _Fixture(Movable):
    var nat: UInt64
    var prop: UInt64
    var plus: UInt64
    var zero: UInt64
    var plus_decl: UInt32
    var zero_decl: UInt32

    def __init__(out self, nat: UInt64, prop: UInt64, plus: UInt64, zero: UInt64, plus_decl: UInt32, zero_decl: UInt32):
        self.nat = nat
        self.prop = prop
        self.plus = plus
        self.zero = zero
        self.plus_decl = plus_decl
        self.zero_decl = zero_decl


def _fixture(mut c: Constructor, mut w: ArcPointer[DagWriter], op: String = "plus") raises -> _Fixture:
    var b = Budget(UInt64.MAX)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var prop = UInt64(w[].view().core().prop)
    var plus = c.constant_term(c.constant(_name(w, op), b), _arrow(w, nat, _arrow(w, nat, nat)), b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var v = DagCheckView(w[].view())
    var pd = v.head_decl(v.node_head(UInt32(plus)))
    var zd = v.head_decl(v.node_head(UInt32(zero)))
    return _Fixture(nat, prop, plus, zero, pd, zd)


def _f(mut c: Constructor, fx: _Fixture, a: UInt64, x: UInt64) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    return c.application(c.application(fx.plus, a, b), x, b)


def _eq(mut c: Constructor, mut w: ArcPointer[DagWriter], fx: _Fixture, a: UInt64, x: UInt64) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var core = w[].view().core()
    var eq = c.constant_term(UInt64(core.eq), _arrow(w, fx.nat, _arrow(w, fx.nat, fx.prop)), b)
    return c.application(c.application(eq, a, b), x, b)


def _all(mut c: Constructor, mut w: ArcPointer[DagWriter], fx: _Fixture, x: UInt64, body: UInt64) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var core = w[].view().core()
    var all = c.constant_term(UInt64(core.forall_), _arrow(w, _arrow(w, fx.nat, fx.prop), fx.prop), b)
    return c.application(all, c.abstraction(x, body, b), b)


def _laws(mut c: Constructor, mut w: ArcPointer[DagWriter], fx: _Fixture, tag: String) raises -> List[UInt32]:
    # The associativity, commutativity and unit laws of plus, as named axioms.
    var b = Budget(UInt64.MAX)
    var xa = c.variable(_name(w, "a"), fx.nat, b)
    var xb = c.variable(_name(w, "b"), fx.nat, b)
    var xc = c.variable(_name(w, "c"), fx.nat, b)
    var a = c.variable_term(xa, b)
    var bb = c.variable_term(xb, b)
    var cc = c.variable_term(xc, b)
    var assoc = _all(c, w, fx, xa, _all(c, w, fx, xb, _all(c, w, fx, xc,
        _eq(c, w, fx, _f(c, fx, _f(c, fx, a, bb), cc), _f(c, fx, a, _f(c, fx, bb, cc))))))
    var comm = _all(c, w, fx, xa, _all(c, w, fx, xb, _eq(c, w, fx, _f(c, fx, a, bb), _f(c, fx, bb, a))))
    var unit = _all(c, w, fx, xa, _eq(c, w, fx, _f(c, fx, fx.zero, a), a))
    var out = List[UInt32]()
    out.append(c.axiom_named(_name(w, String(tag, ".assoc")), assoc, b).index)
    out.append(c.axiom_named(_name(w, String(tag, ".comm")), comm, b).index)
    out.append(c.axiom_named(_name(w, String(tag, ".unit")), unit, b).index)
    return out^


def _acu(mut c: Constructor, mut w: ArcPointer[DagWriter], constant: UInt32, unit: UInt64, assoc: UInt32,
         comm: UInt32, law: UInt32, with_law: Bool = True, with_set: Bool = True,
         others: List[UInt32] = []) raises -> UInt32:
    # `D*T;?R;DD?D;` with no type arguments; the producer's ACU_OPERATORS set when asked.
    var b = Budget(UInt64.MAX)
    var ops: List[UInt32] = [constant, 0]
    if unit != UInt64.MAX:
        ops.append(1)
        ops.append(UInt32(unit))
    else:
        ops.append(0)
    ops.append(assoc)
    ops.append(comm)
    if with_law:
        ops.append(1)
        ops.append(law)
    else:
        ops.append(0)
    if with_set:
        return c._declare(DECL_ACU_OPERATOR, ops, b, acu_set=others.copy()).index
    return c._declare(DECL_ACU_OPERATOR, ops, b).index


def _kind_is(stop: Optional[Refusal], kind: RefusalKind, detail: UInt16, what: String) raises:
    assert_true(Bool(stop), String(what, ": refused"))
    if stop.value().kind != kind or stop.value().detail != detail:
        print(what, "refused as", stop.value())
    assert_equal(UInt8(stop.value().kind.code), UInt8(kind.code), String(what, ": refusal kind"))
    assert_equal(stop.value().detail, detail, String(what, ": refusal detail"))


def test_accepted_and_read() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var fx = _fixture(c, w)
    var laws = _laws(c, w, fx, "plus")
    var d = _acu(c, w, fx.plus_decl, fx.zero, laws[0], laws[1], laws[2])
    var sig = DagCheckView(w[].view()).decl_parent(d)
    _ = sig
    # Before the theory pass: a signature answer of the new theory fails closed.
    var theory = c.theory
    var early = DagCheckView(w[].view())
    var unready = False
    try:
        _ = early.sig_acu_count(theory, fx.plus_decl)
    except e:
        unready = e.kind == RefusalKind.UNREADY
    assert_true(unready, "an unpublished signature's answer is UNREADY")
    var stop = _theory(bank, w)
    if stop:
        print("stopped", stop.value())
    assert_true(not stop, "the ACU declaration is accepted")
    var v = DagCheckView(w[].view())
    assert_equal(v.signature_of(theory), theory, "the theory after it is its own signature theory")
    assert_equal(v.sig_acu_count(theory, fx.plus_decl), UInt32(1), "one ACU declaration for plus")
    assert_equal(v.sig_acu(theory, fx.plus_decl, 0), d, "the ACU declaration")
    assert_equal(v.sig_acu_count(theory, fx.zero_decl), UInt32(0), "none for zero")
    print("acu theory: accepted, its signature answers read")


def test_later_row_reads_signature() raises:
    # An axiom f(f(a, b), c) = f(a, f(b, c)) made after the declaration, in the root signature's form: not canonical
    # in the new one, refused by the same pass.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var fx = _fixture(c, w)
    var laws = _laws(c, w, fx, "plus")
    _ = _acu(c, w, fx.plus_decl, fx.zero, laws[0], laws[1], laws[2])
    _ = _laws(c, w, fx, "again")
    _kind_is(_theory(bank, w), RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, "a statement canonical only in the root signature")
    print("acu theory: a later row is read in the new signature")


def test_refusals() raises:
    for k in range(5):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var fx = _fixture(c, w)
        var laws = _laws(c, w, fx, "plus")
        if k == 0:
            # Commutativity cited as associativity.
            _ = _acu(c, w, fx.plus_decl, fx.zero, laws[1], laws[1], laws[2])
            _kind_is(_theory(bank, w), RefusalKind.MISMATCH, DETAIL_DECL_FORM, "a wrong law")
        elif k == 1:
            _ = _acu(c, w, fx.plus_decl, fx.zero, laws[0], laws[1], laws[2], with_law=False)
            _kind_is(_theory(bank, w), RefusalKind.MISMATCH, DETAIL_DECL_FORM, "a unit without its law")
        elif k == 2:
            var and_d = DagCheckView(w[].view()).head_decl(w[].view().core().and_)
            _ = _acu(c, w, and_d, UInt64.MAX, laws[0], laws[1], 0, with_law=False)
            _kind_is(_theory(bank, w), RefusalKind.MISMATCH, DETAIL_DECL_FORM, "a logic-core constant")
        elif k == 3:
            _ = _acu(c, w, fx.plus_decl, fx.zero, laws[0], laws[1], laws[2], with_set=False)
            _kind_is(_theory(bank, w), RefusalKind.MISMATCH, DETAIL_LOOKUP_MISS, "a missing answer set")
        else:
            var d = _acu(c, w, fx.plus_decl, fx.zero, laws[0], laws[1], laws[2])
            # A second one for plus at the same (no) type arguments; the producer's set holds both.
            _ = _acu(c, w, fx.plus_decl, fx.zero, laws[0], laws[1], laws[2], others=[d])
            _kind_is(_theory(bank, w), RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM, "a second unifying declaration")
    print("acu theory: wrong law, unit without law, core constant, missing set, overlap refused")


def _class(mut c: Constructor, mut w: ArcPointer[DagWriter], name: String) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var bool_t = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var true_t = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_t, b)
    return UInt64(c.declare_class(_name(w, name), List[UInt64](), List[UInt64](), true_t, b).index)


def test_at_class_unsupported() raises:
    # cop : α → α → α at α^C, an ACU declaration at a class (K2.9), citing plus's laws over nat, not class-level
    # schemes over α^C: refused at the laws (test_dag_class_acu accepts one with its schemes).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var fx = _fixture(c, w)
    var laws = _laws(c, w, fx, "plus")
    var cls = _class(c, w, "C")
    var alpha = c.type_variable(_name(w, "a"), b)
    var cop = c.constant_term(c.constant(_name(w, "cop"), b), _arrow(w, alpha, _arrow(w, alpha, alpha)), b)
    var v = DagCheckView(w[].view())
    var cop_d = v.head_decl(v.node_head(UInt32(cop)))
    var sorted = c.sorted_type_variable(_name(w, "s"), [cls], b)
    var ops: List[UInt32] = [cop_d, 1, UInt32(sorted), 0, laws[0], laws[1], 0]
    _ = c._declare(DECL_ACU_OPERATOR, ops, b, acu_set=List[UInt32]())
    _kind_is(_theory(bank, w), RefusalKind.MISMATCH, DETAIL_DECL_FORM, "a class-level declaration citing ground laws")
    print("acu theory: at a class, with laws that are not its schemes, refused")


def test_merge() raises:
    # Two branches over one theory, each with an ACU declaration; their join is its own signature theory. Distinct
    # constants (plus, times) pass with both answers; plus in both, unifying, is refused (K1.3's merge condition).
    for k in range(2):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var fx = _fixture(c, w)
        var fx2 = _fixture(c, w, "times")
        var laws = _laws(c, w, fx, "plus")
        var laws2 = _laws(c, w, fx2, "times")
        c.close_segment()
        var root = c.theory
        var vec = c.base.copy()
        var top = c.top
        var anchor = c.anchor
        var d1 = _acu(c, w, fx.plus_decl, fx.zero, laws[0], laws[1], laws[2])
        var first = c.segment
        var first_count = c.count
        c.segment = UInt32(0xFFFF_FFFF)
        c.count = 0
        c.theory = root
        c.top = top
        c.anchor = anchor
        var d2: UInt32
        if k == 0:
            d2 = _acu(c, w, fx2.plus_decl, fx.zero, laws2[0], laws2[1], laws2[2])
        else:
            d2 = _acu(c, w, fx.plus_decl, fx.zero, laws[0], laws[1], laws[2])
        vec.append(first)
        vec.append(first_count)
        vec.append(c.segment)
        vec.append(c.count)
        var joined = w[].intern_theory(Span(vec), 1, TheoryId.none(), b).index
        var stop = _theory(bank, w)
        if k == 0:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "a join of two signatures passes")
            var v = DagCheckView(w[].view())
            assert_equal(v.signature_of(joined), joined, "the join is its own signature theory")
            assert_equal(v.sig_acu(joined, fx.plus_decl, 0), d1, "plus's declaration in the join")
            assert_equal(v.sig_acu(joined, fx2.plus_decl, 0), d2, "times's declaration in the join")
        else:
            _kind_is(stop, RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM, "two unifying declarations joined")
    print("acu theory: a join's signature answers; overlapping declarations across a join refused")


def test_refused_row_keeps_no_answers() raises:
    # S2's B1: plus's ACU declaration, then times's without the producer's set. The row after times is refused (a
    # lookup miss) after its plus answer was computed; the refused verdict, submitted, publishes no answer keyed at
    # that theory.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var fx = _fixture(c, w)
    var fx2 = _fixture(c, w, "times")
    var laws = _laws(c, w, fx, "plus")
    var laws2 = _laws(c, w, fx2, "times")
    _ = _acu(c, w, fx.plus_decl, fx.zero, laws[0], laws[1], laws[2])
    _ = _acu(c, w, fx2.plus_decl, fx.zero, laws2[0], laws2[1], laws2[2], with_set=False)
    var t2 = c.theory
    var dv = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
    _kind_is(tv.stop, RefusalKind.MISMATCH, DETAIL_LOOKUP_MISS, "the row without its set")
    _ = bank.submit(tv^.take())
    var out = AnswerRow(0, 0xFFFF_FFFF, 0xFFFF_FFFF, 0xFFFF_FFFF, 0xFFFF_FFFF, 0, 0)
    var found = w[].view().answer(AnswerKey(ANSWER_ACU_OPERATORS, t2, fx.plus_decl, 0xFFFF_FFFF), out)
    assert_true(not found, "no answer is published at the refused theory")
    print("acu theory: a refused row publishes no partial answers")


def run() raises:
    """Run the test's checks."""
    test_accepted_and_read()
    test_later_row_reads_signature()
    test_refusals()
    test_at_class_unsupported()
    test_merge()
    test_refused_row_keeps_no_answers()


def main() raises:
    run()
