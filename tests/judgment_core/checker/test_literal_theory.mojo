"""Literal kinds in the DAG theory pass (K1.3's `LiteralKind`, Definition T-7; C1.4; TD1.6's signature answers).

An `EXACT_INTEGER` kind (and, the same with `INV` and F2, an
`EXACT_RATIONAL` one) on `int` with no domain binds `zero`, `one`,
`add`, `mul` (ACU, with units `zero` and `one`), `neg`, `lt` and `le`,
and cites R6, R7 and O1–O7. The laws are written here by hand with the
construction engine, independently of the pass's law builder. The kind is
accepted, with its `CARRIER` and `BINDING` answers, and a definition whose
body is one of its literals (Definition Y-4's items of a literal) is
accepted.

Refused:
- a missing law, a wrong law, and a rational kind without F2
  (`MISMATCH`);
- `ADD` bound to an instance that is not an ACU instance
  (`SIDE_CONDITION`);
- `LT` bound to `eq[int]`, which `EQ` binds implicitly, or to an
  overloaded constant (`MISMATCH`);
- a second kind on the same carrier (`SIDE_CONDITION`);
- a law cited that the kind does not require (`MISMATCH`).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_LITERAL_KIND, DagBank, DagWriter, DeclId, HeadId, NodeId, TheoryId
from judgment_core.checker_base import (
    DETAIL_DECL_FORM, K_LITERAL, OP_ADD, OP_INV, OP_LE, OP_LT, OP_MUL, OP_NEG, OP_ONE, OP_ZERO, Refusal, RefusalKind,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Constructor, DagCheckView, core_prefix
from judgment_core.checker.theory import check_theory
from checker_support import _Int, _all, _ap, _arrow, _decl, _laws, _name, _theory


def _acu(mut c: Constructor, mut w: ArcPointer[DagWriter], z: _Int, f: UInt64, unit: UInt64, tag: String) raises -> UInt32:
    # f's ACU declaration with its three laws.
    var b = Budget(UInt64.MAX)
    var xa = c.variable(_name(w, "a"), z.int_t, b)
    var xb = c.variable(_name(w, "b"), z.int_t, b)
    var xc = c.variable(_name(w, "c"), z.int_t, b)
    var a = c.variable_term(xa, b)
    var bb = c.variable_term(xb, b)
    var cc = c.variable_term(xc, b)
    var assoc = _all(c, w, z, xa, _all(c, w, z, xb, _all(c, w, z, xc,
        _ap(c, z.eq, [_ap(c, f, [_ap(c, f, [a, bb]), cc]), _ap(c, f, [a, _ap(c, f, [bb, cc])])]))))
    var comm = _all(c, w, z, xa, _all(c, w, z, xb, _ap(c, z.eq, [_ap(c, f, [a, bb]), _ap(c, f, [bb, a])])))
    var ul = _all(c, w, z, xa, _ap(c, z.eq, [_ap(c, f, [unit, a]), a]))
    var d1 = c.axiom_named(_name(w, String(tag, ".assoc")), assoc, b).index
    var d2 = c.axiom_named(_name(w, String(tag, ".comm")), comm, b).index
    var d3 = c.axiom_named(_name(w, String(tag, ".unit")), ul, b).index
    var ops: List[UInt32] = [_decl(w, f), 0, 1, UInt32(unit), d1, d2, 1, d3]
    return c._declare(DECL_ACU_OPERATOR, ops, b, acu_set=List[UInt32]()).index


def _kind(mut c: Constructor, mut w: ArcPointer[DagWriter], z: _Int, name: String, laws: List[Tuple[UInt32, UInt32]],
          lt: UInt64, rational: Bool = False) raises -> UInt32:
    # `SNT?T;*NR;*ND;?D;`: EXACT_INTEGER on int, no domain, no base; its head lit:<name>.
    var b = Budget(UInt64.MAX)
    var pool = UInt32(_name(w, name))
    var binds: List[Tuple[Int, UInt64]] = [(OP_ZERO, z.zero), (OP_ONE, z.one), (OP_ADD, z.add), (OP_MUL, z.mul),
                                          (OP_NEG, z.neg), (OP_LT, lt), (OP_LE, z.le)]
    if rational:
        binds.append((OP_INV, z.inv))
    var impl = UInt32(2) if rational else UInt32(1)
    var ops: List[UInt32] = [pool, impl, UInt32(z.int_t), 0, UInt32(len(binds))]
    for p in binds:
        ops.append(UInt32(p[0]))
        ops.append(UInt32(p[1]))
    ops.append(UInt32(len(laws)))
    for l in laws:
        ops.append(l[0])
        ops.append(l[1])
    ops.append(0)
    var d = c._declare(DECL_LITERAL_KIND, ops, b)
    _ = w[].register_head(String("lit:", name).as_bytes(), 0, False, 2, 0, False, 0, d, b, kind=K_LITERAL)
    return d.index


def _kind_is(stop: Optional[Refusal], kind: RefusalKind, what: String) raises:
    assert_true(Bool(stop), String(what, ": refused"))
    if stop.value().kind != kind:
        print(what, "refused as", stop.value())
    assert_equal(UInt8(stop.value().kind.code), UInt8(kind.code), String(what, ": refusal kind"))


def test_kinds() raises:
    for k in range(10):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var z = _Int(c, w)
        # The laws first: stated in the root signature's form, they are canonical only before add and mul are ACU.
        var rational = k >= 7
        var laws = _laws(c, w, z, "int", rational=rational)
        if k == 8:
            _ = laws.pop()  # F2 missing
        if k != 3:
            _ = _acu(c, w, z, z.add, z.zero, "add")
        _ = _acu(c, w, z, z.mul, z.one, "mul")
        var lt = z.lt
        if k == 1:
            _ = laws.pop(7)  # O6 missing
        elif k == 2:
            laws[7] = (laws[7][0], laws[0][1])  # O6 cited as R6's statement
        elif k == 4:
            lt = z.eq
        elif k == 9:
            # LT bound to an overloaded constant at int → int → Prop: C1.4 binds plain Constants only.
            var i_i_p = _arrow(w, z.int_t, _arrow(w, z.int_t, z.prop))
            var olt = c.overloaded_constant(_name(w, "olt"), i_i_p, b)
            lt = c.constant_term(olt, i_i_p, b)
        elif k == 6:
            # R1 (code 0): D 0, never required without a domain.
            laws.append((UInt32(0), laws[0][1]))
        var d = _kind(c, w, z, "intlit", laws, lt, rational=rational)
        if k == 5:
            _ = _kind(c, w, z, "intlit2", laws, lt)
        var stop = _theory(bank, w)
        if k == 0:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "the integer kind is accepted")
            var v = DagCheckView(w[].view())
            var sig = c.theory
            assert_equal(v.signature_of(sig), sig, "its theory is its own signature theory")
            assert_equal(v.sig_carrier(sig, UInt32(z.int_t)), d, "CARRIER")
            assert_equal(v.sig_binding(sig, UInt32(z.add)), (d << 4) | UInt32(OP_ADD), "BINDING of add")
            assert_equal(v.sig_binding(sig, UInt32(z.lt)), (d << 4) | UInt32(OP_LT), "BINDING of lt")
            assert_equal(v.sig_binding(sig, UInt32(z.eq)), UInt32(0xFFFF_FFFF), "eq[int] has no BINDING answer")
            # A definition whose body is a literal (Definition Y-4: the literal counts as its kind's bound instances
            # and carrier), as scalar.sqrt's (1+1)⁻¹ canonicalizes to the literal 1/2.
            var two = c.literal(d, [UInt8(0), UInt8(2)], b)
            _ = c.define_constant(_name(w, "two"), two, b, transparent=True)
            var defined = _theory(bank, w)
            if defined:
                print("stopped", defined.value())
            assert_true(not defined, "definitions whose bodies hold literals are accepted")
        elif k == 7:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "the rational kind (with INV and F2) is accepted")
            var v = DagCheckView(w[].view())
            assert_equal(v.sig_binding(c.theory, UInt32(z.inv)), (d << 4) | UInt32(OP_INV), "BINDING of inv")
        elif k == 1 or k == 2 or k == 6 or k == 8:
            _kind_is(stop, RefusalKind.MISMATCH, "a missing, wrong or unrequired law")
        elif k == 3:
            _kind_is(stop, RefusalKind.SIDE_CONDITION, "ADD without an ACU declaration")
        elif k == 4 or k == 9:
            _kind_is(stop, RefusalKind.MISMATCH, "LT bound to eq[int] or to an overloaded constant")
        else:
            _kind_is(stop, RefusalKind.SIDE_CONDITION, "a second kind on the carrier")
    print("literal theory: the integer kind accepted with its answers; missing, wrong, unrequired law, non-ACU ADD, eq binding, second carrier refused")


def test_join_carrier() raises:
    # Two branches over one theory with add and mul ACU, each declaring a kind on int: their join holds two kinds on
    # one carrier, refused (K1.3's merge condition). With the kind in one branch only, the join passes and carries
    # its answers.
    for k in range(2):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var z = _Int(c, w)
        var laws = _laws(c, w, z, "int")
        _ = _acu(c, w, z, z.add, z.zero, "add")
        _ = _acu(c, w, z, z.mul, z.one, "mul")
        c.close_segment()
        var root = c.theory
        var vec = c.base.copy()
        var top = c.top
        var anchor = c.anchor
        var d1 = _kind(c, w, z, "intlit", laws, z.lt)
        var first = c.segment
        var first_count = c.count
        c.segment = UInt32(0xFFFF_FFFF)
        c.count = 0
        c.theory = root
        c.top = top
        c.anchor = anchor
        if k == 1:
            _ = _kind(c, w, z, "intlit2", laws, z.lt)
        else:
            # A harmless declaration in the second branch: a type.
            _ = c.type_application(c.type_operator(_name(w, "other_t"), b), List[UInt64](), b)
        vec.append(first)
        vec.append(first_count)
        vec.append(c.segment)
        vec.append(c.count)
        var joined = w[].intern_theory(Span(vec), 1, TheoryId.none(), b).index
        var stop = _theory(bank, w)
        if k == 0:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "a join with one kind passes")
            # The join's signature theory is the first branch's, strictly below the join (TD1.6), where the answers
            # are keyed.
            var v = DagCheckView(w[].view())
            var sig = v.signature_of(joined)
            assert_true(sig != joined, "the join's signature theory is the branch's")
            assert_equal(v.sig_carrier(sig, UInt32(z.int_t)), d1, "the join's CARRIER")
        else:
            _kind_is(stop, RefusalKind.SIDE_CONDITION, "two kinds on one carrier joined")
    print("literal theory: a join's literal answers; two kinds on one carrier across a join refused")


def run() raises:
    """Run the test's checks."""
    test_kinds()
    test_join_carrier()


def main() raises:
    run()
