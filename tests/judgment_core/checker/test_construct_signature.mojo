"""The construction engine's own signature (stage 4): canonical declarations through `Constructor`.

After `declare_acu_operator` the engine builds for the new signature:
`add(add(x, y), z)` is one flattened ACU spine, and an axiom stating it is
canonical, so the theory pass accepts it. (Stage 2's test shows the same
axiom in the root form refused.) After `declare_literal_kind`, `literal`
makes integer atoms, and the engine evaluates on them: `add(2, 2)` is the
literal 4, and `lt(zero, 2)` is `True`. The theory pass accepts all of it,
and the engine's signature answers are the pass's. A second engine that
adopts the ACU declaration enters its signature and builds the same
flattened spine; an engine adopting the declarations in order records the
same signatures, and one adopting a canonical declaration out of order
raises. A proof whose two hypotheses one later ACU declaration normalizes to one
closed form is refused `MISMATCH` by `theorem` after it (Proposition Q-3c). A `use` of a fact stated before an ACU declaration, made after
it, is produced and accepted (the stored statement lifted). `literal_of` reads 2, the bound zero (as 0), and no
literal from a variable, and fails closed at an unpublished theory.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_LITERAL_KIND, DagBank, DagWriter, DeclId, HeadId, NodeId, TheoryId
from judgment_core.checker_base import (
    DETAIL_DECL_FORM, K_LITERAL, OP_ADD, OP_INV, OP_LE, OP_LT, OP_MUL, OP_NEG, OP_ONE, OP_ZERO, Refusal, RefusalKind,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Constructor, DagCheckView, check_dag_chunk, core_prefix, literal_of
from judgment_core.checker_base import Chunk, RULE_AXIOM, RULE_USE, RULE_ASSUME, RULE_DEDUCT_ANTISYM
from judgment_core.checker_base import Ref
from judgment_core.literal_values import LiteralImpl
from judgment_core.literals import encode, is_zero
from judgment_core.checker.theory import check_theory
from checker_support import _Int, _all, _ap, _arrow, _commit, _decl, _laws, _name, _theory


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
    return c.declare_acu_operator(f, unit, d1, d2, d3, b).index


def test_engine_signature() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var z = _Int(c, w)
    var laws = _laws(c, w, z, "int")
    var root = c.sig
    # A named axiom stated before the ACU declaration that rewrites its statement: its own row stays citable.
    var ex = c.variable(_name(w, "e.x"), z.int_t, b)
    var ey = c.variable(_name(w, "e.y"), z.int_t, b)
    var ew = c.variable(_name(w, "e.w"), z.int_t, b)
    var ext = c.variable_term(ex, b)
    var eyt = c.variable_term(ey, b)
    var ewt = c.variable_term(ew, b)
    var early = c.axiom_named(_name(w, "early"), _all(c, w, z, ex, _all(c, w, z, ey, _all(c, w, z, ew,
        _ap(c, z.eq, [_ap(c, z.add, [_ap(c, z.add, [ext, eyt]), ewt]), ewt])))), b)
    var acu_add = _acu(c, w, z, z.add, z.zero, "add")
    _ = c.nd_row(RULE_AXIOM, [UInt64(early.index), 0], b)
    assert_true(c.sig != root and c.sig == c.theory, "the ACU declaration's theory is the engine's signature")
    _ = _acu(c, w, z, z.mul, z.one, "mul")
    # add(add(x, y), w) and add(x, add(y, w)) are one canonical spine now.
    var xx = c.variable(_name(w, "x"), z.int_t, b)
    var xy = c.variable(_name(w, "y"), z.int_t, b)
    var xw = c.variable(_name(w, "w"), z.int_t, b)
    var x = c.variable_term(xx, b)
    var y = c.variable_term(xy, b)
    var u = c.variable_term(xw, b)
    var left = _ap(c, z.add, [_ap(c, z.add, [x, y]), u])
    var right = _ap(c, z.add, [x, _ap(c, z.add, [y, u])])
    assert_equal(left, right, "the engine flattens the ACU spine")
    # A second engine on the same bank adopts the ACU declarations (as a loaded library's or a merged fork's): it
    # enters the same signature and builds the same flattened spine.
    var c2 = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    c2.adopt_declaration(acu_add, b)
    var x2 = c2.variable_term(xx, b)
    var y2 = c2.variable_term(xy, b)
    var u2 = c2.variable_term(xw, b)
    var add_mid = c.sig
    _ = add_mid
    var left2 = _ap(c2, z.add, [_ap(c2, z.add, [x2, y2]), u2])
    assert_equal(left2, _ap(c2, z.add, [x2, _ap(c2, z.add, [y2, u2])]), "the adopting engine flattens too")
    assert_true(c2.sig != c2.plain, "the adopting engine entered the ACU signature")
    _ = c.axiom_named(_name(w, "spine"), _all(c, w, z, xx, _all(c, w, z, xy, _all(c, w, z, xw,
        _ap(c, z.eq, [_ap(c, z.add, [_ap(c, z.add, [x, y]), u]), u])))), b)
    # The integer kind, then literals evaluated by the engine.
    var binds: List[Tuple[Int, UInt64]] = [(OP_ZERO, z.zero), (OP_ONE, z.one), (OP_ADD, z.add), (OP_MUL, z.mul),
                                          (OP_NEG, z.neg), (OP_LT, z.lt), (OP_LE, z.le)]
    var ilaws = List[Tuple[Int, UInt32]]()
    for l in laws:
        ilaws.append((Int(l[0]), l[1]))
    var k = c.declare_literal_kind(_name(w, "intlit"), 1, z.int_t, UInt64.MAX, binds, ilaws, UInt32(0xFFFF_FFFF), b).index
    assert_true(c.sig == c.theory, "the kind's theory is the engine's signature")
    var two = c.literal(k, [UInt8(0), UInt8(2)], b)
    var four = c.literal(k, [UInt8(0), UInt8(4)], b)
    assert_equal(_ap(c, z.add, [two, two]), four, "add(2, 2) is the literal 4")
    var truth = UInt64(w[].view().core().true_)
    assert_equal(_ap(c, z.lt, [z.zero, two]), truth, "lt(0, 2) evaluates to True")
    _ = c.axiom_named(_name(w, "four"), _ap(c, z.eq, [_ap(c, z.add, [two, two]), _ap(c, z.mul, [two, two])]), b)
    var sig = c.sig
    var stop = _theory(bank, w)
    if stop:
        print("stopped", stop.value())
    assert_true(not stop, "the theory pass accepts the engine's canonical declarations and statements")
    var v = DagCheckView(w[].view())
    assert_equal(v.signature_of(c.theory), sig, "the pass's signature is the engine's")
    assert_equal(v.sig_binding(sig, UInt32(z.add)), (k << 4) | UInt32(OP_ADD), "BINDING of add")
    assert_equal(v.sig_acu_count(sig, _decl(w, z.add)), UInt32(1), "add's ACU answer")
    # literal_of (K2.3's DAG form): an atom, the ZERO instance, and a non-literal; UNREADY at an unpublished theory.
    var ls = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var r = literal_of(v, ls, c.theory, Ref(UInt32(two)))
    assert_true(Bool(r), "2 is a literal")
    assert_equal(r.value().kind, k, "of the integer kind")
    assert_true(encode(LiteralImpl.EXACT_INTEGER, r.value().value) == [UInt8(0), UInt8(2)], "with the value 2")
    var r0 = literal_of(v, ls, c.theory, Ref(UInt32(z.zero)))
    assert_true(Bool(r0) and is_zero(r0.value().value), "zero is the literal 0, through its BINDING")
    assert_true(not literal_of(v, ls, c.theory, Ref(UInt32(x))), "a variable is no literal")
    _ = c.type_application(c.type_operator(_name(w, "later_t"), b), List[UInt64](), b)
    var unready = False
    try:
        _ = literal_of(DagCheckView(w[].view()), ls, c.theory, Ref(UInt32(two)))
    except e:
        unready = e.kind == RefusalKind.UNREADY
    assert_true(unready, "a theory the pass has not published is UNREADY")
    print("construct signature: ACU and literal kinds through the engine; its signature agrees with the pass; literal_of")


def test_adoption_and_old_facts() raises:
    # S1's review of stage 4: (A) an engine adopting the declarations in order records the same signature for a later
    # theory as the declaring engine; (B) adopting a canonical declaration out of order raises; (E) a `use` of a fact
    # stated before an ACU declaration, made after it.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var z = _Int(c, w)
    var laws = _laws(c, w, z, "int")
    var acu_add = _acu(c, w, z, z.add, z.zero, "add")
    var acu_mul = _acu(c, w, z, z.mul, z.one, "mul")
    var later = c.axiom_named(_name(w, "later"), _ap(c, z.lt, [z.zero, z.one]), b).index
    var sig = c.sig
    # (A)
    var c2 = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    # Every declaration from add's ACU declaration on, in commit order (mul's laws come between the two).
    for d in range(Int(acu_add), Int(later) + 1):
        c2.adopt_declaration(UInt32(d), b)
    assert_equal(c2.sig, sig, "the adopting engine reaches the same signature")
    assert_equal(c2.view.signature_of(c.theory), sig, "and records it for the theory after a later declaration")
    # (B)
    var c3 = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var raised = False
    try:
        c3.adopt_declaration(acu_mul, b)
    except:
        raised = True
    assert_true(raised, "adopting mul's ACU declaration before add's raises")
    # (E) R6 (∀x. x + neg x = zero), declared before add became ACU, used after it.
    var first = w[].view().top()
    var produced = True
    var row = UInt32(0)
    try:
        row = c.nd_row(RULE_USE, [UInt64(c.top), UInt64(laws[0][1]), 0, 0], b)
    except e:
        produced = False
        print("use of an older fact: the engine refuses:", e)
    # Pinned: the engine produces the row (it lifts the stored statement into its signature), and the checker accepts
    # it, its statement read in the row's signature as `use` reads declarations (K1.3's lifting).
    assert_true(produced, "the engine produces a use of an older fact")
    var stop = _theory(bank, w)
    if stop:
        print("stopped", stop.value())
    assert_true(not stop, "the theory pass accepts")
    if produced:
        var v = DagCheckView(w[].view())
        var ks = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var verdict = check_dag_chunk(v, Chunk(first, v.top()), Budget(UInt64.MAX), ks)
        for f in verdict.refused:
            print("use of an older fact: refused", f)
        assert_true(not verdict.stop and len(verdict.refused) == 0, "use of an older fact after the ACU declaration")
        _ = row
    print("construct signature: adoption records signatures and checks order; an older fact used after an ACU declaration")


def test_hypotheses_merged_by_acu() raises:
    # {(x + y) + u = x, x + (y + u) = x}: distinct canonical hypotheses before add is ACU, one closed form after. K of
    # the proof's sequent, taken under the later signature, refuses it MISMATCH (Proposition Q-3c, Lemma Q-2b(4)).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var z = _Int(c, w)
    var x = c.variable_term(c.variable(_name(w, "x"), z.int_t, b), b)
    var y = c.variable_term(c.variable(_name(w, "y"), z.int_t, b), b)
    var u = c.variable_term(c.variable(_name(w, "u"), z.int_t, b), b)
    var g = _ap(c, z.eq, [_ap(c, z.add, [_ap(c, z.add, [x, y]), u]), x])
    var h = _ap(c, z.eq, [_ap(c, z.add, [x, _ap(c, z.add, [y, u])]), x])
    assert_true(g != h, "distinct before the ACU declaration")
    var both = _commit(c, w, RULE_DEDUCT_ANTISYM, [_commit(c, w, RULE_ASSUME, [g]), _commit(c, w, RULE_ASSUME, [h])])
    var conclusion = UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(both)))
    _ = _acu(c, w, z, z.add, z.zero, "add")
    var refused = False
    try:
        _ = c.theorem(both, [g, h], conclusion, b)
    except e:
        refused = String(RefusalKind.MISMATCH) in String(e)
    assert_true(refused, "one closed form under the later signature: MISMATCH")


def run() raises:
    """Run the test's checks."""
    test_engine_signature()
    test_adoption_and_old_facts()
    test_hypotheses_merged_by_acu()


def main() raises:
    run()
