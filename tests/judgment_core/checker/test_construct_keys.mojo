"""Keyed theorems with several type variables, as an article states them: refl of a polymorphic function, then thm.

Regressions for engine sessions reading rows interned after their view
was taken (`INTERNAL`, `BROKEN`): `Constructor.theorem` refusing `⊢ f = f` with `f : A → B`
(`INTERNAL`, `BROKEN`) once earlier jobs had run in its scratch session.
MULTI is S1's generator case: f : A→B, g : B→A, h : A→B→C, k : C→B→A,
each refl then thm. And a type definition whose predicate is a partially
applied constant no row holds yet (`rel zero`, from `⊢ rel zero zero` by ∀E),
which `define_type_operator` built, interned and then read in one
session; and a polymorphic type definition whose keyed witness states
its `∃` up to the key renaming, which keeps its declared predicate.
Every produced row then passes the checker; a witness of another
statement is refused.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import CtxId, DECL_DEFINITION, DECL_TYPE_DEFINITION, DSetId, DagBank, DagWriter, HSetId, NodeId, TheoryId
from judgment_core.checker_base import (
    Chunk, DETAIL_DECL_FORM, Refusal, RefusalKind, RULE_REFL, RULE_THM, RULE_AXIOM, RULE_DEFINE_TYPE_OP, RULE_FORALL_ELIM, RULE_TRUTH,
)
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


def _refl_thm(mut c: Constructor, mut w: ArcPointer[DagWriter], name: StaticString, type: UInt64) raises:
    # refl f, then thm with no hypotheses, as an article's `refl` and `thm` commands.
    var b = Budget(UInt64.MAX)
    var f = c.variable_term(c.variable(_name(w, name), type, b), b)
    var r = _commit(c, w, RULE_REFL, [f])
    var view = DagCheckView(w[].view())
    var thm = c.theorem(r, List[UInt64](), UInt64(view.proof_conclusion(UInt32(r))), b)
    _ = _commit(c, w, RULE_THM, [UInt64(thm[1]), UInt64(thm[0].index)])


def _definition_with_opacity(flag: UInt32) raises -> Optional[Refusal]:
    # A definition `k : bool := T` whose operand 3 (1 transparent, 0 opaque, K1.3) is `flag`, through the theory pass.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var bt = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var truth = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bt, b)
    var ops: List[UInt32] = [UInt32(_name(w, "k")), UInt32(bt), UInt32(truth), flag, 0]
    _ = c._declare(DECL_DEFINITION, ops, b)
    var view = w[].view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), s)
    return tv.stop


def test_definition_opacity_bound() raises:
    # A definition's operand 3 is 0 or 1, so termbank's transparent flag (set for any nonzero value) and the kernel's
    # transparency (operand 3 = 1) agree: 2 is refused (MISMATCH DECL_FORM, operand 3).
    assert_true(not _definition_with_opacity(1), "a transparent definition")
    assert_true(not _definition_with_opacity(0), "an opaque definition")
    var stop = _definition_with_opacity(2)
    assert_true(Bool(stop), "operand 3 of 2 stops the pass")
    var r = stop.value()
    assert_equal(UInt8(r.kind.code), UInt8(RefusalKind.MISMATCH.code), "refusal kind")
    assert_equal(r.detail, DETAIL_DECL_FORM, "refusal detail")
    assert_equal(r.operand, UInt32(3), "refusal operand: the opacity")


def run() raises:
    """Run the test's checks."""
    test_definition_opacity_bound()
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = c.type_variable(_name(w, "A"), b)
    var bt = c.type_variable(_name(w, "B"), b)
    var ct = c.type_variable(_name(w, "C"), b)
    _refl_thm(c, w, "f", _arrow(c, w, a, bt))
    _refl_thm(c, w, "g", _arrow(c, w, bt, a))
    _refl_thm(c, w, "h", _arrow(c, w, a, _arrow(c, w, bt, ct)))
    _refl_thm(c, w, "k", _arrow(c, w, ct, _arrow(c, w, bt, a)))
    # A type definition by a partially applied constant: P = rel zero, from the axiom ⊢ rel zero zero.
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var rel = c.constant_term(c.constant(_name(w, "rel"), b), _arrow(c, w, nat, _arrow(c, w, nat, bool_)), b)
    # ⊢ ∀x. rel x zero, then ∀E at zero: no row holds the partial spine rel zero before the type definition.
    var x = c.variable(_name(w, "x"), nat, b)
    var body = c.application(c.application(rel, c.variable_term(x, b), b), zero, b)
    var all_ = c.constant_term(c.constant(_name(w, "Data.Bool.!"), b), _arrow(c, w, _arrow(c, w, nat, bool_), bool_), b)
    var ax = c.axiom(List[UInt64](), c.application(all_, c.abstraction(x, body, b), b), b)
    var axr = _commit(c, w, RULE_AXIOM, [UInt64(ax.index), 0])
    var inst = UInt64(c.nd_row(RULE_FORALL_ELIM, [axr, zero], b))
    var td = c.define_type_operator(_name(w, "R"), _name(w, "absR"), _name(w, "repR"), List[UInt64](), inst, b)
    _ = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(td[0].index), 3])
    _ = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(td[0].index), 4])
    # A polymorphic type definition by λP:A → bool. True from ⊢ True: its witness is in key form, ∃P:?0 → bool. True,
    # and the definition keeps A (K2.6 up to the key renaming).
    var truth = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_, b)
    var pa = c.variable(_name(w, "P"), _arrow(c, w, a, bool_), b)
    var all_true = c.abstraction(pa, truth, b)
    var xa = c.variable(_name(w, "x"), a, b)
    var top_true = UInt64(c.nd_row(RULE_TRUTH, [UInt64(c.top)], b))
    var params: List[UInt64] = [_name(w, "A")]
    var sd = c.define_type_operator(_name(w, "S"), _name(w, "absS"), _name(w, "repS"), Span(params), top_true, b,
                                    predicate=all_true, argument=c.abstraction(xa, truth, b))
    var sv = DagCheckView(w[].view())
    assert_equal(sv.decl_operand(sd[0].index, 5), UInt32(all_true), "the definition keeps its declared predicate")
    assert_equal(sv.decl_operand(sd[0].index, 4), UInt32(a), "and its declared parameter")
    var set_witness = sv.decl_operand(sd[0].index, 6)
    assert_true(sv.node_child(sv.decl_operand(set_witness, 1), 1) != UInt32(all_true), "the witness states the keyed predicate")
    var sd3 = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(sd[0].index), 3])
    var sd4 = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(sd[0].index), 4])
    _provided(c, w, sd[0].index, 3, sd3)
    _provided(c, w, sd[0].index, 4, sd4)
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, "the theory pass accepts every theorem")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every produced row passes")
    assert_true(not verdict.stop, "nothing stops the chunk")
    # A witness for another statement is refused: λy:B. True with the witness of ∃P:?0 → bool. True; its key,
    # ∃y:?0. True, is not that statement.
    var yb = c.variable(_name(w, "y"), bt, b)
    var other: List[UInt32] = [UInt32(_name(w, "U")), UInt32(_name(w, "absU")), UInt32(_name(w, "repU")), 1, UInt32(bt),
                               UInt32(c.abstraction(yb, truth, b)), set_witness]
    _ = c._declare(DECL_TYPE_DEFINITION, other, b)
    var bad_view = w[].view()
    var bs = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var bad = check_theory(bad_view, bad_view.theory_mark(), bad_view.top(), Budget(UInt64.MAX), bs)
    assert_true(Bool(bad.stop), "the witness of another statement stops the pass")
    var r = bad.stop.value()
    assert_equal(UInt8(r.kind.code), UInt8(RefusalKind.MISMATCH.code), "refusal kind")
    assert_equal(r.detail, DETAIL_DECL_FORM, "refusal detail")
    assert_equal(r.operand, UInt32(6), "refusal operand: the witness")


def main() raises:
    run()
    print("construct keys: MULTI's keyed theorems and a type definition by rel zero are produced and checked")
