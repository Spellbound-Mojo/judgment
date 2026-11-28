"""Sorted type variables, frame sorts, instances and class relations through the construction engine (K2.8).

Definitions Y-9, Y-10, Y-10a and LC-7(5), Lemma Y-4c: the engine's
normalized sorts and frame sorts pass the checker, and the theory pass
refuses a non-normalized sort, a frame with wrong sorts, a second arity,
a wrong witness, non-coregular instances and a cyclic class relation.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import ProofId, ANSWER_MEMBER, DECL_PROVEN, DECL_TYPE_CONSTRUCTOR, T_DECL, CtxId, DSetId, DagBank, DagWriter, DeclId, HSetId, HeadId, NodeId, PoolId, TheoryId
from judgment_core.checker_base import Chunk, Refusal, RefusalKind, DETAIL_DECL_FORM, DETAIL_ILL_FORMED, DETAIL_SORTS, RULE_REFL, RULE_SUBST, RULE_OF_CLASS, RULE_DEFINE_SORTED_TYPE_OP, RULE_AXIOM, RULE_DEFINE_TYPE_OP, ENTRY_FIX, RULE_USE, DETAIL_ADMISSIBLE, RULE_EQ_REFL, RULE_CONVERT, RULE_UNCONSTRAIN, RULE_TRUTH, RULE_EXPORT
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker_terms import t_head
from judgment_core.checker_base import Ref
from judgment_core.checker import Constructor, DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker.sorts import ClassCache, _below_c
from checker_support import _commit, _name, _theory


def _bool(mut c: Constructor, mut w: ArcPointer[DagWriter]) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    return c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)


def _class(mut c: Constructor, mut w: ArcPointer[DagWriter], name: String, supers: List[UInt64]) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var true_t = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), _bool(c, w), b)
    return UInt64(c.declare_class(_name(w, name), supers, List[UInt64](), true_t, b).index)


def _of_class(mut c: Constructor, mut w: ArcPointer[DagWriter], name: String, tau: UInt64) raises -> UInt64:
    # of_class_c(TYPE[τ]) (Definition Y-8).
    var b = Budget(UInt64.MAX)
    var itself = c.type_application(c.type_operator(_name(w, "core.itself"), b), [tau], b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var pred = c.constant_term(c.constant(_name(w, String("class.", name)), b), c.type_application(arrow, [itself, _bool(c, w)], b), b)
    var type_t = c.constant_term(c.constant(_name(w, "core.TYPE"), b), itself, b)
    return c.application(pred, type_t, b)


def _instance(mut c: Constructor, mut w: ArcPointer[DagWriter], op: String, arg_classes: List[UInt64], cls: UInt64,
              cls_name: String, witness_class: String = "") raises -> UInt64:
    # κ :: (S) c for a unary κ, witnessed by an axiom stating of_class_c(TYPE[κ(α^S)]).
    var b = Budget(UInt64.MAX)
    var alpha = c.sorted_type_variable(_name(w, "a"), arg_classes, b)
    var tau = c.type_application(c.type_operator(_name(w, op), b), [alpha], b)
    var stmt = _of_class(c, w, witness_class if witness_class != "" else cls_name, tau)
    var ax = c.axiom(List[UInt64](), stmt, b)
    var sort = c.sort_node(arg_classes, b)
    return UInt64(c.declare_instance(c.type_operator(_name(w, op), b), [sort], cls, UInt64(ax.index), b).index)


def _relation(mut c: Constructor, mut w: ArcPointer[DagWriter], sub: UInt64, sub_name: String, sup: UInt64,
              sup_name: String) raises -> UInt64:
    # c ≤ d, witnessed by an axiom stating of_class_c(TYPE[a]) → of_class_d(TYPE[a]).
    var b = Budget(UInt64.MAX)
    var a = c.type_variable(_name(w, "a"), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bb = _bool(c, w)
    var imp = c.constant_term(c.constant(_name(w, "Data.Bool.==>"), b),
                              c.type_application(arrow, [bb, c.type_application(arrow, [bb, bb], b)], b), b)
    var stmt = c.application(c.application(imp, _of_class(c, w, sub_name, a), b), _of_class(c, w, sup_name, a), b)
    var ax = c.axiom(List[UInt64](), stmt, b)
    return UInt64(c.class_relation(sub, sup, UInt64(ax.index), b).index)


def test_sorted_variables_and_frames() raises:
    # sortedVarType keeps the minimal classes (B's superclass A goes); a local of type α^B gets a frame whose sorts
    # hold α^B (LC-7(5)); everything checks.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = _class(c, w, "A", List[UInt64]())
    var bc = _class(c, w, "B", [a])
    var unrelated = _class(c, w, "Other", List[UInt64]())
    var name = _name(w, "ordered")
    var first = c.sorted_type_variable(name, [a, unrelated, bc, unrelated], b)
    var reversed = c.sorted_type_variable(name, [bc, unrelated, a], b)
    assert_equal(first, reversed, "structural atom order is independent of input and declaration order")
    assert_equal(w[].view().node_arity(NodeId(UInt32(first))), 2)
    var alpha = c.sorted_type_variable(_name(w, "a"), [a, bc, a], b)
    var v = w[].view()
    assert_equal(v.node_arity(NodeId(UInt32(alpha))), 1, "one minimal class")
    var atom = v.child(NodeId(UInt32(alpha)), 0)
    assert_equal(v.head(v.node_head(atom)).decl, UInt32(bc), "the subclass B")
    var x = c.variable(_name(w, "x"), alpha, b)
    var xt = c.variable_term(x, b)
    assert_equal(w[].view().dset_count(w[].view().context(CtxId(c.top)).sorts), 1, "the fix frame holds α^B")
    _ = _commit(c, w, RULE_REFL, [xt])
    assert_true(not _theory(bank, w), "the theory pass accepts")
    var dv = w[].view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, dv.top()), Budget(UInt64.MAX), s)
    assert_equal(len(verdict.refused), 0, "every row passes")


def test_frame_sort_refusals() raises:
    # A fix frame of a sorted local stored without its sorts is refused (LC-7(5)); a type variable whose sort is not
    # normalized (A with its subclass B) is ill-formed (Definition Y-9).
    for k in range(2):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var a = _class(c, w, "A", List[UInt64]())
        var bc = _class(c, w, "B", [a])
        var alpha: UInt64
        var sorts: UInt32
        if k == 0:
            alpha = c.sorted_type_variable(_name(w, "a"), [bc], b)
            sorts = c.no_sorts
        else:
            var view = DagCheckView(w[].view())
            var atoms = List[NodeId]()
            atoms.append(w[].intern_node(HeadId(view.decl_head(UInt32(a))), 0, Span(List[NodeId]()), b))
            atoms.append(w[].intern_node(HeadId(view.decl_head(UInt32(bc))), 0, Span(List[NodeId]()), b))
            alpha = UInt64(w[].intern_node(HeadId(c.core.tvar), _name(w, "a"), Span(atoms), b).index)
            sorts = w[].intern_dset(Span([(UInt64(6) << 32) | alpha]), b).index
        _ = w[].fix(CtxId(c.top), NodeId(UInt32(alpha)), PoolId(UInt32(_name(w, "x"))), DSetId(sorts))
        assert_true(not _theory(bank, w), "the theory pass accepts")
        var dv = w[].view()
        var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, dv.top()), Budget(UInt64.MAX), s)
        assert_equal(len(verdict.refused), 1, "the frame is refused")
        var r = verdict.refused[0]
        assert_equal(r.detail, DETAIL_SORTS if k == 0 else DETAIL_ILL_FORMED, "refusal detail")


def test_instances() raises:
    # list :: (A) C1 and list :: (B) C2 pass apart; with C1, C2 below a common T and A, B incomparable, the second
    # is not coregular (Lemma Y-4c); a second arity at C1, and a witness for the wrong class, are refused.
    for k in range(4):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var a = _class(c, w, "A", List[UInt64]())
        var bc = _class(c, w, "B", List[UInt64]())
        var t = _class(c, w, "T", List[UInt64]())
        var c1 = _class(c, w, "C1", [t] if k == 1 else List[UInt64]())
        var c2 = _class(c, w, "C2", [t] if k == 1 else List[UInt64]())
        _ = _instance(c, w, "list", [a], c1, "C1")
        if k == 2:
            _ = _instance(c, w, "list", [bc], c1, "C1")
        elif k == 3:
            _ = _instance(c, w, "list", [bc], c2, "C2", "C1")
        else:
            _ = _instance(c, w, "list", [bc], c2, "C2")
        var stop = _theory(bank, w)
        if k == 0:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "unrelated arities pass")
            continue
        assert_true(Bool(stop), "refused")
        var r = stop.value()
        var kinds: List[UInt8] = [0, UInt8(RefusalKind.SIDE_CONDITION.code), UInt8(RefusalKind.SIDE_CONDITION.code), UInt8(RefusalKind.MISMATCH.code)]
        var operands: List[UInt32] = [0, 0, 3, 4]
        assert_equal(UInt8(r.kind.code), kinds[k], "refusal kind")
        assert_equal(r.detail, DETAIL_DECL_FORM, "refusal detail")
        assert_equal(r.operand, operands[k], "refusal operand")


def test_class_relations() raises:
    # A ≤ B passes; then B ≤ A, or A ≤ A, is a cycle (Definition Y-10a); with list :: (A) C1 and list :: (B) C2, the
    # relation C1 ≤ C2 makes C2 a shared target with incomparable domains (Lemma Y-4c, Y-4e).
    for k in range(4):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var a = _class(c, w, "A", List[UInt64]())
        var bc = _class(c, w, "B", List[UInt64]())
        var c1 = _class(c, w, "C1", List[UInt64]())
        var c2 = _class(c, w, "C2", List[UInt64]())
        if k < 3:
            _ = _relation(c, w, a, "A", bc, "B")
        if k == 1:
            _ = _relation(c, w, bc, "B", a, "A")
        elif k == 2:
            _ = _relation(c, w, a, "A", a, "A")
        elif k == 3:
            _ = _instance(c, w, "list", [a], c1, "C1")
            _ = _instance(c, w, "list", [bc], c2, "C2")
            _ = _relation(c, w, c1, "C1", c2, "C2")
        var stop = _theory(bank, w)
        if k == 0:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "an acyclic relation passes")
            continue
        assert_true(Bool(stop), "refused")
        var r = stop.value()
        assert_equal(UInt8(r.kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "refusal kind")
        assert_equal(r.detail, DETAIL_DECL_FORM, "refusal detail")
        assert_equal(r.operand, UInt32(1) if k < 3 else UInt32(0), "refusal operand")


def _instance0(mut c: Constructor, mut w: ArcPointer[DagWriter], op: String, cls: UInt64, cls_name: String) raises -> UInt64:
    # A nullary κ :: c, witnessed by an axiom stating of_class_c(TYPE[κ]).
    var b = Budget(UInt64.MAX)
    var tau = c.type_application(c.type_operator(_name(w, op), b), List[UInt64](), b)
    var ax = c.axiom(List[UInt64](), _of_class(c, w, cls_name, tau), b)
    return UInt64(c.declare_instance(c.type_operator(_name(w, op), b), List[UInt64](), cls, UInt64(ax.index), b).index)


def test_of_class() raises:
    # ofClass by one descent (Definition Y-9): nat :: C and list :: (C) C give list(nat) : {C}; its row checks. bool
    # has no arity at C: refused.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var cls = _class(c, w, "C", List[UInt64]())
    _ = _instance0(c, w, "nat", cls, "C")
    _ = _instance(c, w, "list", [cls], cls, "C")
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var list_nat = c.type_application(c.type_operator(_name(w, "list"), b), [nat], b)
    _ = _commit(c, w, RULE_OF_CLASS, [list_nat, cls])
    var refused = False
    try:
        _ = c.conclusion(RULE_OF_CLASS, [_bool(c, w), cls], b)
    except:
        refused = True
    assert_true(refused, "bool is not of class C")
    if _theory(bank, w):
        assert_true(False, "the theory pass accepts")
    var dv = w[].view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var cv = bank.check_view()
    var verdict = check_dag_chunk(DagCheckView(cv), Chunk(0, dv.top()), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every row passes")
    # The membership was computed and logged (the producer interned its set); published, a second check reads it and
    # charges the same (Definition LC-18).
    var logged = 0
    for a in verdict.answers:
        if a.kind == ANSWER_MEMBER and a.flags == 1:
            logged += 1
    assert_true(logged > 0, "the membership answer is logged")
    var steps = verdict.steps
    _ = bank.submit(rows_verdict(cv, verdict))
    var again = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var second = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, dv.top()), Budget(UInt64.MAX), again)
    assert_equal(len(second.refused), 0, "every row passes again")
    assert_equal(second.steps, steps, "a read answer charges what its computation did")


def test_proven_sort_hypotheses() raises:
    # A Proven removes the sort hypotheses its parent witnesses and refuses any other (Definition Y-13): a proof row
    # carrying the sort {C} is accepted once nat :: C is declared, refused before.
    for k in range(2):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var cls = _class(c, w, "C", List[UInt64]())
        if k == 1:
            _ = _instance0(c, w, "nat", cls, "C")
        var true_t = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), _bool(c, w), b)
        var p = UInt32(_commit(c, w, RULE_REFL, [true_t]))
        var sort_c = c.sort_node([cls], b)
        var v = DagCheckView(w[].view())
        var items = List[UInt64]()
        var deps = v.proof_deps(p)
        for i in range(Int(v.dset_count(deps))):
            items.append(v.dset_item(deps, UInt32(i)))
        items.append((UInt64(2) << 32) | sort_c)
        sort(items)
        var d2 = w[].intern_dset(Span(items), b)
        var q = w[].intern_proof(RULE_REFL, Span([UInt32(true_t)]), NodeId(v.proof_conclusion(p)), HSetId(v.proof_hyps(p)), d2,
                                 CtxId(v.proof_context(p)), TheoryId(v.proof_signature(p)), TheoryId(v.proof_home(p)), b)
        _ = c._declare(DECL_PROVEN, [UInt32(_name(w, "thm")), v.proof_conclusion(p), 0, q.index], b)
        var stop = _theory(bank, w)
        if k == 1:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "a witnessed sort hypothesis is removed")
        else:
            assert_true(Bool(stop), "an unwitnessed sort hypothesis is refused")
            assert_equal(UInt8(stop.value().kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "refusal kind")
            assert_equal(stop.value().detail, DETAIL_SORTS, "refusal detail")


def test_core_names() raises:
    # The core's types and constants resolve under their own names (`core.Prop`, `core.eq`, ...), as the old reader
    # resolves them: a class predicate at itself(τ) → core.Prop is accepted.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var prop = c.type_application(c.type_operator(_name(w, "core.Prop"), b), List[UInt64](), b)
    assert_equal(prop, UInt64(c.core.prop), "core.Prop is the core's Prop")
    assert_equal(c.constant(_name(w, "core.eq"), b), UInt64(c.core.eq), "core.eq is the core's equality")
    _ = _class(c, w, "C", List[UInt64]())
    var a = c.type_variable(_name(w, "a"), b)
    var itself = c.type_application(c.type_operator(_name(w, "core.itself"), b), [a], b)
    var arrow = c.type_operator(_name(w, "->"), b)
    _ = c.constant_term(c.constant(_name(w, "class.C"), b), c.type_application(arrow, [itself, prop], b), b)


def test_declare_unpublished() raises:
    # A declaration is not published before the heads its caller registers next: `_declare` reads the frames' sorts
    # and the heads' names (`_pool_text`) from a view it publishes before writing it, never through `DagWriter.view`,
    # which publishes. Published early, a checker thread's theory pass saw a type definition without its heads and
    # refused it (the typedef-derived flake). Deterministic: right after `_declare` and a head name, under a frame of
    # a sorted local, the bank's published view does not hold the declaration.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var cls = _class(c, w, "C", List[UInt64]())
    _ = c.variable(_name(w, "x"), c.sorted_type_variable(_name(w, "a"), [cls], b), b)
    var k = _name(w, "k")
    var d = c._declare(DECL_TYPE_CONSTRUCTOR, [UInt32(k), 0], b)
    # The caller's head name, built after `_declare`, is read without publishing either.
    _ = c._head_name("type:", k)
    var published = bank.check_view()
    assert_equal(published.counts_at(published.top())[T_DECL], d.index, "the declaration is not published yet")


def test_sorted_type_definition() raises:
    # defineSortedTypeOp (K2.6, ST6.5 version 4): T(α^C) from ⊢ P arb with P = λx:α^C. x = x, its parameter the sorted
    # α^C; the facts are rows 0x15, and everything checks. An unsorted parameter `a` is not P's α^C: refused.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var cls = _class(c, w, "C", List[UInt64]())
    var alpha = c.sorted_type_variable(_name(w, "a"), [cls], b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bb = _bool(c, w)
    var eq_a = c.constant_term(c.constant(_name(w, "="), b),
                               c.type_application(arrow, [alpha, c.type_application(arrow, [alpha, bb], b)], b), b)
    var arb = c.constant_term(c.constant(_name(w, "arb"), b), alpha, b)
    var x = c.variable(_name(w, "x"), alpha, b)
    var xt = c.variable_term(x, b)
    var pred = c.abstraction(x, c.application(c.application(eq_a, xt, b), xt, b), b)
    _ = c.application(pred, arb, b)
    var refl = _commit(c, w, RULE_REFL, [arb])
    var refused = False
    try:
        _ = c.define_type_operator(_name(w, "U"), _name(w, "absU"), _name(w, "repU"), [c.type_variable(_name(w, "a"), b)],
                                   refl, b, sorted=True)
    except:
        refused = True
    assert_true(refused, "an unsorted parameter is not the predicate's sorted variable")
    var td = c.define_type_operator(_name(w, "T"), _name(w, "absT"), _name(w, "repT"), [alpha], refl, b, sorted=True)
    _ = _commit(c, w, RULE_DEFINE_SORTED_TYPE_OP, [UInt64(td[0].index), 3])
    _ = _commit(c, w, RULE_DEFINE_SORTED_TYPE_OP, [UInt64(td[0].index), 4])
    var stop = _theory(bank, w)
    if stop:
        print("stopped", stop.value())
    assert_true(not stop, "the theory pass accepts")
    var dv = w[].view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, dv.top()), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every row passes")


def test_use_instantiates() raises:
    # use(Γ, d, τ̄, t̄) at type arguments (Definition Y-11, K2.9): an axiom arb = arb over a sorted α^C used at nat, which
    # nat :: C admits (its instance joins the dependencies), and refused at bool, which has no arity at C; an axiom over
    # an unsorted b used at the function type nat → nat, read in its parent's signature and lifted. Every row checks.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var cls = _class(c, w, "C", List[UInt64]())
    var nat_inst = _instance0(c, w, "nat", cls, "C")
    var arrow = c.type_operator(_name(w, "->"), b)
    var bb = _bool(c, w)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var alpha = c.sorted_type_variable(_name(w, "a"), [cls], b)
    var eq_a = c.constant_term(c.constant(_name(w, "="), b),
                               c.type_application(arrow, [alpha, c.type_application(arrow, [alpha, bb], b)], b), b)
    var arb = c.constant_term(c.constant(_name(w, "arb"), b), alpha, b)
    var ax = c.axiom(List[UInt64](), c.application(c.application(eq_a, arb, b), arb, b), b)
    var used = c.nd_row(RULE_USE, [UInt64(c.top), UInt64(ax.index), 1, nat, 0], b)
    var dv = DagCheckView(w[].view())
    var found = False
    var deps = dv.proof_deps(used)
    for i in range(Int(dv.dset_count(deps))):
        if dv.dset_item(deps, UInt32(i)) == ((UInt64(1) << 32) | nat_inst):
            found = True
    assert_true(found, "the instance nat :: C is among the dependencies")
    var refused = False
    try:
        _ = c.nd_row(RULE_USE, [UInt64(c.top), UInt64(ax.index), 1, bb, 0], b)
    except e:
        refused = True
    assert_true(refused, "bool has no arity at C")
    var beta = c.type_variable(_name(w, "b"), b)
    var eq_b = c.constant_term(c.constant(_name(w, "="), b),
                               c.type_application(arrow, [beta, c.type_application(arrow, [beta, bb], b)], b), b)
    var arb_b = c.constant_term(c.constant(_name(w, "arb"), b), beta, b)
    var ax_b = c.axiom(List[UInt64](), c.application(c.application(eq_b, arb_b, b), arb_b, b), b)
    var nn = c.type_application(arrow, [nat, nat], b)
    _ = c.nd_row(RULE_USE, [UInt64(c.top), UInt64(ax_b.index), 1, nn, 0], b)
    # A definition's equation at a function type (K2.9), by the route convert's unfolding takes (G10): use of the
    # transparent core.exists at nat → nat concludes ∃[nat → nat] = body, and convert from eq_refl(∃[nat → nat])
    # with core.exists unfolded reaches exactly that conclusion.
    var ex_head = c.constant(_name(w, "core.exists"), b)
    var dv0 = DagCheckView(w[].view())
    var ex_d = dv0.head_decl(UInt32(ex_head))
    var ex_use = c.nd_row(RULE_USE, [UInt64(c.top), UInt64(ex_d), 1, nn, 0], b)
    var pred_nn = c.type_application(arrow, [nn, bb], b)
    var ex_nn = c.constant_term(ex_head, c.type_application(arrow, [pred_nn, bb], b), b)
    var refl_ex = c.nd_row(RULE_EQ_REFL, [UInt64(c.top), ex_nn], b)
    var dv1 = DagCheckView(w[].view())
    _ = c.nd_row(RULE_CONVERT, [UInt64(refl_ex), UInt64(dv1.proof_conclusion(ex_use)), 1, UInt64(ex_d)], b)
    # An opaque polymorphic definition first[b] := λx:b. x at nat → nat by the same route.
    var xb = c.variable(_name(w, "xb"), beta, b)
    var first = c.define_constant(_name(w, "first"), c.abstraction(xb, c.variable_term(xb, b), b), b)
    _ = c.nd_row(RULE_USE, [UInt64(c.top), UInt64(first.index), 1, nn, 0], b)
    # α^C at a sorted β^D with D ≤ C: the membership follows the class relation (Definition Y-11).
    var cls_d = _class(c, w, "D", List[UInt64]())
    _ = _relation(c, w, cls_d, "D", cls, "C")
    var beta_d = c.sorted_type_variable(_name(w, "b"), [cls_d], b)
    _ = c.nd_row(RULE_USE, [UInt64(c.top), UInt64(ax.index), 1, beta_d, 0], b)
    var stop = _theory(bank, w)
    if stop:
        print("stopped", stop.value())
    assert_true(not stop, "the theory pass accepts")
    var top = w[].view().top()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every row passes")


def test_unconstrain() raises:
    # unconstrain(p, α^C) (Definition Y-14): ⊢ arb = arb over α^C, by use at α^C itself, gives of_class_C(TYPE[a]) → arb[a] = arb[a]; refused
    # for a variable of p's frame chain and for an unsorted variable. Every committed row checks.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var cls = _class(c, w, "C", List[UInt64]())
    var arrow = c.type_operator(_name(w, "->"), b)
    var bb = _bool(c, w)
    var alpha = c.sorted_type_variable(_name(w, "a"), [cls], b)
    var eq_a = c.constant_term(c.constant(_name(w, "="), b),
                               c.type_application(arrow, [alpha, c.type_application(arrow, [alpha, bb], b)], b), b)
    var arb = c.constant_term(c.constant(_name(w, "arb"), b), alpha, b)
    var ax = c.axiom(List[UInt64](), c.application(c.application(eq_a, arb, b), arb, b), b)
    var row = UInt64(c.nd_row(RULE_USE, [UInt64(c.top), UInt64(ax.index), 1, alpha, 0], b))
    var un = c.nd_row(RULE_UNCONSTRAIN, [row, alpha], b)
    var dv = DagCheckView(w[].view())
    var concl = Ref(dv.proof_conclusion(un))
    var s0 = Scratch(ScratchLimits(1 << 16, 1 << 28))
    assert_equal(t_head(dv, s0, concl), dv.core().imp, "a class premise")
    var refused = False
    try:
        _ = c.nd_row(RULE_UNCONSTRAIN, [row, c.type_variable(_name(w, "a"), b)], b)
    except:
        refused = True
    assert_true(refused, "an unsorted variable")
    var xf = c.nd_fix(c.top, _name(w, "x"), alpha, b)
    var refl_x = c.nd_row(RULE_EQ_REFL, [UInt64(xf[1]), c.variable_term(UInt64(xf[0]), b)], b)
    refused = False
    try:
        _ = c.nd_row(RULE_UNCONSTRAIN, [UInt64(refl_x), alpha], b)
    except:
        refused = True
    assert_true(refused, "a variable of the frame chain")
    var stop = _theory(bank, w)
    if stop:
        print("stopped", stop.value())
    assert_true(not stop, "the theory pass accepts")
    var top = w[].view().top()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every row passes")


def test_export_loses_frame_variable() raises:
    # A premise's frame is part of its judgment (Definition LC-7(5)): ⊤ under x : α^C, exported to the base frame
    # without x (unused, so not generalized), loses α^C, whose sort {C} joins the export's sort hypotheses
    # (Definition Y-13, LC-10). Every committed row checks.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var cls = _class(c, w, "C", List[UInt64]())
    var alpha = c.sorted_type_variable(_name(w, "a"), [cls], b)
    var base = c.top
    var xf = c.nd_fix(base, _name(w, "x"), alpha, b)
    var truth = c.nd_row(RULE_TRUTH, [UInt64(xf[1])], b)
    var out = c.nd_row(RULE_EXPORT, [UInt64(truth), UInt64(base)], b)
    var v = w[].view()
    var deps = v.proof(ProofId(UInt32(out))).deps
    var sorts = 0
    for i in range(v.dset_count(deps)):
        if (v.dset_item(deps, i) >> 32) == 2:
            sorts += 1
    assert_equal(sorts, 1, "the lost frame variable's sort is a sort hypothesis of the export")
    var stop = _theory(bank, w)
    assert_true(not stop, "the theory pass accepts")
    var top = w[].view().top()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every row passes")


def test_typedef_instance() raises:
    # An instance on a type-defined type (Definition Y-10: κ from a type definition, part 0, its arity the parameter
    # count), then membership of a type built from it: Z :: C, list :: (C) C, ofClass list(Z) C.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var isz = c.constant_term(c.constant(_name(w, "isz"), b), c.type_application(arrow, [nat, _bool(c, w)], b), b)
    var ax = c.axiom(List[UInt64](), c.application(isz, zero, b), b)
    var axr = _commit(c, w, RULE_AXIOM, [UInt64(ax.index), 0])
    var tz = c.define_type_operator(_name(w, "Z"), _name(w, "absZ"), _name(w, "repZ"), List[UInt64](), axr, b)
    _ = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(tz[0].index), 3])
    _ = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(tz[0].index), 4])
    var cls = _class(c, w, "C", List[UInt64]())
    _ = _instance0(c, w, "Z", cls, "C")
    _ = _instance(c, w, "list", [cls], cls, "C")
    var z = c.type_application(c.type_operator(_name(w, "Z"), b), List[UInt64](), b)
    var list_z = c.type_application(c.type_operator(_name(w, "list"), b), [z], b)
    _ = _commit(c, w, RULE_OF_CLASS, [list_z, cls])
    var stop = _theory(bank, w)
    if stop:
        print("stopped", stop.value())
    assert_true(not stop, "the theory pass accepts an instance on a type-defined type")
    var dv = w[].view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, dv.top()), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every row passes")


def test_merge_one_arity() raises:
    # Two branches over one theory each declare list :: (A) c; their merge is a theory row the pass checks (Lemma
    # Y-4f). With c1 and c2 distinct the join passes; with the same class it holds two arities of (list, c1), which
    # K2.8 forbids in the join too.
    for k in range(2):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var a = _class(c, w, "A", List[UInt64]())
        var c1 = _class(c, w, "C1", List[UInt64]())
        var c2 = _class(c, w, "C2", List[UInt64]())
        # list's first application declares it: before the branches, so both see it.
        _ = c.type_application(c.type_operator(_name(w, "list"), b), [c.type_variable(_name(w, "a"), b)], b)
        c.close_segment()
        var root = c.theory
        var vec = c.base.copy()
        var top = c.top
        var anchor = c.anchor
        _ = _instance(c, w, "list", [a], c1, "C1")
        var first = c.segment
        var first_count = c.count
        c.segment = UInt32(0xFFFF_FFFF)  # NONE: the next declaration opens a segment over `root`
        c.count = 0
        c.theory = root
        c.top = top
        c.anchor = anchor
        # A second chain: the first's axiom of the same witness statement is invisible here, so nothing reuses it.
        c.axioms.d = Dict[Int, Int]()
        if k == 0:
            _ = _instance(c, w, "list", [a], c2, "C2")
        else:
            _ = _instance(c, w, "list", [a], c1, "C1")
        vec.append(first)
        vec.append(first_count)
        vec.append(c.segment)
        vec.append(c.count)
        _ = w[].intern_theory(Span(vec), 1, TheoryId.none(), b)
        var stop = _theory(bank, w)
        if k == 0:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "a merge of distinct arities passes")
            continue
        assert_true(Bool(stop), "a merge with two arities of (list, C1) is refused")
        var r = stop.value()
        assert_equal(UInt8(r.kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "refusal kind")
        assert_equal(r.detail, DETAIL_DECL_FORM, "refusal detail")
        assert_equal(r.row, w[].view().top() - 1, "at the merge, the last row")
        assert_equal(r.operand, UInt32(0xFFFF_FFFF), "the join names no operand")


def test_diamond_ladder() raises:
    # n stacked diamonds L(i) ≤ A(i), B(i) ≤ L(i-1) give 2^n superclass paths from L(n) to L(0), and relations
    # A(i) ≤ B(i) on two of the diamonds double them twice more. Lemma Y-4c's items depend only on (target, relations
    # on the paths), so the pass walks each such state once: list :: (X) L(n) against list :: (Y) P, and then each
    # relation against both, are decided within a budget polynomial in n, where every pair of paths would be ~4^n.
    var n = 24
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var x = _class(c, w, "X", List[UInt64]())
    var y = _class(c, w, "Y", List[UInt64]())
    var low = _class(c, w, "L0", List[UInt64]())
    var top = low
    var a_classes = List[UInt64]()
    var b_classes = List[UInt64]()
    for i in range(1, n + 1):
        var ai = _class(c, w, String("A", i), [low])
        var bi = _class(c, w, String("B", i), [low])
        a_classes.append(ai)
        b_classes.append(bi)
        low = _class(c, w, String("L", i), [ai, bi])
    var p = _class(c, w, "P", [top])
    # The weak arity at the top makes every shared target's item hold; the other two have incomparable domains.
    _ = _instance(c, w, "list", List[UInt64](), top, "L0")
    _ = _instance(c, w, "list", [x], low, String("L", n))
    _ = _instance(c, w, "list", [y], p, "P")
    for i in [3, 7]:
        _ = _relation(c, w, a_classes[i - 1], String("A", i), b_classes[i - 1], String("B", i))
    var dv = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
    if tv.stop:
        print("stopped", tv.stop.value())
    assert_true(not tv.stop, "the ladder's instances and relations pass")
    print("diamond ladder: n =", n, "theory pass steps", tv.steps)
    # Measured 16,397 here; every pair of paths took 36,355 at n = 8 and 494,773 at n = 12, about 1e9 at n = 24.
    assert_true(tv.steps < 200_000, "bounded: each (class, relations) state walked once per check")


def test_relation_diamond_ladder() raises:
    # n stacked diamonds made of class relations alone, L(i) ≤ A(i), B(i) ≤ L(i-1), declared after list :: (X) L(n)
    # and list :: (Y) P with P below L(0), and list :: (Z) Q after them: 2^n relation sets from L(n) to L(0), but in
    # one chain of declarations the supports they give are nested, so each class keeps a few states and every
    # relation's check and the last instance's are bounded (holding is monotone in the support).
    var n = 16
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var x = _class(c, w, "X", List[UInt64]())
    var y = _class(c, w, "Y", List[UInt64]())
    var z = _class(c, w, "Z", List[UInt64]())
    var levels = List[UInt64]()
    var a_classes = List[UInt64]()
    var b_classes = List[UInt64]()
    levels.append(_class(c, w, "L0", List[UInt64]()))
    for i in range(1, n + 1):
        a_classes.append(_class(c, w, String("A", i), List[UInt64]()))
        b_classes.append(_class(c, w, String("B", i), List[UInt64]()))
        levels.append(_class(c, w, String("L", i), List[UInt64]()))
    var p = _class(c, w, "P", [levels[0]])
    var q = _class(c, w, "Q", [levels[0]])
    _ = _instance(c, w, "list", List[UInt64](), levels[0], "L0")
    _ = _instance(c, w, "list", [x], levels[n], String("L", n))
    _ = _instance(c, w, "list", [y], p, "P")
    for i in range(1, n + 1):
        var li = String("L", i)
        var lo = String("L", i - 1)
        _ = _relation(c, w, a_classes[i - 1], String("A", i), levels[i - 1], lo)
        _ = _relation(c, w, b_classes[i - 1], String("B", i), levels[i - 1], lo)
        _ = _relation(c, w, levels[i], li, a_classes[i - 1], String("A", i))
        _ = _relation(c, w, levels[i], li, b_classes[i - 1], String("B", i))
    _ = _instance(c, w, "list", [z], q, "Q")
    var dv = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
    if tv.stop:
        print("stopped", tv.stop.value())
    assert_true(not tv.stop, "the relation ladder's relations and instances pass")
    print("relation diamond ladder: n =", n, "theory pass steps", tv.steps)
    assert_true(tv.steps < 50_000_000, "bounded: states per class bounded by the chain's relations")


def _branch_merge_bank(n: Int, mut bank: DagBank, mut w: ArcPointer[DagWriter], failing: Bool) raises:
    # A shared base, two branches over it, and their merge, as test_merge_one_arity builds them. With `failing`
    # false: the base holds L(0..n), A(i), B(i), P ≤ L0 and list :: () L0, list :: (X) L(n), list :: (Y) P; the first
    # branch declares the relations through the A(i), L(i) ≤ A(i) ≤ L(i-1), and the second those through the B(i).
    # Each branch is one chain, but in the merge the 2^n paths from L(n) to L(0) mix both branches' relations. With
    # `failing` true: the base holds list :: (X) C and list :: (Y) D with X, Y incomparable, and the branches declare
    # C ≤ T and D ≤ T: T is a shared target only in the merge, and nothing there is weaker than both (Lemma Y-4f).
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var x = _class(c, w, "X", List[UInt64]())
    var y = _class(c, w, "Y", List[UInt64]())
    var levels = List[UInt64]()
    var a_classes = List[UInt64]()
    var b_classes = List[UInt64]()
    var cc: UInt64 = 0
    var dd: UInt64 = 0
    var tt: UInt64 = 0
    if failing:
        cc = _class(c, w, "C", List[UInt64]())
        dd = _class(c, w, "D", List[UInt64]())
        tt = _class(c, w, "T", List[UInt64]())
        _ = _instance(c, w, "list", [x], cc, "C")
        _ = _instance(c, w, "list", [y], dd, "D")
    else:
        levels.append(_class(c, w, "L0", List[UInt64]()))
        for i in range(1, n + 1):
            a_classes.append(_class(c, w, String("A", i), List[UInt64]()))
            b_classes.append(_class(c, w, String("B", i), List[UInt64]()))
            levels.append(_class(c, w, String("L", i), List[UInt64]()))
        var p = _class(c, w, "P", [levels[0]])
        _ = _instance(c, w, "list", List[UInt64](), levels[0], "L0")
        _ = _instance(c, w, "list", [x], levels[n], String("L", n))
        _ = _instance(c, w, "list", [y], p, "P")
    c.close_segment()
    var root = c.theory
    var vec = c.base.copy()
    var top = c.top
    var anchor = c.anchor
    for side in range(2):
        if side == 1:
            c.segment = UInt32(0xFFFF_FFFF)  # NONE: the next declaration opens a segment over `root`
            c.count = 0
            c.theory = root
            c.top = top
            c.anchor = anchor
            c.axioms.d = Dict[Int, Int]()
        if failing:
            if side == 0:
                _ = _relation(c, w, cc, "C", tt, "T")
            else:
                _ = _relation(c, w, dd, "D", tt, "T")
        else:
            var mids = a_classes.copy() if side == 0 else b_classes.copy()
            var tag = "A" if side == 0 else "B"
            for i in range(1, n + 1):
                _ = _relation(c, w, mids[i - 1], String(tag, i), levels[i - 1], String("L", i - 1))
                _ = _relation(c, w, levels[i], String("L", i), mids[i - 1], String(tag, i))
        vec.append(c.segment)
        vec.append(c.count)
    _ = w[].intern_theory(Span(vec), 1, TheoryId.none(), b)


def test_merge_relation_ladder() raises:
    # Two branches' relation diamonds meet only in the merge: 2^n relation sets per class there. The merge keys its
    # walk by support, the join of the H(e), whose per-segment maxima form an antichain of at most n + 1 vectors per
    # class, so the merge's check grows polynomially in n.
    var steps = List[UInt64]()
    for n in [6, 12]:
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        _branch_merge_bank(n, bank, w, False)
        var dv = w[].view()
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
        if tv.stop:
            print("stopped", tv.stop.value())
        assert_true(not tv.stop, "the merged ladders pass")
        print("merge relation ladder: n =", n, "theory pass steps", tv.steps)
        steps.append(tv.steps)
    # Measured 20,729 and 69,120 steps. Keyed by relation sets, the same merges took 167,317 and 1,018,647,955.
    assert_true(steps[1] < steps[0] * 8 and steps[1] < 1_000_000, "polynomial in n: not 2^n")


def test_merge_cross_item_refused() raises:
    # A shared target that only the merge creates, with no candidate weaker than both: refused at the merge.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _branch_merge_bank(0, bank, w, True)
    var stop = _theory(bank, w)
    assert_true(Bool(stop), "the cross item fails")
    var r = stop.value()
    assert_equal(UInt8(r.kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "refusal kind")
    assert_equal(r.detail, DETAIL_DECL_FORM, "refusal detail")
    assert_equal(r.row, w[].view().top() - 1, "at the merge, the last row")


def _sort_items(v: DagCheckView, p: UInt32) raises -> Int:
    # The sort hypotheses (tag-2 items) of a row's dependencies.
    var n = 0
    var deps = v.proof_deps(p)
    for i in range(Int(v.dset_count(deps))):
        if v.dset_item(deps, UInt32(i)) >> 32 == 2:
            n += 1
    return n


def test_inst_absent_variable() raises:
    # Definition Q-8: θ(α)'s type variables enter In only for α ∈ dom θ ∩ TV(s₁). θ = {α ↦ list(γ^G)}, G without
    # instances so {G} is unwitnessed: with α absent from ⊢ T = T nothing is instantiated and no sort is recorded;
    # with α present, as the type of the local x of ⊢ x = x mapped to y : list(γ^G), γ stays in the conclusion.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var g = _class(c, w, "G", List[UInt64]())
    var alpha = c.type_variable(_name(w, "a"), b)
    var gamma = c.sorted_type_variable(_name(w, "g"), [g], b)
    var lg = c.type_application(c.type_operator(_name(w, "list"), b), [gamma], b)
    var true_t = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), _bool(c, w), b)
    var p_true = _commit(c, w, RULE_REFL, [true_t])
    var absent = UInt32(_commit(c, w, RULE_SUBST, [p_true, 1, alpha, lg, 0]))
    var x = c.variable(_name(w, "x"), alpha, b)
    var p_x = _commit(c, w, RULE_REFL, [c.variable_term(x, b)])
    var y = c.variable(_name(w, "y"), lg, b)
    var present = UInt32(_commit(c, w, RULE_SUBST, [p_x, 1, alpha, lg, 1, x, c.variable_term(y, b)]))
    var v = DagCheckView(w[].view())
    assert_equal(_sort_items(v, absent), 0, "a variable θ moves but s₁ lacks loses nothing")
    assert_equal(_sort_items(v, present), 0, "γ stays in the conclusion")
    assert_true(not _theory(bank, w), "the theory pass accepts")
    var dv = w[].view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, dv.top()), Budget(UInt64.MAX), s)
    if len(verdict.refused) > 0:
        print("refused", verdict.refused[0])
    assert_equal(len(verdict.refused), 0, "every row passes in check mode")


def test_relation_pair_loop_charges() raises:
    # A chain D_0 <= ... <= D_40 of relations, 80 instances list :: () E_j with E_j <= D_0, then 10 unrelated relations
    # X_i <= Y_i: no instance class reaches X_i, so each of their checks asks c <= X_i of every instance class. The
    # theory pass's class cache must charge the same graph-derived weight on a cold and a repeated question.
    var m = 40
    var n = 80
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var ds = List[UInt64]()
    for i in range(m + 1):
        ds.append(_class(c, w, String("D", i), List[UInt64]()))
    for i in range(m):
        _ = _relation(c, w, ds[i], String("D", i), ds[i + 1], String("D", i + 1))
    var es = List[UInt64]()
    for j in range(n):
        es.append(_class(c, w, String("E", j), List[UInt64]()))
        _ = _relation(c, w, es[j], String("E", j), ds[0], "D0")
    for j in range(n):
        _ = _instance(c, w, "list", List[UInt64](), es[j], String("E", j))
    var xs = List[UInt64]()
    for i in range(10):
        var x = _class(c, w, String("X", i), List[UInt64]())
        xs.append(x)
        var y = _class(c, w, String("Y", i), List[UInt64]())
        _ = _relation(c, w, x, String("X", i), y, String("Y", i))
    var dv = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
    if tv.stop:
        print("stopped", tv.stop.value())
    assert_true(not tv.stop, "the relations and instances pass")
    var v = DagCheckView(dv)
    var theory = v.ctx_theory(c.top)
    var segments = UInt64(v.theory_count(theory))
    var cache = ClassCache()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    for e in es:
        for positive in range(2):
            var target = UInt32(ds[0] if positive else xs[0])
            # A negative search visits E_j and D_0..D_m: m+2 vertex charges,
            # m+2 relation-list probes and m+1 returned edges, each visible in
            # the theory's S-entry vector. A positive E_j <= D_0 stops after
            # one vertex, one list probe and one edge: 3+S units.
            var expected = 3 + segments if positive else UInt64(3 * m + 5) + UInt64(m + 1) * segments
            for _ in range(2):
                s.steps = expected
                assert_equal(_below_c(v, s, UInt64(theory), UInt32(e), target, cache), positive != 0)
                assert_equal(s.steps, UInt64(0), "cold and cached answers consume the exact graph-derived allowance")


def test_subst_same_name_sorts() raises:
    # The premise mentions a, a:A in that order and repeats them in its
    # local's type. Matching a name skips the input variable itself, then
    # keeps the first different variable with that name and its actual sort.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var a = _class(c, w, "A", List[UInt64]())
    var bc = _class(c, w, "B", List[UInt64]())
    var name = _name(w, "a")
    var plain = c.type_variable(name, b)
    var sorted_a = c.sorted_type_variable(name, [a], b)
    var sorted_b = c.sorted_type_variable(name, [bc], b)
    var ty = c.type_application(c.type_operator(_name(w, "->"), b), [plain, sorted_a], b)
    var f = c.variable(_name(w, "f"), ty, b)
    var r = _commit(c, w, RULE_REFL, [c.variable_term(f, b)])
    var candidates: List[UInt64] = [plain, sorted_a, sorted_b]
    var expected: List[UInt64] = [sorted_a, plain, plain]
    for i in range(len(candidates)):
        var ops: List[UInt64] = [r, 1, candidates[i], plain, 0]
        c.subst_operands(ops, b)
        assert_equal(ops[2], expected[i], "first different type variable with the same name")
        assert_equal(ops[3], plain, "the replacement is unchanged")
    # When the input is the only candidate, it remains the substitution key.
    var x = c.variable(_name(w, "x"), plain, b)
    var alone = _commit(c, w, RULE_REFL, [c.variable_term(x, b)])
    var ops: List[UInt64] = [alone, 1, plain, plain, 0]
    c.subst_operands(ops, b)
    assert_equal(ops[2], plain)
    assert_true(not _theory(bank, w), "the theory pass accepts")
    var scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, w[].view().top()), Budget(UInt64.MAX), scratch)
    assert_equal(len(verdict.refused), 0, "every committed row passes")


def run() raises:
    """Run the test's checks."""
    test_sorted_variables_and_frames()
    test_subst_same_name_sorts()
    test_frame_sort_refusals()
    test_instances()
    test_class_relations()
    test_of_class()
    test_proven_sort_hypotheses()
    test_core_names()
    test_declare_unpublished()
    test_sorted_type_definition()
    test_typedef_instance()
    test_use_instantiates()
    test_unconstrain()
    test_export_loses_frame_variable()
    test_merge_one_arity()
    test_diamond_ladder()
    test_relation_diamond_ladder()
    test_merge_relation_ladder()
    test_merge_cross_item_refused()
    test_inst_absent_variable()
    test_relation_pair_loop_charges()


def main() raises:
    run()
