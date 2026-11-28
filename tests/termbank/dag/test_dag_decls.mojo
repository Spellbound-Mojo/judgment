"""TD1.7, TD1.9, TD1.10 and THEORY verdicts in termbank.dag: declaration rows at the next segment position, their
summary columns and literal bindings read in place, head by declaration, declaration by name, theory lookup, and the
theory mark; the class summary (instances by type constructor, relations by subclass) in commit order, bounded by
the view, in a workspace and after its truncation."""
from std.testing import assert_equal, assert_true
from termbank import BankErrorKind, Budget
from termbank.dag import (
    DECL_CLASS, DECL_CLASS_RELATION, DagLimits, DagView,
    ANSWER_ACU_OPERATORS, AnswerKey, CtxId, CoreIds, DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_FACT, DECL_INSTANCE,
    DECL_LITERAL_KIND, DECL_OVERLOADED_CONSTANT, DECL_PROVEN, DECL_TYPE_CONSTRUCTOR, DagBank, DeclId, AnswerRow,
    FactRow, HeadId, NONE, NodeId, PoolId, TheoryId, VERDICT_ROWS, VERDICT_THEORY, Verdict,
)


def _expect(kind: BankErrorKind, raised: Optional[BankErrorKind], what: String) raises:
    assert_true(Bool(raised), String(what, ": nothing raised"))
    assert_true(raised.value() == kind, String(what, ": raised ", raised.value()))


def run() raises:
    """Run the test's checks."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var g = w.new_segment(root)
    var tname = w.intern_bytes(String("nat").as_bytes(), b)
    var cname = w.intern_bytes(String("zero").as_bytes(), b)
    var tcon_ops = [tname.index, UInt32(0)]
    var nat = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(tcon_ops))
    var nat_head = w.register_head(String("type:nat").as_bytes(), 0, False, 0, 0, False, 0, nat, b, kind=7)
    var nat_type = w.intern_node(nat_head, 0, Span(List[NodeId]()), b)
    var nat_rep = w.register_head(String("rep:nat").as_bytes(), 1, False, 0, 0, False, 0, nat, b, part=2)
    var dup = False
    try:
        _ = w.register_head(String("again").as_bytes(), 0, False, 0, 0, False, 0, nat, b, part=2)
    except e:
        dup = e.kind == BankErrorKind.HEAD
    assert_true(dup, "one head per (declaration, part)")
    var zero_ops = [cname.index, nat_type.index, UInt32(0)]
    var zero = w.declare(DECL_CONSTANT, g, root, Span(zero_ops))
    var plus_name = w.intern_bytes(String("plus").as_bytes(), b)
    var plus_ops = [plus_name.index, nat_type.index, UInt32(0)]
    var plus = w.declare(DECL_OVERLOADED_CONSTANT, g, root, Span(plus_ops))
    var ax_name = w.intern_bytes(String("assoc").as_bytes(), b)
    var ax_ops = [ax_name.index, nat_type.index, UInt32(1), nat_type.index]
    var assoc = w.declare(DECL_AXIOM, g, root, Span(ax_ops))
    # ACU operator: the constant; types [nat]; unit zero-node; assoc; comm; unit law assoc.
    var acu_ops = [plus.index, UInt32(1), nat_type.index, UInt32(1), nat_type.index, assoc.index, assoc.index, UInt32(1), assoc.index]
    var acu = w.declare(DECL_ACU_OPERATOR, g, root, Span(acu_ops))
    # Literal kind: name, impl 3, carrier nat, no domain, ops [(0, nat), (5, nat)], laws [(7, assoc)], no base.
    var lit_name = w.intern_bytes(String("natlit").as_bytes(), b)
    var lit_ops = [lit_name.index, UInt32(3), nat_type.index, UInt32(0), UInt32(2), UInt32(0), nat_type.index,
                   UInt32(5), nat_type.index, UInt32(1), UInt32(7), assoc.index, UInt32(0)]
    var natlit = w.declare(DECL_LITERAL_KIND, g, root, Span(lit_ops))
    var def_name = w.intern_bytes(String("one").as_bytes(), b)
    var def_ops = [def_name.index, nat_type.index, nat_type.index, UInt32(1), UInt32(0)]
    var one = w.declare(DECL_DEFINITION, g, root, Span(def_ops))
    # Failures write nothing.
    var before = w.sequence()
    var raised = Optional[BankErrorKind]()
    try:
        _ = w.declare(DECL_FACT, g, root, Span(zero_ops))
    except e:
        raised = e.kind
    _expect(BankErrorKind.PAYLOAD, raised, "a fact is not a row")
    raised = None
    try:
        var bad = [cname.index, nat_type.index]
        _ = w.declare(DECL_CONSTANT, g, root, Span(bad))
    except e:
        raised = e.kind
    _expect(BankErrorKind.ARITY, raised, "too few operands")
    raised = None
    try:
        var bad = [plus.index, UInt32(0), UInt32(2), assoc.index, assoc.index, UInt32(0)]
        _ = w.declare(DECL_ACU_OPERATOR, g, root, Span(bad))
    except e:
        raised = e.kind
    _expect(BankErrorKind.ARITY, raised, "an optional's flag")
    raised = None
    try:
        var bad = [lit_name.index, UInt32(3), nat_type.index, UInt32(0), UInt32(1), UInt32(12), nat_type.index, UInt32(0), UInt32(0)]
        _ = w.declare(DECL_LITERAL_KIND, g, root, Span(bad))
    except e:
        raised = e.kind
    _expect(BankErrorKind.PAYLOAD, raised, "a literal operation code out of range")
    raised = None
    try:
        var bad = [UInt32(99), UInt32(0)]
        _ = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(bad))
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "an uncommitted name")
    assert_equal(w.sequence(), before, "failed declarations write nothing")
    # Theories now count the segment's declarations.
    var vec = [g.index, UInt32(3)]
    var t3 = w.intern_theory(Span(vec), 0, TheoryId.none(), b)
    var vec7 = [g.index, UInt32(7)]
    var t7 = w.intern_theory(Span(vec7), 0, TheoryId.none(), b)
    raised = None
    try:
        var too_many = [g.index, UInt32(8)]
        _ = w.intern_theory(Span(too_many), 0, TheoryId.none(), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.PAYLOAD, raised, "a count beyond the segment")
    var acu_item = [(UInt64(1) << 32) | UInt64(acu.index)]
    var d_ops = w.intern_dset(Span(acu_item), b)
    assert_true(bank.check_view().core().root == NONE, "no core recorded yet")
    w.set_core(CoreIds(nat_head.index, nat_head.index, nat_head.index, nat_head.index, nat_head.index, nat_head.index,
                       nat_head.index, nat_head.index, nat_head.index, nat_head.index, zero.index, assoc.index,
                       nat_type.index, nat_type.index, nat_type.index, root.index, nat_head.index, nat_head.index,
                       nat_head.index))
    var written = w.view()
    assert_equal(written.top(), w.sequence(), "the writer's view publishes, then reads every row")
    assert_equal(written.top(), bank.committed(), "and no row above committed")
    var view = bank.check_view()
    assert_equal(view.core().propext, assoc.index, "the recorded core")
    # Rows and summaries.
    var row = view.decl(one)
    assert_equal(row.position, UInt32(7), "positions follow the segment")
    assert_equal(row.name.index, def_name.index, "name column")
    assert_equal(row.flags, UInt8(16), "transparent definition")
    assert_equal(view.decl(nat).params, UInt32(0), "arity")
    assert_equal(view.decl(plus).flags, UInt8(32), "overloaded constant")
    var a = view.decl(acu)
    assert_equal(a.target, plus.index, "ACU target")
    assert_equal(a.flags, UInt8(1 | 2 | 4 | 8), "ACU flags: unit, unit law, at a class")
    assert_equal(a.ntargs, UInt32(1), "ACU type arguments")
    assert_equal(view.instance_type_arg(acu, 0).index, nat_type.index, "ACU type argument in place")
    var l = view.literal(natlit)
    assert_equal(l.carrier.index, nat_type.index, "carrier")
    assert_equal(l.implementation, UInt8(3), "implementation")
    assert_equal(l.domain, NONE, "no domain")
    assert_equal(view.literal_binding(natlit, 5), nat_type.index, "binding 5")
    assert_equal(view.literal_binding(natlit, 1), NONE, "binding 1 absent")
    assert_equal(view.literal_law(natlit, 7), assoc.index, "law 7")
    assert_equal(view.decl_operand(zero, 1), nat_type.index, "operand in place")
    # Indexes.
    var h = view.head_of(nat)
    assert_true(Bool(h) and h.value().index == nat_head.index, "head by declaration")
    assert_true(not view.head_of(zero), "no head for zero")
    assert_equal(view.head(nat_head).part, UInt16(0), "a head's part")
    var rep = view.head_of(nat, 2)
    assert_true(Bool(rep) and rep.value().index == nat_rep.index and view.head(nat_rep).part == 2, "head by (declaration, part)")
    assert_equal(view.theory_kind(t7), UInt8(0), "theory kind")
    assert_equal(view.head_class(nat_head), UInt8(7), "the class registered with the head")
    assert_equal(view.decl_type(zero), nat_type.index, "a constant's type")
    assert_equal(view.decl_type(natlit), nat_type.index, "a literal kind's carrier")
    assert_equal(view.decl_type(assoc), NONE, "an axiom has no type summary")
    assert_equal(view.decl_param(assoc, 0).index, nat_type.index, "a parameter node")
    assert_equal(view.acu_unit(acu), nat_type.index, "the ACU unit")
    assert_true(view.visible(t3, plus) and not view.visible(t3, one) and view.visible(t7, one), "visibility by version vector")
    var z = view.lookup_name(t7, cname)
    assert_true(Bool(z) and z.value().index == zero.index, "lookup by name")
    assert_true(not view.lookup_name(t3, def_name), "a later declaration is outside a smaller theory")
    assert_true(Bool(view.lookup_name(t3, plus_name)), "plus is the third declaration")
    # The theory mark advances only through THEORY verdicts, independently of the watermark.
    assert_true(not view.theory_published(t3), "nothing decided yet")
    var top = view.top()
    var answers = List[AnswerRow]()
    answers.append(AnswerRow(1, t7.index, NONE, NONE, root.index, 0, 1))
    answers.append(AnswerRow(ANSWER_ACU_OPERATORS, t7.index, plus.index, NONE, d_ops.index, 0, 1))
    var bad = List[AnswerRow]()
    bad.append(AnswerRow(ANSWER_ACU_OPERATORS, t7.index, zero.index, NONE, root.index + 1000, 0, 1))
    var refused = False
    try:
        _ = bank.submit(Verdict(view, 0, top, top, 0, List[FactRow](), bad^, kind=VERDICT_THEORY))
    except e:
        refused = e.kind == BankErrorKind.INTERNAL
    assert_true(refused, "an answer value of the wrong table")
    var bad_binding = List[AnswerRow]()
    bad_binding.append(AnswerRow(9, t7.index, nat_type.index, NONE, ((one.index + 50) << 4) | 3, 0, 1))
    refused = False
    try:
        _ = bank.submit(Verdict(view, 0, top, top, 0, List[FactRow](), bad_binding^, kind=VERDICT_THEORY))
    except e:
        refused = e.kind == BankErrorKind.INTERNAL
    assert_true(refused, "a binding naming no declaration")
    answers.append(AnswerRow(9, t7.index, nat_type.index, NONE, (natlit.index << 4) | 5, 0, 1))
    var mark = bank.submit(Verdict(view, 0, top, top, 0, List[FactRow](), answers^, kind=VERDICT_THEORY))
    assert_equal(mark, top, "the theory mark")
    assert_equal(bank.watermark(), 0, "the watermark does not move")
    var decided = bank.check_view()
    assert_equal(decided.theory_mark(), top, "the view's theory mark")
    assert_true(decided.theory_published(t7) and decided.decl_decided(one), "decided rows")
    var sig = AnswerRow(0, 0, 0, 0, 0, 0, 0)
    assert_true(decided.answer(AnswerKey(1, t7.index, NONE, NONE), sig) and sig.value == root.index, "the snapshot answer")
    var gen = decided.decl_at(g, 7)
    assert_true(Bool(gen) and gen.value().index == one.index, "the generator at a position")
    assert_true(not decided.decl_at(g, 8), "no position 8")
    _ = bank.submit(Verdict(decided, 0, top, top, 0, List[FactRow](), List[AnswerRow](), kind=VERDICT_ROWS))
    assert_equal(bank.watermark(), top, "the watermark moves on its own verdict")
    assert_equal(bank.check_view().theory_mark(), top, "and keeps the theory mark")
    # A class has one type parameter, its α (K2.8), whatever its operands hold; its axiom is a node (`S*D;*D;R`).
    var cls_name = w.intern_bytes(String("Mon").as_bytes(), b)
    var cls_ops = [cls_name.index, UInt32(2), nat.index, zero.index, UInt32(0), nat_type.index]
    var cls = w.declare(DECL_CLASS, g, root, Span(cls_ops))
    _ = w.publish()
    assert_equal(bank.check_view().decl(cls).params, UInt32(1), "a class's parameter count")


def _same(got: List[DeclId], want: List[DeclId], what: String) raises:
    assert_equal(len(got), len(want), what)
    for i in range(len(want)):
        assert_equal(got[i].index, want[i].index, what)


def class_summary() raises:
    """K2.8's class summary (`instances_of`, `relations_from`): every instance of a type constructor and every
    relation from a subclass, in commit order, bounded by the view, across index segments and runs, in a workspace
    over the base's, and gone after a truncation."""
    var limits = DagLimits()
    limits.first_segment_rows = 16
    limits.segment_rows = 64
    var bank = DagBank(limits=limits)
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var g = w.new_segment(root)
    var kappas = List[DeclId]()
    for name in ["nat", "int"]:
        var ops = [w.intern_bytes(String(name).as_bytes(), b).index, UInt32(0)]
        kappas.append(w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(ops)))
    var head = w.register_head(String("type:nat").as_bytes(), 0, False, 0, 0, False, 0, kappas[0], b, kind=7)
    var ty = w.intern_node(head, 0, Span(List[NodeId]()), b)
    var classes = List[DeclId]()
    for name in ["Mon", "Grp"]:
        var ops = [w.intern_bytes(String(name).as_bytes(), b).index, UInt32(0), UInt32(0), ty.index]
        classes.append(w.declare(DECL_CLASS, g, root, Span(ops)))
    var cname = w.intern_bytes(String("c").as_bytes(), b)
    var c_ops = [cname.index, ty.index, UInt32(0)]
    var witness = w.declare(DECL_CONSTANT, g, root, Span(c_ops))
    # 300 instances alternating between the two type constructors, and 120 relations from the two classes: many
    # index segments, merged into runs.
    var inst = List[List[DeclId]]()
    inst.append(List[DeclId]())
    inst.append(List[DeclId]())
    var rel = List[List[DeclId]]()
    rel.append(List[DeclId]())
    rel.append(List[DeclId]())
    var early = Optional[DagView]()
    var early_counts = (0, 0)
    for i in range(300):
        var k = i % 2
        var ops = [kappas[k].index, UInt32(0), classes[i % 2].index, witness.index]
        inst[k].append(w.declare(DECL_INSTANCE, g, root, Span(ops)))
        if i < 120:
            var rops = [classes[k].index, classes[1 - k].index, witness.index]
            rel[k].append(w.declare(DECL_CLASS_RELATION, g, root, Span(rops)))
        if i == 149:
            early = w.view()
            early_counts = (len(inst[0]), len(rel[0]))
    _ = w.publish()
    var view = bank.check_view()
    for k in range(2):
        var got = List[DeclId]()
        view.instances_of(kappas[k], got)
        _same(got, inst[k], "a type constructor's instances in commit order")
        got.clear()
        view.relations_from(classes[k], got)
        _same(got, rel[k], "a subclass's relations in commit order")
    var every = List[DeclId]()
    view.all_instances(every)
    var all_inst = List[DeclId]()
    for i in range(300):
        all_inst.append(inst[i % 2][i // 2])
    _same(every, all_inst, "every instance in commit order")
    var charged = List[DeclId]()
    var allowance = Budget(10000000)
    view.all_instances(charged, allowance)
    _same(charged, all_inst, "budgeted index preserves the same order")
    var cost = UInt64(10000000) - allowance.remaining
    for permitted in [UInt64(0), cost - 1]:
        var partial = List[DeclId]()
        var short = Budget(permitted)
        var refused = False
        try:
            view.all_instances(partial, short)
        except error:
            refused = error.kind == BankErrorKind.LIMIT
        assert_true(refused, "index visits and ordering consume the shared allowance")
    charged.clear()
    allowance = Budget(cost)
    view.all_instances(charged, allowance)
    _same(charged, all_inst, "exact allowance retries without changing the bank")
    assert_equal(allowance.remaining, UInt64(0))
    every.clear()
    view.all_relations(every)
    var all_rel = List[DeclId]()
    for i in range(120):
        all_rel.append(rel[i % 2][i // 2])
    _same(every, all_rel, "every relation in commit order")
    var captured: List[DeclId] = [witness]
    var rel_budget = Budget(10000000)
    view.all_relations(captured, rel_budget)
    var with_prefix: List[DeclId] = [witness]
    with_prefix.extend(all_rel.copy())
    _same(captured, with_prefix, "charged relation lookup appends in commit order")
    var rel_cost = UInt64(10000000) - rel_budget.remaining
    captured = [witness]
    rel_budget = Budget(rel_cost - 1)
    var limited = False
    try:
        view.all_relations(captured, rel_budget)
    except error:
        limited = error.kind == BankErrorKind.LIMIT
    assert_true(limited)
    assert_equal(len(captured), 1, "exhaustion preserves the caller's previous result")
    assert_equal(captured[0].index, witness.index)
    rel_budget = Budget(rel_cost)
    view.all_relations(captured, rel_budget)
    _same(captured, with_prefix, "retry with the exact allowance returns every relation")
    assert_equal(rel_budget.remaining, UInt64(0))
    var none = List[DeclId]()
    view.instances_of(witness, none)
    view.relations_from(witness, none)
    assert_equal(len(none), 0, "a key with none")
    # An earlier view sees only what was declared below its count.
    var got = List[DeclId]()
    early.value().instances_of(kappas[0], got)
    assert_equal(len(got), early_counts[0], "an earlier view's instances")
    got.clear()
    early.value().relations_from(classes[0], got)
    assert_equal(len(got), early_counts[1], "an earlier view's relations")
    # A workspace sees the base's, then its own; truncating it drops its own. Its prefix is the verified rows.
    var top = view.top()
    _ = bank.submit(Verdict(view, 0, top, top, 0, List[FactRow](), List[AnswerRow](), kind=VERDICT_ROWS))
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow](), kind=VERDICT_THEORY))
    var ws = bank.workspace(bank.check_view())
    var mark = ws.mark()
    var own = List[DeclId]()
    for _ in range(40):
        var ops = [kappas[0].index, UInt32(0), classes[0].index, witness.index]
        own.append(ws.writer().declare(DECL_INSTANCE, g, root, Span(ops)))
    _ = ws.writer().publish()
    var want = inst[0].copy()
    want.extend(own.copy())
    got.clear()
    ws.view().instances_of(kappas[0], got)
    _same(got, want, "a workspace's instances: the base's, then its own")
    ws.truncate(mark)
    got.clear()
    ws.view().instances_of(kappas[0], got)
    _same(got, inst[0], "a truncated workspace's instances")
    # The workspace's declarations again, after the truncation: found, the stale ones not.
    var again = List[DeclId]()
    for _ in range(10):
        var ops = [kappas[0].index, UInt32(0), classes[0].index, witness.index]
        again.append(ws.writer().declare(DECL_INSTANCE, g, root, Span(ops)))
    _ = ws.writer().publish()
    want = inst[0].copy()
    want.extend(again.copy())
    got.clear()
    ws.view().instances_of(kappas[0], got)
    _same(got, want, "a workspace's instances after a truncation and more declarations")
    got.clear()
    bank.check_view().instances_of(kappas[0], got)
    _same(got, inst[0], "the base sees none of the workspace's")
    every.clear()
    ws.view().all_instances(every)
    assert_equal(len(every), 300 + 10, "every instance in the workspace: the base's and its own")
    print("class summary:", len(inst[0]) + len(inst[1]), "instances,", len(rel[0]) + len(rel[1]), "relations")


def main() raises:
    run()
    class_summary()
