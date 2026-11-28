"""TD1.12(6) in termbank.dag: a verified workspace commits into its parent with a translation that is the identity
below its prefix; value rows deduplicate against rows the parent gained since; references, pooled payloads, sets,
version-vector counts and annotations are re-keyed; a failing commit leaves the parent as it was; a commit that
TD1.12 does not allow raises `WORKSPACE` and changes nothing."""
from std.testing import assert_equal, assert_true
from termbank import BankErrorKind, Budget
from termbank.dag import (
    ANSWER_SIGNATURE, AnswerKey, AnswerRow, CtxId, DagLimits, DECL_CONSTANT, DECL_TYPE_CONSTRUCTOR, DSetId, DagBank, DagView, DeclId,
    FactKey, FactRow, HSetId, HeadId, NONE, NodeId, PoolId, SegId, T_NODE, TheoryId, VERDICT_THEORY, Verdict,
    Workspace,
)


def _expect(kind: BankErrorKind, raised: Optional[BankErrorKind], what: String) raises:
    assert_true(Bool(raised), String(what, ": raised nothing"))
    assert_true(raised.value() == kind, String(what, ": wrong kind"))


def _verify(mut ws: Workspace, var facts: List[FactRow] = List[FactRow](), var answers: List[AnswerRow] = List[AnswerRow]()) raises:
    """Pass the workspace's rows and decide them in the theory pass."""
    var end = ws.committed()
    _ = ws.submit(Verdict(ws.view(), ws.watermark(), end, end, 0, facts^, answers^))
    _ = ws.submit(Verdict(ws.view(), ws.theory_mark(), end, end, 0, List[FactRow](), List[AnswerRow](), VERDICT_THEORY))


def _lit(view: DagView, lit: HeadId, i: Int) raises -> Optional[NodeId]:
    var b = Budget(UInt64.MAX)
    return view.lookup_node(lit, UInt64(i), Span(List[NodeId]()), b)


def _commit_flow() raises:
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var dnone = w.intern_dset(Span(List[UInt64]()), b)
    var ctx0 = w.intern_context(CtxId.none(), root, dnone)
    var g = w.new_segment(root)
    var tname = w.intern_bytes(String("nat").as_bytes(), b)
    var tcon_ops = [tname.index, UInt32(0)]
    var nat = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(tcon_ops))
    var nat_head = w.register_head(String("type:nat").as_bytes(), 0, False, 0, 0, False, 0, nat, b, kind=7)
    var nat_type = w.intern_node(nat_head, 0, Span(List[NodeId]()), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var text = w.register_head(String("str").as_bytes(), 0, False, 2, 0, False, 0, DeclId.none(), b)
    var pair = w.register_head(String("pair").as_bytes(), 2, False, 0, 0, False, 0, DeclId.none(), b)
    for i in range(10):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow](), VERDICT_THEORY))

    var ws = bank.workspace(bank.check_view())
    # The base gains, after the workspace's creation, a literal the workspace also makes.
    var base42 = w.intern_node(lit, 42, Span(List[NodeId]()), b)
    _ = w.publish()
    # The workspace's rows.
    var hello = ws.writer().intern_bytes(String("hello").as_bytes(), b)
    var s_node = ws.writer().intern_node(text, UInt64(hello.index), Span(List[NodeId]()), b)
    var l42 = ws.writer().intern_node(lit, 42, Span(List[NodeId]()), b)
    var l3 = ws.writer().intern_node(lit, 3, Span(List[NodeId]()), b)
    var l99 = ws.writer().intern_node(lit, 99, Span(List[NodeId]()), b)
    var args = [l99, l42]
    var p = ws.writer().intern_node(pair, 0, Span(args), b)
    var hitems = [l42, l99]
    var hs = ws.writer().intern_hset(Span(hitems), b)
    var ditems = [(UInt64(1) << 32) | UInt64(nat.index), (UInt64(2) << 32) | UInt64(p.index)]
    var ds = ws.writer().intern_dset(Span(ditems), b)
    var xname = ws.writer().intern_bytes(String("x").as_bytes(), b)
    var fixed = ws.writer().fix(ctx0, nat_type, xname, dnone)
    var x = fixed[0]
    var frame = fixed[1]
    var zname = ws.writer().intern_bytes(String("zero").as_bytes(), b)
    var zero_ops = [zname.index, nat_type.index, UInt32(0)]
    var zero = ws.writer().declare(DECL_CONSTANT, g, root, Span(zero_ops))
    var vec = [g.index, UInt32(2)]
    var thy = ws.writer().intern_theory(Span(vec), 0, TheoryId.none(), b)
    var pops = [p.index]
    var prf = ws.writer().intern_proof(0x00, Span(pops), p, hs, ds, frame, root, thy, b)
    _ = ws.writer().publish()
    var facts = List[FactRow]()
    facts.append(FactRow(p.index, thy.index, nat_type.index, thy.index, frame.index, NONE, NONE, 1, 1))
    var answers = List[AnswerRow]()
    answers.append(AnswerRow(ANSWER_SIGNATURE, thy.index, NONE, NONE, root.index, 1, 1))
    _verify(ws, facts^, answers^)

    # A workspace that is not all verified, or a wrong target, changes nothing.
    var raised = Optional[BankErrorKind]()
    var loose = bank.workspace(bank.check_view())
    _ = loose.writer().intern_node(lit, 7777, Span(List[NodeId]()), b)
    _ = loose.writer().publish()
    try:
        _ = loose^.commit(w, b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "an unverified workspace")

    var before = bank.committed()
    var tr = ws^.commit(w, b)
    var v = bank.check_view()
    assert_true(v.watermark() < v.top(), "a commit moves no mark: its rows are rechecked in the base")
    assert_true(bank.committed() > before, "the commit published once")
    assert_equal(tr.map(l3).index, l3.index, "the identity below the prefix")
    assert_equal(tr.map(l42).index, base42.index, "deduplicated against a row the base gained since")
    var sn = tr.map(s_node)
    var bytes = List[UInt8]()
    v.append_bytes(PoolId(UInt32(v.node(sn).payload)), bytes)
    assert_equal(len(bytes), 5, "a pooled payload is translated")
    assert_equal(Int(bytes[0]), ord("h"), "a pooled payload is translated")
    var pp = tr.map(p)
    assert_equal(v.child(pp, 0).index, tr.map(l99).index, "children are translated in order")
    assert_equal(v.child(pp, 1).index, base42.index, "children are translated in order")
    var h2 = tr.map(hs)
    assert_true(v.hset_item(h2, 0).index < v.hset_item(h2, 1).index, "a set stays strictly increasing")
    var t2 = tr.map(thy)
    var entry = v.theory_entry(t2, 0)
    assert_equal(entry[0].index, g.index, "a prefix segment is unchanged")
    assert_equal(entry[1], UInt32(2), "the count names the committed declaration's position")
    assert_equal(v.decl_at(g, 2).value().index, tr.map(zero).index, "the declaration keeps its position in the base")
    var f = FactRow(0, 0, 0, 0, 0, 0, 0, 0, 0)
    assert_true(v.fact(FactKey(pp, t2), f), "a re-keyed fact")
    assert_equal(f.scope, tr.map(frame).index, "its fields are translated")
    var a = AnswerRow(0, 0, 0, 0, 0, 0, 0)
    assert_true(v.answer(AnswerKey(ANSWER_SIGNATURE, t2.index, NONE, NONE), a), "a re-keyed answer")
    assert_equal(a.value, root.index, "its value")
    _ = tr.map(prf)

    # A child commits into its parent workspace.
    var parent = bank.workspace(bank.check_view())
    _ = parent.writer().intern_node(lit, 500, Span(List[NodeId]()), b)
    _ = parent.writer().publish()
    _verify(parent)
    var child = parent.child()
    var c77 = child.writer().intern_node(lit, 77, Span(List[NodeId]()), b)
    _ = child.writer().publish()
    _verify(child)
    raised = None
    var sibling = parent.child()
    _ = sibling.writer().publish()
    try:
        _ = sibling^.commit(w, b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "a child commits only into its parent")
    var ctr = child^.commit(parent, b)
    var found = _lit(parent.view(), lit, 77)
    assert_true(Bool(found) and found.value().index == ctr.map(c77).index, "the child's row is in its parent")

    # A failing commit rolls the base back.
    var doomed = bank.workspace(bank.check_view())
    for i in range(50):
        _ = doomed.writer().intern_node(lit, UInt64(9000 + i), Span(List[NodeId]()), b)
    _ = doomed.writer().publish()
    _verify(doomed)
    var seq = w.sequence()
    var nodes = w.count[T_NODE]()
    var small = Budget(20)
    raised = None
    try:
        _ = doomed^.commit(w, small)
    except e:
        raised = e.kind
    assert_true(Bool(raised), "the budget ran out")
    assert_equal(w.sequence(), seq, "the base's sequence is restored")
    assert_equal(w.count[T_NODE](), nodes, "the base's counts are restored")
    var next = w.intern_node(lit, 9001, Span(List[NodeId]()), b)
    assert_equal(next.index, nodes, "the next node takes the first id again")


def _decl_conflict() raises:
    """A declaration whose position in a shared segment would move refuses the commit and changes nothing."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var g = w.new_segment(root)
    var tname = w.intern_bytes(String("t").as_bytes(), b)
    var tops = [tname.index, UInt32(0)]
    _ = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(tops))
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var ws = bank.workspace(bank.check_view())
    var u = ws.writer().intern_bytes(String("u").as_bytes(), b)
    var uops = [u.index, UInt32(0)]
    _ = ws.writer().declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(uops))
    _ = ws.writer().publish()
    _verify(ws)
    var v = w.intern_bytes(String("v").as_bytes(), b)
    var vops = [v.index, UInt32(0)]
    _ = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(vops))
    _ = w.publish()
    var seq = w.sequence()
    var raised = Optional[BankErrorKind]()
    try:
        _ = ws^.commit(w, b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "a moved declaration position")
    assert_equal(w.sequence(), seq, "the base is unchanged")
    var again = w.intern_bytes(String("w").as_bytes(), b)
    var wops = [again.index, UInt32(0)]
    var d = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(wops))
    _ = w.publish()
    assert_equal(bank.check_view().decl_at(g, 3).value().index, d.index, "the segment's count was restored")


def _segment_rollback() raises:
    """A failed commit that opened and sealed base index segments leaves an index that still deduplicates."""
    var limits = DagLimits()
    limits.first_segment_rows = 64
    limits.segment_rows = 256
    var bank = DagBank(limits=limits)
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    for i in range(50):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow](), VERDICT_THEORY))
    var ws = bank.workspace(bank.check_view())
    for i in range(1000):
        _ = ws.writer().intern_node(lit, UInt64(5000 + i), Span(List[NodeId]()), b)
    _ = ws.writer().publish()
    _verify(ws)
    var small = Budget(400)
    var raised = Optional[BankErrorKind]()
    try:
        _ = ws^.commit(w, small)
    except e:
        raised = e.kind
    assert_true(Bool(raised), "the budget ran out past several segments")
    # Interning the same rows in the base again: each once, each found.
    for round in range(2):
        for i in range(1000):
            var n = w.intern_node(lit, UInt64(5000 + i), Span(List[NodeId]()), b)
            assert_equal(Int(n.index), 50 + i, String("deduplicated after the rollback, round ", round))
    _ = w.publish()
    for i in range(0, 1000, 37):
        var f = _lit(bank.check_view(), lit, 5000 + i)
        assert_true(Bool(f) and Int(f.value().index) == 50 + i, "found after the rollback")


def _head_race() raises:
    """Two siblings register the head of one (declaration, part); both commit, the second reusing the first's head."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var g = w.new_segment(root)
    var tname = w.intern_bytes(String("t").as_bytes(), b)
    var tops = [tname.index, UInt32(0)]
    var t = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(tops))
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var a = bank.workspace(bank.check_view())
    var c = bank.workspace(bank.check_view())
    var ha = a.writer().register_head(String("type:t").as_bytes(), 0, False, 0, 0, False, 0, t, b, kind=7)
    var hc = c.writer().register_head(String("type:t").as_bytes(), 0, False, 0, 0, False, 0, t, b, kind=7)
    _ = a.writer().publish()
    _ = c.writer().publish()
    _verify(a)
    _verify(c)
    var tra = a^.commit(w, b)
    var trc = c^.commit(w, b)
    assert_equal(trc.map(hc).index, tra.map(ha).index, "the second commit reuses the first's head")


def run() raises:
    """Run the test's checks."""
    _commit_flow()
    _decl_conflict()
    _segment_rollback()
    _head_race()


def main() raises:
    run()
