"""TD1.12 in termbank.dag: a workspace overlays a frozen prefix and continues its ids; it deduplicates against the
prefix; marks and truncation drop rows and index entries and advance the generation; verdicts of an old generation
are refused; children see their parent's verified rows and block its truncation below a mark taken before they were
made; a parent truncated above an open child leaves what the child reads unchanged, and the child can no longer
commit."""
from std.testing import assert_equal, assert_true
from termbank import BankErrorKind, Budget
from termbank.dag import (
    ANSWER_SIGNATURE, AnswerKey, AnswerRow, DECL_TYPE_CONSTRUCTOR, DagBank, NONE, VERDICT_THEORY, DagLimits, DagView, DagWriter, DeclId, FactRow, HeadId, NodeId, T_NODE, TheoryId, Verdict, Workspace,
)

comptime BASE = 1000


def _expect(kind: BankErrorKind, raised: Optional[BankErrorKind], what: String) raises:
    assert_true(Bool(raised), String(what, ": raised nothing"))
    assert_true(raised.value() == kind, String(what, ": wrong kind"))


def _verify(mut ws: Workspace) raises:
    """Pass every row of the workspace up to its end."""
    var v = ws.view()
    var end = ws.committed()
    _ = ws.submit(Verdict(v, ws.watermark(), end, end, 0, List[FactRow](), List[AnswerRow]()))
    assert_equal(ws.watermark(), end, "the workspace's rows are verified")


def _lit(view: DagView, lit: HeadId, i: Int) raises -> Optional[NodeId]:
    var b = Budget(UInt64.MAX)
    return view.lookup_node(lit, UInt64(i), Span(List[NodeId]()), b)


def _flow() raises:
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var pair = w.register_head(String("pair").as_bytes(), 2, False, 0, 0, False, 0, DeclId.none(), b)
    for i in range(BASE):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    var top = w.publish()
    var view = bank.check_view()
    _ = bank.submit(Verdict(view, 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var ws = bank.workspace(bank.check_view())
    assert_equal(ws.prefix_seq(), top, "the prefix is the verified rows")
    assert_equal(ws.watermark(), top, "the watermark starts at the prefix's end")
    assert_equal(ws.theory_mark(), top, "so does the theory mark, though the base's theory pass never ran")
    # The base appends on; the workspace's prefix stays frozen.
    for i in range(BASE, BASE + 10):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    _ = w.publish()
    var wv = ws.view()
    assert_equal(Int(wv.count[T_NODE]()), BASE, "the prefix's nodes")
    assert_equal(wv.node(NodeId(5)).payload, UInt64(5), "a prefix row reads the parent")
    assert_true(not _lit(wv, lit, BASE + 5), "a base row above the prefix is not visible")
    # Deduplication against the prefix, and own ids continuing it.
    assert_equal(ws.writer().intern_node(lit, 5, Span(List[NodeId]()), b).index, UInt32(5), "an equal prefix row")
    var own = ws.writer().intern_node(lit, 5000, Span(List[NodeId]()), b)
    assert_equal(own.index, UInt32(BASE), "own ids continue the prefix")
    _ = ws.writer().publish()
    wv = ws.view()
    assert_equal(wv.node(own).payload, UInt64(5000), "the workspace's own row")
    assert_equal(bank.check_view().node(NodeId(BASE)).payload, UInt64(BASE), "the base's row with the same id")
    _verify(ws)
    # Mark, append across chunk and index-segment boundaries, truncate.
    var mark = ws.mark()
    var old = ws.view()
    var previous = own
    for i in range(700):
        var x = ws.writer().intern_node(lit, UInt64(10000 + i), Span(List[NodeId]()), b)
        var args = [previous, x]
        _ = ws.writer().intern_node(pair, 0, Span(args), b)
        previous = x
    _ = ws.writer().publish()
    assert_equal(Int(ws.view().count[T_NODE]()), BASE + 1 + 1400, "the appended rows")
    assert_true(Bool(_lit(ws.view(), lit, 10699)), "found before the truncation")
    ws.truncate(mark)
    assert_equal(ws.generation(), UInt32(1), "the generation advanced")
    wv = ws.view()
    assert_equal(Int(wv.count[T_NODE]()), BASE + 1, "the rows above the mark are gone")
    assert_true(not _lit(wv, lit, 10000), "a dropped row is not found")
    assert_true(Bool(_lit(wv, lit, 5000)), "a row below the mark is still found")
    assert_true(Bool(_lit(wv, lit, 7)), "a prefix row is still found")
    # Ids are reused after the truncation, with other contents.
    var again = ws.writer().intern_node(lit, 20000, Span(List[NodeId]()), b)
    assert_equal(again.index, UInt32(BASE + 1), "the first id above the mark again")
    for i in range(700):
        _ = ws.writer().intern_node(lit, UInt64(30000 + i), Span(List[NodeId]()), b)
    _ = ws.writer().publish()
    wv = ws.view()
    for i in range(0, 700, 7):
        var f = _lit(wv, lit, 30000 + i)
        assert_true(Bool(f) and f.value().index == UInt32(BASE + 2 + i), "rows appended after the truncation")
    # A verdict computed against the old generation is refused.
    var raised = Optional[BankErrorKind]()
    try:
        _ = ws.submit(Verdict(old, ws.watermark(), ws.committed(), ws.committed(), 0, List[FactRow](), List[AnswerRow]()))
    except e:
        raised = e.kind
    _expect(BankErrorKind.VERDICT, raised, "a verdict of an old generation")
    # A mark that a truncation passed below is refused.
    var late = ws.mark()
    ws.truncate(mark)
    raised = None
    try:
        ws.truncate(late)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "a mark above a later truncation")
    _verify(ws)
    # Children: over the verified rows, blocking truncation while open.
    var child = ws.child()
    assert_true(Bool(_lit(child.view(), lit, 5000)), "a child sees its parent's verified rows")
    assert_equal(child.writer().intern_node(lit, 5000, Span(List[NodeId]()), b).index, own.index, "deduplicated against the parent")
    var c1 = child.writer().intern_node(lit, 6000, Span(List[NodeId]()), b)
    assert_equal(c1.index, UInt32(BASE + 1), "a child's ids continue its prefix")
    raised = None
    try:
        ws.truncate(mark)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "truncation with an open child")
    var sibling = ws.child()
    assert_true(not _lit(sibling.view(), lit, 6000), "siblings are independent")
    child^.discard()
    sibling^.discard()
    ws.truncate(mark)
    # Nesting has no depth limit.
    var l1 = ws.child()
    var l2 = l1.child()
    var l3 = l2.child()
    var l4 = l3.child()
    var l5 = l4.child()
    var l6 = l5.child()
    _ = l6^
    _ = l5^
    _ = l4^
    _ = l3^
    _ = l2^
    _ = l1^
    # A view of another bank is refused.
    var other = DagBank()
    raised = None
    try:
        _ = other.workspace(bank.check_view())
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "a view of another bank")


def _mark_lineage() raises:
    """A mark whose annotations or records a later truncation removed is refused, though its sequence is intact."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var ws = bank.workspace(bank.check_view())
    var n = ws.writer().intern_node(lit, 1, Span(List[NodeId]()), b)
    _ = ws.writer().publish()
    var m1 = ws.mark()
    var facts = List[FactRow]()
    facts.append(FactRow(n.index, 0, NONE, 0, NONE, NONE, NONE, 1, 1))
    var end = ws.committed()
    _ = ws.submit(Verdict(ws.view(), ws.watermark(), end, end, 0, facts^, List[AnswerRow]()))
    var m2 = ws.mark()
    ws.truncate(m1)
    var raised = Optional[BankErrorKind]()
    try:
        ws.truncate(m2)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "a mark above a truncation's annotations")
    assert_equal(ws.watermark(), m1.watermark, "the watermark is the first mark's")


def _orphan() raises:
    """A workspace discarded before its child keeps its parent blocked until the child closes."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var ws = bank.workspace(bank.check_view())
    var mark = ws.mark()
    var c = ws.child()
    var g = c.child()
    c^.discard()
    var raised = Optional[BankErrorKind]()
    try:
        ws.truncate(mark)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "a grandchild is still open")
    g^.discard()
    ws.truncate(mark)


def _truncate_above_child() raises:
    """A parent truncates to a mark taken after its open child was made: the child reads what it read, a mark from
    before the child is still refused, and the child still commits into the truncated parent."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    for i in range(BASE):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var ws = bank.workspace(bank.check_view())
    var before = ws.mark()
    var own = ws.writer().intern_node(lit, 5000, Span(List[NodeId]()), b)
    _ = ws.writer().publish()
    _verify(ws)
    var child = ws.child()
    var c1 = child.writer().intern_node(lit, 6000, Span(List[NodeId]()), b)
    _ = child.writer().publish()
    var after = ws.mark()
    # The parent writes on, across chunk and index-segment boundaries, and truncates to the later mark.
    for i in range(700):
        _ = ws.writer().intern_node(lit, UInt64(10000 + i), Span(List[NodeId]()), b)
    _ = ws.writer().publish()
    _verify(ws)
    ws.truncate(after)
    assert_equal(ws.generation(), UInt32(1), "the parent's generation advanced")
    assert_true(not _lit(ws.view(), lit, 10000), "the parent's rows above the mark are gone")
    assert_true(Bool(_lit(ws.view(), lit, 5000)), "the parent's rows below the mark stay")
    # The child reads what it read: its prefix and its own rows, never the parent's later rows.
    var cv = child.view()
    assert_equal(cv.node(own).payload, UInt64(5000), "the child's prefix row")
    assert_equal(cv.node(c1).payload, UInt64(6000), "the child's own row")
    assert_true(not _lit(cv, lit, 10000), "the parent's dropped rows were never the child's")
    # The parent reuses the dropped ids; the child's ids with the same numbers are its own.
    var again = ws.writer().intern_node(lit, 20000, Span(List[NodeId]()), b)
    _ = ws.writer().publish()
    assert_equal(again.index, c1.index, "the parent reuses the id its child also holds")
    assert_equal(child.view().node(c1).payload, UInt64(6000), "the child's row is unchanged")
    assert_true(not _lit(child.view(), lit, 20000), "the parent's new row is not the child's")
    # The child keeps working; a sibling made and dropped meanwhile changes nothing it reads.
    var c2 = child.writer().intern_node(lit, 6001, Span(List[NodeId]()), b)
    _ = child.writer().publish()
    assert_true(Bool(_lit(child.view(), lit, 6001)) and c2.index == c1.index + 1, "the child appends on")
    var sibling = ws.child()
    _ = sibling^
    # A mark from before the child, or one before a later child, is still refused while the child is open.
    var raised = Optional[BankErrorKind]()
    try:
        ws.truncate(before)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "a mark taken before the open child was made")
    var pre = ws.mark()
    var second = ws.child()
    raised = None
    try:
        ws.truncate(pre)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "a mark taken before a later child was made")
    second^.discard()
    # The truncation stayed above the child's prefix, so the child commits into the truncated parent (TD1.12(6)).
    _decide(child)
    _ = child^.commit(ws, b)
    assert_true(Bool(_lit(ws.view(), lit, 6000)) and Bool(_lit(ws.view(), lit, 6001)), "the child's rows are the parent's")
    # With no child open, the earlier mark is allowed again.
    ws.truncate(before)
    assert_true(not _lit(ws.view(), lit, 5000), "back to before the child")


def _mark_after_rollback() raises:
    """A mark taken after a child that a rollback then dropped does not let the parent truncate under a later child,
    though the later child's block is carved where the dropped one's was; marks taken after every open child roll
    back and forth (TD1.12(4))."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var ws = bank.workspace(bank.check_view())
    var a = ws.mark()
    var w0 = ws.child()
    var b_mark = ws.mark()
    w0^.discard()
    ws.truncate(a)
    for i in range(5):
        _ = ws.writer().intern_node(lit, UInt64(100 + i), Span(List[NodeId]()), b)
    _ = ws.writer().publish()
    _verify(ws)
    var w1 = ws.child()
    assert_true(Bool(_lit(w1.view(), lit, 104)), "the later child reads the parent's rows")
    var seq = ws.writer().sequence()
    var raised = Optional[BankErrorKind]()
    try:
        ws.truncate(b_mark)
    except e:
        raised = e.kind
    _expect(BankErrorKind.WORKSPACE, raised, "a mark taken before the open child was made, though after a dropped one")
    assert_equal(ws.writer().sequence(), seq, "the refused truncation changed nothing")
    assert_true(Bool(_lit(ws.view(), lit, 104)), "the rows under the child's prefix stay")
    # Nested rollbacks above the open child.
    var c = ws.mark()
    _ = ws.writer().intern_node(lit, 200, Span(List[NodeId]()), b)
    _ = ws.writer().publish()
    var d = ws.mark()
    _ = ws.writer().intern_node(lit, 201, Span(List[NodeId]()), b)
    _ = ws.writer().publish()
    ws.truncate(d)
    assert_true(Bool(_lit(ws.view(), lit, 200)) and not _lit(ws.view(), lit, 201), "back to the inner mark")
    ws.truncate(c)
    assert_true(not _lit(ws.view(), lit, 200) and Bool(_lit(ws.view(), lit, 104)), "back to the outer mark")
    assert_true(Bool(_lit(w1.view(), lit, 104)), "the child reads what it read")
    w1^.discard()
    ws.truncate(a)
    assert_true(not _lit(ws.view(), lit, 100), "with no child open, back to the first mark")


def _prefix_annotations() raises:
    """An answer the theory pass recorded about a row above the watermark is not the workspace's answer about its
    own row with that id."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var g = w.new_segment(root)
    var tname = w.intern_bytes(String("t").as_bytes(), b)
    var tops = [tname.index, UInt32(0)]
    _ = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(tops))
    var verified = w.publish()
    var vec = [g.index, UInt32(1)]
    var thy = w.intern_theory(Span(vec), 0, TheoryId.none(), b)
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, verified, verified, 0, List[FactRow](), List[AnswerRow]()))
    var answers = List[AnswerRow]()
    answers.append(AnswerRow(ANSWER_SIGNATURE, thy.index, NONE, NONE, root.index, 1, 1))
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), answers^, VERDICT_THEORY))
    var ws = bank.workspace(bank.check_view())
    assert_equal(ws.theory_mark(), verified, "the theory mark starts at the prefix's end, not the base's")
    var uname = ws.writer().intern_bytes(String("u").as_bytes(), b)
    var uops = [uname.index, UInt32(0)]
    _ = ws.writer().declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(uops))
    var vec2 = [g.index, UInt32(2)]
    var own = ws.writer().intern_theory(Span(vec2), 0, TheoryId.none(), b)
    _ = ws.writer().publish()
    assert_equal(own.index, thy.index, "the workspace's theory takes the id of the base's")
    var a = AnswerRow(0, 0, 0, 0, 0, 0, 0)
    assert_true(not ws.view().answer(AnswerKey(ANSWER_SIGNATURE, own.index, NONE, NONE), a), "no answer about another row")


def _decide(mut ws: Workspace) raises:
    """Pass the workspace's rows and decide them in the theory pass."""
    _verify(ws)
    var end = ws.committed()
    _ = ws.submit(Verdict(ws.view(), ws.theory_mark(), end, end, 0, List[FactRow](), List[AnswerRow](), VERDICT_THEORY))


def _segment_after_truncation() raises:
    """A child extends a segment; its parent declares in that segment. When the parent truncates the declaration away,
    the segment is as the child saw it and the child commits; when the declaration stays, the child's declaration
    would move and the commit is refused, changing nothing (TD1.12(6))."""
    for keep in range(2):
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
        _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow](), VERDICT_THEORY))
        var ws = bank.workspace(bank.check_view())
        var child = ws.child()
        var x = child.writer().intern_bytes(String("x").as_bytes(), b)
        var xops = [x.index, UInt32(0)]
        _ = child.writer().declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(xops))
        _ = child.writer().publish()
        _decide(child)
        var after = ws.mark()
        var y = ws.writer().intern_bytes(String("y").as_bytes(), b)
        var yops = [y.index, UInt32(0)]
        _ = ws.writer().declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(yops))
        _ = ws.writer().publish()
        if keep == 0:
            ws.truncate(after)
            _ = child^.commit(ws, b)
            assert_true(Bool(ws.view().decl_at(g, 2)), "the child's declaration keeps its position")
        else:
            var seq = ws.writer().sequence()
            var raised = Optional[BankErrorKind]()
            try:
                _ = child^.commit(ws, b)
            except e:
                raised = e.kind
            _expect(BankErrorKind.WORKSPACE, raised, "a declaration of the child would move in its segment")
            assert_equal(ws.writer().sequence(), seq, "the refused commit changed nothing")


def run() raises:
    """Run the test's checks."""
    _flow()
    _mark_lineage()
    _orphan()
    _truncate_above_child()
    _mark_after_rollback()
    _segment_after_truncation()
    _prefix_annotations()


def main() raises:
    run()
