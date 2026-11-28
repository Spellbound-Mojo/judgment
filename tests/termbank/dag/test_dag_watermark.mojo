"""TD1.5 and TD1.6 in termbank.dag: the verified watermark advances only over contiguous passing prefixes, in any
verdict order, monotonically; verified facts and answers get the same ids in every order; refused and malformed
verdicts change nothing."""
from std.testing import assert_equal, assert_true
from termbank import BankErrorKind, Budget
from termbank.dag import (
    AnswerKey, AnswerRow, CtxId, FactKey, DagBank, DagView, DeclId, FactRow, NONE, NodeId, T_NODE, TheoryId, Verdict,
)


def _budget() -> Budget:
    return Budget(UInt64.MAX)


def _bank(rows: Int) raises -> DagBank:
    """A bank with a root theory at row 0 and `rows` literal nodes, published."""
    var bank = DagBank()
    var w = bank.writer()
    var b = _budget()
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    for i in range(rows):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    _ = w.publish()
    return bank^


def _fact(term: UInt32, origin: UInt64, flags: UInt8 = 1) -> FactRow:
    _ = origin
    return FactRow(term, 0, NONE, 0, NONE, NONE, NONE, flags, 1)


def _verdict(view: DagView, first: UInt64, end: UInt64, passed: UInt64, refusal: UInt32 = 0) -> Verdict:
    """A verdict whose rows establish one fact each about the node they are, and one answer per chunk."""
    var facts = List[FactRow]()
    var answers = List[AnswerRow]()
    for s in range(first, passed):
        if s >= 3:  # sequence numbers 0 to 2 are the theory, the name and the head; nodes follow
            facts.append(_fact(UInt32(s - 3), s))
    if passed > first:
        answers.append(AnswerRow(4, 0, UInt32(first), NONE, NONE, 1, 1))
    return Verdict(view, first, end, passed, refusal, facts^, answers^)


def _expect(kind: BankErrorKind, raised: Optional[BankErrorKind], what: String) raises:
    assert_true(Bool(raised), String(what, ": nothing raised"))
    assert_true(raised.value() == kind, String(what, ": raised ", raised.value()))


def _orders() raises:
    """Every order of four chunks gives the same watermark, fact ids and answer ids; the watermark never decreases."""
    var orders = [[0, 1, 2, 3], [3, 2, 1, 0], [1, 3, 0, 2], [2, 0, 3, 1], [1, 0, 3, 2]]
    for o in range(len(orders)):
        var bank = _bank(97)
        var view = bank.check_view()
        var top = view.top()
        var bounds = [UInt64(0), UInt64(17), UInt64(40), UInt64(41), top]
        var last: UInt64 = 0
        for k in range(4):
            var c = orders[o][k]
            var wm = bank.submit(_verdict(view, bounds[c], bounds[c + 1], bounds[c + 1]))
            assert_true(wm >= last, "the watermark is monotone")
            assert_equal(wm, bank.watermark(), "submit returns the watermark")
            last = wm
        assert_equal(bank.watermark(), top, "every chunk passed")
        var verified = bank.verified_view()
        assert_equal(verified.top(), top, "the verified view reaches the watermark")
        assert_equal(Int(verified.facts()), 97, "one fact per node")
        assert_equal(Int(verified.answers()), 4, "one answer per chunk")
        for n in range(97):
            var f = FactRow(0, 0, 0, 0, 0, 0, 0, 0, 0)
            assert_true(verified.fact(FactKey(NodeId(UInt32(n)), TheoryId(0)), f), "the fact is visible")
            assert_equal(f.flags, 1, "the fact's flags")
        for k in range(4):
            var a = AnswerRow(0, 0, 0, 0, 0, 0, 0)
            assert_true(verified.answer(AnswerKey(4, 0, UInt32(bounds[k]), NONE), a) and a.flags == 1, "the answer is visible")
        _ = verified.require[T_NODE](96)
        assert_true(not verified.theory_published(TheoryId(0)), "only a THEORY verdict publishes a theory")


def _refusal() raises:
    """A failing row stops the watermark at it for good; later verdicts are refused."""
    var bank = _bank(50)
    var view = bank.check_view()
    var top = view.top()
    # A later chunk arrives first and stays pending.
    _ = bank.submit(_verdict(view, 30, top, top))
    assert_equal(bank.watermark(), 0, "a pending verdict does not advance")
    _ = bank.submit(_verdict(view, 0, 10, 10))
    assert_equal(bank.watermark(), 10, "the first chunk advances")
    _ = bank.submit(_verdict(view, 10, 30, 21, 7))
    assert_equal(bank.watermark(), 21, "the watermark stops at the refused row")
    var refusal = bank.first_refusal()
    assert_true(Bool(refusal), "the refusal is recorded")
    assert_equal(refusal.value()[0], 21, "the refused row")
    assert_equal(refusal.value()[1], 7, "the refusal code")
    var raised = Optional[BankErrorKind]()
    try:
        _ = bank.submit(_verdict(view, 21, 30, 30))
    except e:
        raised = e.kind
    _expect(BankErrorKind.VERDICT, raised, "a verdict after a refusal")
    assert_equal(bank.watermark(), 21, "the watermark never passes the refused row")
    assert_equal(Int(bank.verified_view().facts()), 18, "facts of rows 3 to 20 only")


def _malformed() raises:
    """Foreign, overlapping and out-of-range verdicts raise `VERDICT`; a disagreeing fact raises `INTERNAL`."""
    var bank = _bank(40)
    var other = _bank(40)
    var view = bank.check_view()
    var foreign = other.check_view()
    var raised = Optional[BankErrorKind]()
    try:
        _ = bank.submit(_verdict(foreign, 0, 10, 10))
    except e:
        raised = e.kind
    _expect(BankErrorKind.VERDICT, raised, "a verdict of another bank")
    raised = None
    try:
        _ = bank.submit(_verdict(view, 0, view.top() + 1, view.top() + 1))
    except e:
        raised = e.kind
    _expect(BankErrorKind.VERDICT, raised, "a verdict beyond committed")
    _ = bank.submit(_verdict(view, 20, 30, 30))
    raised = None
    try:
        _ = bank.submit(_verdict(view, 25, 35, 35))
    except e:
        raised = e.kind
    _expect(BankErrorKind.VERDICT, raised, "an overlapping verdict")
    _ = bank.submit(_verdict(view, 0, 20, 20))
    assert_equal(bank.watermark(), 30, "the pending verdict applied")
    raised = None
    try:
        _ = bank.submit(_verdict(view, 0, 5, 5))
    except e:
        raised = e.kind
    _expect(BankErrorKind.VERDICT, raised, "a verdict below the watermark")
    # A fact that disagrees with a stored one: same key, other flags.
    var facts = List[FactRow]()
    facts.append(_fact(0, 30, 3))
    raised = None
    try:
        _ = bank.submit(Verdict(view, 30, 31, 31, 0, facts^, List[AnswerRow]()))
    except e:
        raised = e.kind
    _expect(BankErrorKind.INTERNAL, raised, "a disagreeing fact")
    assert_equal(bank.watermark(), 30, "a failed submit changes nothing")
    # An equal fact for an existing key is dropped, not duplicated.
    var same = List[FactRow]()
    same.append(_fact(0, 30))
    _ = bank.submit(Verdict(view, 30, 31, 31, 0, same^, List[AnswerRow]()))
    assert_equal(bank.watermark(), 31, "the agreeing verdict applies")
    assert_equal(Int(bank.verified_view().facts()), 27, "the equal fact is not appended again")


def run() raises:
    """Run the test's checks."""
    _orders()
    _refusal()
    _malformed()


def main() raises:
    run()
