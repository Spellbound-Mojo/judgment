"""Applying verdicts to a bank's or a workspace's marks (TD1.5, TD1.6, TD1.12(3))."""
from std.atomic import Ordering
from std.collections import Array as InlineArray
from std.memory import ArcPointer, Pointer
from std.time import perf_counter_ns
from ..errors import BankError, BankErrorKind
from ..hash import mix64
from .ids import DagLimits, NONE, T_DECL, Seq, TABLES, T_CONTEXT, T_DSET, T_NODE, T_THEORY
from .index import Probe
from .store import _DagStore
from .kinds import (
    ANSWER_ACU_OPERATORS, ANSWER_AFTER, ANSWER_BINDING, ANSWER_CARRIER, ANSWER_CLOSURE, ANSWER_ENTAILS, ANSWER_INCLUDES, ANSWER_JOIN,
    ANSWER_KINDS, ANSWER_MEMBER, ANSWER_SIGNATURE, ANSWER_WITNESS, LITERAL_OPS,
)
from .verdict import VERDICT_ROWS, VERDICT_THEORY, Verdict
from .view import AnswerRow, DagView, FactRow
from .writer import DagWriter


@always_inline
def _verdict(message: String) -> BankError:
    return BankError(BankErrorKind.VERDICT, message)


@always_inline
def _internal(message: String) -> BankError:
    return BankError(BankErrorKind.INTERNAL, message)


def _answer_value_ok(a: AnswerRow, counts: InlineArray[UInt32, TABLES]) -> Bool:
    """Whether an answer's value names a row of its kind's table (TD1.6), below the verdict's passing range."""
    var k = a.kind
    if k == ANSWER_CLOSURE or k == ANSWER_MEMBER or k == ANSWER_WITNESS or k == ANSWER_ENTAILS or k == ANSWER_ACU_OPERATORS:
        return a.value < counts[T_DSET]
    if k == ANSWER_SIGNATURE or k == ANSWER_AFTER or k == ANSWER_JOIN:
        return a.value < counts[T_THEORY]
    if k == ANSWER_CARRIER:
        return a.value == NONE or a.value < counts[T_DECL]
    if k == ANSWER_INCLUDES:
        return a.value == NONE
    if k == ANSWER_BINDING:  # (kind << 4 | op), or NONE
        return a.value == NONE or ((a.value >> 4) < counts[T_DECL] and Int(a.value & 15) < LITERAL_OPS)
    return True


def submit_verdict(store: ArcPointer[_DagStore], mut pending: List[Verdict], var verdict: Verdict, generation: UInt32) raises BankError -> Seq:
    """Apply a verdict under the writers' mutex, which a commit into the base also takes for the annotations.

    Args:
        store: The storage.
        pending: Its pending verdicts.
        verdict: The verdict.
        generation: The storage's generation: 0 in the base (TD1.12).

    Returns:
        The verdict's mark afterwards.

    Raises:
        BankError: As `DagBank.submit`.
    """
    store[].lock()
    try:
        var mark = _submit(store, pending, verdict^, generation)
        store[].unlock()
        return mark
    except e:
        store[].unlock()
        raise e^


def _submit(store: ArcPointer[_DagStore], mut pending: List[Verdict], var verdict: Verdict, generation: UInt32) raises BankError -> Seq:
    """Apply a verdict to a bank's or a workspace's marks (TD1.5); `DagBank.submit` and `Workspace.submit` call it.

    Args:
        store: The storage.
        pending: Its pending verdicts.
        verdict: The verdict.
        generation: The storage's generation: 0 in the base (TD1.12).

    Returns:
        The verdict's mark afterwards.

    Raises:
        BankError: As `DagBank.submit`.
    """
    ref s = store[]
    if verdict._bank != s.token:
        raise _verdict("a verdict of another bank")
    if verdict._generation != generation:
        raise _verdict("a verdict of another generation")
    if verdict._kind > VERDICT_THEORY:
        raise _verdict("unknown verdict kind")
    var theory = verdict._kind == VERDICT_THEORY
    if s.is_refused(theory):
        raise _verdict("the mark stopped at a refused row")
    var committed = s.committed.load[ordering=Ordering.ACQUIRE]()
    var mark = s.mark(theory)
    if not (mark <= verdict._first and verdict._first <= verdict._passed and verdict._passed <= verdict._end and verdict._end <= committed):
        raise _verdict(String("verdict range [", verdict._first, ", ", verdict._end, ") is not within [", mark, ", ", committed, ")"))
    if verdict._passed == verdict._first and (len(verdict._facts) > 0 or len(verdict._answers) > 0):
        raise _verdict("a verdict with no passing row establishes nothing")
    if verdict._first == verdict._end:
        return mark
    for i in range(len(pending)):
        if pending[i]._kind == verdict._kind and pending[i]._first < verdict._end and verdict._first < pending[i]._end:
            raise _verdict("a verdict overlaps a pending one")
    pending.append(verdict^)
    while not s.is_refused(theory):
        var at = -1
        for i in range(len(pending)):
            if pending[i]._kind == UInt8(1 if theory else 0) and pending[i]._first == s.mark(theory):
                at = i
                break
        if at < 0:
            break
        var v = pending.pop(at)
        _apply(store, v)
        if v._passed < v._end:
            s.refuse(theory, v._passed, v._refusal)
            if theory:
                s.push_record()
            var i = 0
            while i < len(pending):
                if pending[i]._kind == v._kind:
                    _ = pending.pop(i)
                else:
                    i += 1
    return s.mark(theory)


def _apply(store: ArcPointer[_DagStore], v: Verdict) raises BankError:
    # Merges are held, so that a rollback of the annotation indexes only reopens segments.
    store[].fact_index.hold()
    store[].ans_index.hold()
    try:
        add_annotations(store, v._facts, v._answers, store[].counts_at(v._passed))
    except e:
        store[].fact_index.release()
        store[].ans_index.release()
        raise e^
    store[].fact_index.release()
    store[].ans_index.release()
    if v._passed > v._first:
        store[].publish_record(v._kind == VERDICT_THEORY, v._passed)


def add_annotations(store: ArcPointer[_DagStore], facts: List[FactRow], answers: List[AnswerRow], counts: InlineArray[UInt32, TABLES]) raises BankError:
    """Validate, then append, facts and answers deduplicated by key; a key already held must hold the same value
    (TD1.6). Nothing is published: the caller pushes a record. On failure nothing stays appended.

    Args:
        store: The storage.
        facts: The facts.
        answers: The answers.
        counts: The table counts their references must lie below.

    Raises:
        BankError: `INTERNAL` for a reference out of range or a value that disagrees; `CAPACITY` or `LIMIT`.
    """
    ref s = store[]
    # Validate everything before writing anything.
    for f in facts:
        if (f.term >= counts[T_NODE] or f.signature >= counts[T_THEORY] or f.home >= counts[T_THEORY]
                or (f.type != NONE and f.type >= counts[T_NODE]) or (f.scope != NONE and f.scope >= counts[T_CONTEXT])
                or (f.sorted_tvars != NONE and f.sorted_tvars >= counts[T_DSET]) or (f.locals != NONE and f.locals >= counts[T_DSET])):
            raise _internal("a fact names a row beyond its verdict")
        var probe = Probe.none()
        var id = s.find_fact(f.term, f.signature, s.fact_count, probe)
        if id != NONE and not _stored_fact(store, id).same_value(f):
            raise _internal("two checks established different facts for one key")
    for a in answers:
        if a.kind == 0 or Int(a.kind) > ANSWER_KINDS:
            raise _internal("unknown answer kind")
        if not _answer_value_ok(a, counts):
            raise _internal(String("answer of kind ", a.kind, " has a value of the wrong table"))
        var probe = Probe.none()
        var id = s.find_answer(a.kind, a.a, a.b, a.c, s.ans_count, probe)
        if id != NONE and not _stored_answer(store, id).same_value(a):
            raise _internal("two checks gave different answers for one key")
    var most = min(UInt64(min(s.limits.annotations, NONE)), s.index_capacity)
    if UInt64(s.fact_count) + UInt64(len(facts)) > most:
        raise BankError(BankErrorKind.CAPACITY, "FACT table full")
    if UInt64(s.ans_count) + UInt64(len(answers)) > most:
        raise BankError(BankErrorKind.CAPACITY, "ANSWER table full")
    s.ensure_annotations(len(facts), len(answers))
    # Append; a later copy of a key within the verdict must agree with the first. Any raise after the first push (a
    # disagreement, or `STORAGE` from a spilled fact, answer or index run) drops what this call appended.
    var facts_before = s.fact_count
    var answers_before = s.ans_count
    try:
        var at = 0
        for f in facts:
            _fault(s, at)
            at += 1
            var probe = Probe.none()
            var id = s.find_fact(f.term, f.signature, s.fact_count, probe)
            if id != NONE:
                if not _stored_fact(store, id).same_value(f):
                    raise _internal("one verdict holds different facts for one key")
                continue
            var new = s.fact_count
            s.fact_term.push(f.term)
            s.fact_signature.push(f.signature)
            s.fact_type.push(f.type)
            s.fact_home.push(f.home)
            s.fact_scope.push(f.scope)
            s.fact_locals.push(f.locals)
            s.fact_sorted_tvars.push(f.sorted_tvars)
            s.fact_flags.push(f.flags)
            s.fact_weight.push(f.weight)
            s.fact_index.insert_probed(probe, new)
            s.fact_count = new + 1
        for a in answers:
            _fault(s, at)
            at += 1
            var probe = Probe.none()
            var id = s.find_answer(a.kind, a.a, a.b, a.c, s.ans_count, probe)
            if id != NONE:
                if not _stored_answer(store, id).same_value(a):
                    raise _internal("one verdict holds different answers for one key")
                continue
            var new = s.ans_count
            s.ans_kind.push(a.kind)
            s.ans_a.push(a.a)
            s.ans_b.push(a.b)
            s.ans_c.push(a.c)
            s.ans_value.push(a.value)
            s.ans_flags.push(a.flags)
            s.ans_weight.push(a.weight)
            s.ans_index.insert_probed(probe, new)
            s.ans_count = new + 1
    except e:
        s.restore_annotations(facts_before, answers_before)
        raise e^


@always_inline
def _fault(mut s: _DagStore, at: Int) raises BankError:
    # The test-only fault (`_DagStore.annotation_fault`): STORAGE once, at that position.
    if s.annotation_fault == at:
        s.annotation_fault = -1
        raise BankError(BankErrorKind.STORAGE, "injected: an annotation's lookup failed")


def _stored_fact(store: ArcPointer[_DagStore], id: UInt32) raises BankError -> FactRow:
    ref s = store[]
    var i = UInt64(id)
    return FactRow(s.fact_term.get(i), s.fact_signature.get(i), s.fact_type.get(i), s.fact_home.get(i),
                   s.fact_scope.get(i), s.fact_locals.get(i), s.fact_sorted_tvars.get(i), s.fact_flags.get(i), s.fact_weight.get(i))

def _stored_answer(store: ArcPointer[_DagStore], id: UInt32) raises BankError -> AnswerRow:
    ref s = store[]
    var i = UInt64(id)
    return AnswerRow(s.ans_kind.get(i), s.ans_a.get(i), s.ans_b.get(i), s.ans_c.get(i), s.ans_value.get(i), s.ans_flags.get(i), s.ans_weight.get(i))
