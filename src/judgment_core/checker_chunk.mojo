"""Checking a chunk of rows: `check_chunk`.

`check_chunk` resets its scratch and visits the rows of its range in
sequence order. A proof row is checked by `check_proof_row`, a frame row
by `check_frame_row` (Definition LC-7); a
declaration or theory row passes when it lies below the theory mark,
which only the theory pass's verdicts advance (KC1.11), and is otherwise
`UNREADY`; every other row asserts nothing and passes (KC1.7). The loop
goes on after a refusal that does not stop the chunk, so that the report
lists every failing row, and stops at `LIMIT`, `CAPACITY`, `STORAGE` and
`INTERNAL`. The verdict covers the longest passing prefix, with the facts
its rows established.

**Budgets.** Every row is charged as if no fact were cached
(`checker_facts`), so the charges, `steps` and the row at which
`LIMIT` falls are functions of the chunk's rows alone, whatever the view's
published facts. The allowance is a fixed policy; `UInt64.MAX` is the
canonical one.

`ChunkVerdict` carries the passing prefix and its fact log, from which
`rows_verdict` builds `termbank.dag`'s `Verdict` (KC1.6).
"""
from fp.effects import ThreadTransferable
from termbank import Budget

from .checker_base import (
    Answer, CheckFail, Chunk, Fact, Facts, Refusal, RefusalKind, T_PROOF, T_DECL, T_THEORY, T_SEGMENT, T_CONTEXT, NO_OPERAND, DETAIL_CHUNK,
    DETAIL_ANSWER,
)
from .checker_view import CheckView
from .checker_scratch import Scratch
from .checker_rules import check_proof_row, check_frame_row


struct ChunkVerdict(Movable, ThreadTransferable):
    """What checking a chunk established."""

    var chunk: Chunk
    """The chunk."""
    var passed_end: UInt64
    """Every row of `[chunk.start, passed_end)` passed."""
    var facts: List[Fact]
    """The facts of the passing prefix, in row order, each key once; exactly sized."""
    var answers: List[Answer]
    """The per-type answers of the passing prefix, in row order; exactly sized."""
    var refused: List[Refusal]
    """Refusals that did not stop the chunk, by row."""
    var stop: Optional[Refusal]
    """The refusal that stopped the loop; later rows are unchecked."""
    var steps: UInt64
    """The units charged."""

    def __init__(out self, chunk: Chunk):
        """Make an empty verdict.

        Args:
            chunk: The chunk.
        """
        self.chunk = chunk
        self.passed_end = chunk.start
        self.facts = List[Fact]()
        self.answers = List[Answer]()
        self.refused = List[Refusal]()
        self.stop = None
        self.steps = 0


def chunk_allowance[V: CheckView](v: V, chunk: Chunk) -> Budget:
    """Give a chunk its allowance: the canonical policy, a function of nothing but the policy (KC1.10, item 2).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        chunk: The chunk.

    Returns:
        `UInt64.MAX` steps.
    """
    return Budget(UInt64.MAX)


def check_chunk[V: CheckView](v: V, chunk: Chunk, budget: Budget, mut s: Scratch) -> ChunkVerdict:
    """Check the rows of a chunk in sequence order (KC1.9). Never raises.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        chunk: The rows.
        budget: The chunk's allowance.
        s: A scratch; reset first, so what an earlier user left cannot affect the result.

    Returns:
        The chunk's verdict.
    """
    var kept = ChunkVerdict(chunk)
    if chunk.end > v.top() or chunk.start > chunk.end:
        kept.stop = Refusal(RefusalKind.UNREADY, chunk.start, 0xFFFF, DETAIL_CHUNK, NO_OPERAND)
        return kept^
    s.reset()
    s.steps = budget.remaining
    var passing = True
    var facts_end = 0
    var answers_end = 0
    for seq in range(chunk.start, chunk.end):
        var refusal = Optional[Refusal](None)
        var mark = s.mark()
        var tag: UInt16 = 0xFFFF
        try:
            var where = v.locate(seq)
            var table = Int(where >> 32)
            if table == T_PROOF or table == T_CONTEXT:
                var run: Facts
                if table == T_PROOF:
                    tag = UInt16(v.proof_rule(UInt32(where & 0xFFFF_FFFF)))
                    run = check_proof_row(v, seq, s)
                else:
                    run = check_frame_row(v, seq, s)
                # The row passed: its facts join the chunk memo for later rows.
                for i in range(Int(run.fact_start), Int(run.fact_start + run.fact_count)):
                    var f = s.facts[i]
                    if s.chunk.get(UInt64(f.key.node), UInt64(f.key.signature)) == UInt64.MAX:
                        s.chunk.put(UInt64(f.key.node), UInt64(f.key.signature), UInt64(i))
            elif (table == T_DECL or table == T_THEORY or table == T_SEGMENT) and seq >= v.theory_mark():
                refusal = Refusal(RefusalKind.UNREADY, seq, tag, DETAIL_ANSWER, NO_OPERAND)
        except e:
            refusal = Refusal(e.kind, seq, tag, e.detail, e.operand)
        if refusal:
            s.truncate(mark)
            var r = refusal.value()
            if passing:
                passing = False
                kept.passed_end = seq
                facts_end = len(s.facts)
                answers_end = len(s.answers)
            if r.kind.stops():
                kept.stop = r
                break
            kept.refused.append(r)
        else:
            # The row-local temporaries go; the fact log and the chunk memo stay.
            var keep = s.mark()
            mark.facts = keep.facts
            mark.answers = keep.answers
            s.truncate(mark)
    if passing:
        kept.passed_end = chunk.end
        facts_end = len(s.facts)
        answers_end = len(s.answers)
    kept.steps = s.charged
    # The passing prefix's facts, each key once, in one exactly sized allocation.
    var n = 0
    for i in range(facts_end):
        var f = s.facts[i]
        if s.chunk.get(UInt64(f.key.node), UInt64(f.key.signature)) == UInt64(i):
            n += 1
    if n > 0:
        kept.facts = List[Fact](capacity=n)
        for i in range(facts_end):
            var f = s.facts[i]
            if s.chunk.get(UInt64(f.key.node), UInt64(f.key.signature)) == UInt64(i):
                kept.facts.append(f)
    if answers_end > 0:
        kept.answers = List[Answer](capacity=answers_end)
        for i in range(answers_end):
            kept.answers.append(s.answers[i])
    return kept^
