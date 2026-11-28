"""Building `termbank.dag`'s `Verdict` from a chunk's result.

Only the checker constructs a `Verdict` (CG8; `VERDICT_BUILDERS` in
`scripts/check_layering.py` admits this directory). A `ROWS` verdict
covers the chunk's longest passing prefix and carries the facts its rows
established, each key once, in row order, and its per-type answers. The refusal code of the row at
the end of the prefix is `kind << 16 | detail` (KC1.5).
"""
from termbank.dag import DagView, FactRow, AnswerRow, Verdict, VERDICT_ROWS

from ..checker_base import Refusal
from ..checker_chunk import ChunkVerdict


def refusal_code(r: Refusal) -> UInt32:
    """Pack a refusal for a verdict.

    Args:
        r: The refusal.

    Returns:
        `kind << 16 | detail`.
    """
    return (UInt32(r.kind.code) << 16) | UInt32(r.detail)


def rows_verdict(view: DagView, result: ChunkVerdict) -> Verdict:
    """Make the `ROWS` verdict of a checked chunk (KC1.6, item 2).

    Args:
        view: A view of the bank the chunk was checked in.
        result: The chunk's result; its facts are copied into the verdict.

    Returns:
        The verdict, over `[chunk.start, chunk.end)` with the passing prefix `[chunk.start, passed_end)`.
    """
    var code: UInt32 = 0
    if result.passed_end < result.chunk.end:
        if len(result.refused) > 0 and result.refused[0].row == result.passed_end:
            code = refusal_code(result.refused[0])
        elif result.stop:
            code = refusal_code(result.stop.value())
    var facts = List[FactRow](capacity=len(result.facts))
    for f in result.facts:
        facts.append(FactRow(f.key.node, f.key.signature, f.type, f.home, f.scope, f.locals, f.sorts, f.flags, f.weight))
    var answers = List[AnswerRow](capacity=len(result.answers))
    for a in result.answers:
        answers.append(AnswerRow(a.kind, a.a, a.b, a.c, a.value, a.flags, a.weight))
    return Verdict(view, result.chunk.start, result.chunk.end, result.passed_end, code, facts^, answers^, VERDICT_ROWS)
