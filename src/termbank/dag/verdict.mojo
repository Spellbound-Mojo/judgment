"""The `Verdict`: the checker's report that a range of rows passed, the only way the watermark advances.

`termbank.dag` declares the type so that it can consume verdicts without
importing the kernel. Only `judgment_core`'s checker constructs one;
`scripts/check_layering.py` (`VERDICT_BUILDERS`) enforces this lexically,
and an alias or a `rebind` needs review. termbank, Store and the facade
never construct, edit or deserialize a verdict.
"""
from fp.effects import ThreadTransferable
from .ids import Seq
from .view import AnswerRow, DagView, FactRow

comptime VERDICT_ROWS: UInt8 = 0
"""A verdict of local checks: it advances the watermark."""
comptime VERDICT_THEORY: UInt8 = 1
"""A verdict of the theory pass: it advances the theory mark and carries snapshot answers."""


struct Verdict(Movable, ThreadTransferable):
    """Rows `[first, passed)` of one bank passed their local checks (`ROWS`) or were decided by the theory pass (`THEORY`); the row at `passed`, if below `end`, was refused."""

    var _bank: UInt64
    var _generation: UInt32
    var _kind: UInt8
    var _first: Seq
    var _end: Seq
    var _passed: Seq
    var _refusal: UInt32
    var _facts: List[FactRow]
    var _answers: List[AnswerRow]

    def __init__(out self, view: DagView, first: Seq, end: Seq, passed: Seq, refusal: UInt32,
                 var facts: List[FactRow], var answers: List[AnswerRow], kind: UInt8 = VERDICT_ROWS):
        """Report a checked chunk; only `judgment_core`'s checker calls this.

        Args:
            view: A view of the bank whose rows were checked.
            first: The chunk's first sequence number.
            end: The sequence number after the chunk.
            passed: The end of the passing prefix, `first ≤ passed ≤ end`.
            refusal: The refusal of the row at `passed`, `kind << 16 | detail` (KC1.5), when `passed < end`; otherwise ignored.
            facts: The facts that rows of `[first, passed)` established, in row order, each key once.
            answers: The snapshot answers they established, in row order, each key once.
            kind: `VERDICT_ROWS` (local checks: the watermark) or `VERDICT_THEORY` (the theory pass: the theory mark).
        """
        self._bank = view.bank()
        self._generation = view.generation()
        self._kind = kind
        self._first = first
        self._end = end
        self._passed = passed
        self._refusal = refusal
        self._facts = facts^
        self._answers = answers^

    @always_inline
    def kind(self) -> UInt8:
        """`VERDICT_ROWS` or `VERDICT_THEORY`.

        Returns:
            The kind.
        """
        return self._kind

    @always_inline
    def first(self) -> Seq:
        """The chunk's first sequence number.

        Returns:
            `first`.
        """
        return self._first

    @always_inline
    def end(self) -> Seq:
        """The sequence number after the chunk.

        Returns:
            `end`.
        """
        return self._end

    @always_inline
    def passed(self) -> Seq:
        """The end of the passing prefix.

        Returns:
            `passed`.
        """
        return self._passed

    def refusal(self) -> Optional[Tuple[Seq, UInt32]]:
        """The first row not passed and its refusal, `kind << 16 | detail` (KC1.5), when `passed < end`.

        Returns:
            The row and the refusal, or none.
        """
        if self._passed < self._end:
            return (self._passed, self._refusal)
        return None
