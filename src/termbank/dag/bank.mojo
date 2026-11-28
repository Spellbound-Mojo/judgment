"""The bank: its storage box, its one writer, its views and the verified watermark."""
from std.atomic import Atomic, Ordering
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
from .marks import submit_verdict
from .store import Prefix
from .workspace import Workspace, count_child


struct DagBank(Movable):
    """One bank of `termbank.dag`: a heap box of tables shared by its writer and its views."""

    var _store: ArcPointer[_DagStore]
    var _pending: List[Verdict]

    def __init__(out self, limits: DagLimits = DagLimits(), spill_path: String = "") raises BankError:
        """Make an empty bank; the kernel's bootstrap commits the core prefix.

        Args:
            limits: Capacity limits.
            spill_path: The private spill file, created on the first spill; empty to disable spilling.

        Raises:
            BankError: `LIMIT` when the memory share cannot hold the first allocations.
        """
        var token = mix64(UInt64(perf_counter_ns()) ^ 0x5DA6_0001)
        self._store = ArcPointer(_DagStore(token, limits, spill_path))
        # Mix the box's address in, so that two banks made in one nanosecond still differ.
        self._store[].token = token ^ UInt64(Int(Pointer(to=self._store[])))
        self._pending = List[Verdict]()

    def writer(mut self) raises BankError -> DagWriter:
        """Hand out the bank's one writer.

        Returns:
            The writer.

        Raises:
            BankError: `WORKSPACE` when the writer was already handed out.
        """
        if self._store[].writer_taken:
            raise BankError(BankErrorKind.WORKSPACE, "the bank's writer was already handed out")
        self._store[].writer_taken = True
        return DagWriter(self._store)

    def set_spill_path(mut self, path: String) raises BankError:
        """Choose the bank's private spill file before its first spill.

        The directory must exist. File creation is exclusive and deferred until data spills. All views and
        workspaces over this bank share the setting. Serialize this call with the bank's writer and other setters.

        Args:
            path: File to create; empty disables spilling before the first spill.

        Raises:
            BankError: `WORKSPACE` for relocation after file/cache activity; `STORAGE` for an invalid path.
        """
        self._store[].spill[].set_path(path, self._store[].limits.cache_bytes)

    def check_view(self) -> DagView:
        """A view up to `committed`, with the watermark as its citable bound: for the checker.

        Returns:
            The view.
        """
        return DagView(self._store, False)

    def verified_view(self) -> DagView:
        """A view that stops at the watermark: for sessions and callers.

        Returns:
            The view.
        """
        return DagView(self._store, True)

    def workspace(self, view: DagView) raises BankError -> Workspace:
        """A workspace over the view's citable prefix.

        Args:
            view: A view of this bank.

        Returns:
            The workspace.

        Raises:
            BankError: `WORKSPACE` for a view of another bank; `LIMIT` from the memory share.
        """
        ref s = self._store[]
        if view.bank() != s.token:
            raise BankError(BankErrorKind.WORKSPACE, "a workspace lies over a view of its own bank")
        var prefix = Prefix()
        prefix.seq = view.watermark()
        prefix.counts = view._citable_counts.copy()
        for k in range(len(prefix.lengths)):
            prefix.lengths[k] = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](s.pub_ptr.unsafe_offset(k))
        prefix.facts = view.facts()
        prefix.answers = view.answers()
        return Workspace(self._store, prefix, count_child(self._store))

    def reclaim(mut self):
        """Free spilled chunks and retired index memory that no reader can hold any more; a spill or a merge also
        does it. Call it from the writer's side, for example once readers have finished (TD1.10)."""
        self._store[].reclaim_all()

    def full_probes(self) -> UInt64:
        """Debug: index probes that found a segment without an empty slot; 0 when healthy.

        Returns:
            The count over every index of the bank.
        """
        return self._store[].full_probes()

    def committed(self) -> Seq:
        """The published sequence number.

        Returns:
            `committed`.
        """
        return self._store[].committed.load[ordering=Ordering.ACQUIRE]()

    def watermark(self) -> Seq:
        """The verified watermark.

        Returns:
            Every row below it passed its local check.
        """
        return self._store[].watermark

    def first_refusal(self) -> Optional[Tuple[Seq, UInt32]]:
        """The row at which the watermark stopped for good, and its refusal code.

        Returns:
            The refused row and code, or none.
        """
        if self._store[].refused:
            return (self._store[].refusal_seq, self._store[].refusal_code)
        return None

    def theory_mark(self) -> Seq:
        """The theory mark: declaration and theory rows below it are decided by the theory pass.

        Returns:
            The theory mark.
        """
        return self._store[].theory_mark

    def theory_refusal(self) -> Optional[Tuple[Seq, UInt32]]:
        """The row at which the theory mark stopped for good, and its refusal code.

        Returns:
            The refused row and code, or none.
        """
        if self._store[].theory_refused:
            return (self._store[].theory_refusal_seq, self._store[].theory_refusal_code)
        return None

    def bank(self) -> UInt64:
        """The bank's identity token.

        Returns:
            The token that its views and verdicts carry.
        """
        return self._store[].token

    def bytes_by_table(self) -> InlineArray[UInt64, 32]:
        """Resident bytes by table: columns at 0 to 12 (by tag; 11 `FACT`, 12 `ANSWER`), 13 the log, 14 the records; indexes at 16 + the same.

        Returns:
            The bytes.
        """
        return self._store[].bytes_by_table()

    def charged_bytes(self) -> UInt64:
        """The bytes charged to the bank's memory share (`DagLimits.memory_bytes`).

        Returns:
            The bytes.
        """
        return self._store[].charged_bytes()

    def resident_bytes(self) -> UInt64:
        """The bytes of the main allocated chunks and index segments.

        Returns:
            An estimate of resident bytes.
        """
        return self._store[].resident_bytes()

    # ================================================================= verdicts (TD1.5)

    def submit(mut self, var verdict: Verdict) raises BankError -> Seq:
        """Hand a verdict to the bank; its mark advances over every contiguous passing prefix.

        A `ROWS` verdict advances the watermark; a `THEORY` verdict advances
        the theory mark, below which declaration and theory rows are decided.
        Each mark keeps its own pending verdicts and its own first refusal.

        Args:
            verdict: A verdict computed against any view of this bank.

        Returns:
            The verdict's mark afterwards.

        Raises:
            BankError: `VERDICT`, changing nothing, for a verdict of another bank or of an unknown kind, out of
                `[mark, committed)`, overlapping a pending one, or after a refusal;
                `INTERNAL` when a fact or answer disagrees with a stored one, or names a row out of range.
        """
        return submit_verdict(self._store, self._pending, verdict^, 0)

    # ================================================================= spill hook (TD1.11)

    def spill_block(mut self, raw: Span[UInt8, _]) raises BankError -> Int:
        """Append a raw block to the spill file, keeping its SHA-256 in RAM; columns spill through `DagWriter.spill`.

        Args:
            raw: The block's raw bytes.

        Returns:
            The block's number.

        Raises:
            BankError: `STORAGE` or `CAPACITY`.
        """
        return self._store[].spill[].append(raw)

    def inject_annotation_fault(mut self, at: Int):
        """Test-only: make the next verdict's annotations raise `STORAGE` before appending the one at `at` (facts,
        then answers), once, as a spilled block that fails its digest would; -1 clears it.

        Args:
            at: The position.
        """
        self._store[].annotation_fault = at

    def index_read_backs(self) -> UInt64:
        """Spilled index runs read back, verified, for a merge so far (TD1.11), over every index.

        Returns:
            The count.
        """
        ref s = self._store[]
        return (s.pool_index.read_backs() + s.head_by_decl.read_backs() + s.node_index.read_backs()
                + s.local_index.read_backs() + s.ctx_index.read_backs() + s.hset_index.read_backs()
                + s.dset_index.read_backs() + s.decl_by_name.read_backs() + s.decl_by_position.read_backs()
                + s.thy_index.read_backs() + s.prf_index.read_backs() + s.fact_index.read_backs()
                + s.ans_index.read_backs())

    def spill_released_bytes(self) -> UInt64:
        """The spill file's bytes of dead index-run blocks freed so far (TD1.11): holes, on Linux.

        Returns:
            The count.
        """
        return self._store[].spill[].released_bytes()

    def spill_misses(self) -> UInt64:
        """The spilled sub-blocks read into cache frames so far (TD1.11): each a read and a digest check.

        Returns:
            The count.
        """
        return self._store[].spill[].misses()

    def read_spilled(self, block: Int, mut out: List[UInt8]) raises BankError:
        """Read a spilled block back and verify its digest before returning any byte.

        Args:
            block: The block's number.
            out: Receives the raw bytes.

        Raises:
            BankError: `STORAGE` for a short read, an unknown codec or a digest mismatch.
        """
        self._store[].spill[].read(block, out)
