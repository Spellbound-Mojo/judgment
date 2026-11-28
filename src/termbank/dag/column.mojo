"""Chunked columns that never move, read without a lock.

A column is a sequence of chunks of `2^shift` entries. Each chunk is
allocated whole when the first entry in it is appended and is never
reallocated or moved. A full chunk below the verified rows may spill
(TD1.11): its directory entry becomes a tag naming its block, and its
memory is retired through the reader epochs and freed once no reader can
hold it. A reader finds chunk `k`
through a fixed top array of `2^top_bits` page addresses and a page of 256
chunk addresses. The writer stores every directory address once, with a
release store, before any row that uses it is published; a reader that
acquired the publication counter then reads entries with plain loads.
"""
from std.atomic import Atomic, Ordering
from std.memory import Pointer
from std.bit import count_leading_zeros
from std.sys import size_of
from ..errors import BankError, BankErrorKind
from .spill import MIN_BLOCK, SpillFile

comptime _Addr = Pointer[UInt64, MutUntrackedOrigin]
"""A pointer to a directory of addresses."""
comptime _WS_PAGES = 16
"""Top-directory pages of a workspace column."""


def charge(meter: _Addr, bytes: UInt64) raises BankError:
    """Charge `bytes` to a memory meter (words: charged, limit), or raise `LIMIT` and change nothing.

    Args:
        meter: The meter.
        bytes: The bytes about to be allocated.

    Raises:
        BankError: `LIMIT` when the charge would pass the limit.
    """
    var charged = meter[unsafe_offset=0]
    if bytes > meter[unsafe_offset=1] or charged > meter[unsafe_offset=1] - bytes:
        raise BankError(BankErrorKind.LIMIT, String("the bank's memory share of ", meter[unsafe_offset=1], " bytes is exhausted"))
    meter[unsafe_offset=0] = charged + bytes


def credit(meter: _Addr, bytes: UInt64):
    """Return `bytes` to a memory meter.

    Args:
        meter: The meter, or null.
        bytes: The bytes freed.
    """
    if Int(meter) != 0:
        meter[unsafe_offset=0] = meter[unsafe_offset=0] - min(bytes, meter[unsafe_offset=0])


@always_inline
def _addr_of[T: AnyType](p: Pointer[T, MutUntrackedOrigin]) -> UInt64:
    return UInt64(Int(p))


struct Column[dtype: DType, shift: Int, top_bits: Int](Movable):
    """A column of `Scalar[dtype]` entries in chunks of `2^shift`, with room for `2^(shift + 8 + top_bits)` entries.

    Parameters:
        dtype: The entry type.
        shift: The base-2 logarithm of a chunk's entries.
        top_bits: The base-2 logarithm of the top directory's pages.
    """

    comptime T = Scalar[Self.dtype]
    """The entry type."""
    comptime _P = Pointer[Self.T, MutUntrackedOrigin]
    comptime CHUNK = 1 << Self.shift
    """Entries per chunk."""
    comptime _MASK = UInt64(Self.CHUNK - 1)
    comptime LIMIT = UInt64(1) << UInt64(Self.shift + 8 + Self.top_bits)
    """The most entries the directory addresses."""

    var _chunks: List[List[Self.T]]
    """The chunks' owners; only the writer touches this list."""
    var _pages: List[List[UInt64]]
    """The directory pages' owners; only the writer touches this list."""
    var _top: List[UInt64]
    """The top directory: page addresses, 0 when absent; never reallocated."""
    var _top_ptr: _Addr
    """The top directory's address, fixed at construction."""
    var _len: UInt64
    """The entries the writer has appended."""
    var _tail: UInt64
    """The address of the chunk that holds entry `_len`, or 0 when it is not cached."""
    var _tail_chunk: UInt64
    """That chunk's number."""
    var _meter: _Addr
    """The bank's memory meter, words (charged, limit), or null: every chunk and page is charged before it is allocated."""
    var _spill: UInt64
    """The address of the bank's spill file and frame cache, or 0."""
    var _spilled: Int
    """Chunks spilled so far: chunks below it are tags in the directory."""
    var _retired: List[List[Self.T]]
    """Spilled chunks a reader may still hold, with the epochs at which they were retired."""
    var _retired_at: List[UInt64]
    var _ws: Bool
    """A workspace column (TD1.12): entries below `_base` read the parent's column, and own chunks grow from 2⁸."""
    var _base: UInt64
    """The parent prefix's length: the first entry this column stores."""
    var _under: UInt64
    """The address of the parent's column of the same field, or 0."""
    var _capacity: UInt64
    """Entries the allocated own chunks hold."""
    var _tail_lo: UInt64
    """The first local position of the cached tail chunk."""
    var _tail_hi: UInt64
    """The local position just past the cached tail chunk."""
    var _limit: UInt64
    """The most entries the directory addresses."""

    def __init__(out self, ws: Bool = False):
        """Make an empty column; it allocates only its top directory.

        Args:
            ws: For a workspace: a top directory of 16 pages, until `overlay` sets the column up.
        """
        self._chunks = List[List[Self.T]]()
        self._pages = List[List[UInt64]]()
        self._top = List[UInt64](length=_WS_PAGES if ws else 1 << Self.top_bits, fill=0)
        self._top_ptr = self._top.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._len = 0
        self._tail = 0
        self._tail_chunk = UInt64.MAX
        var null = 0
        self._meter = _Addr(unsafe_from_address=null)
        self._spill = 0
        self._spilled = 0
        self._retired = List[List[Self.T]]()
        self._retired_at = List[UInt64]()
        self._ws = False
        self._base = 0
        self._under = 0
        self._capacity = 0
        self._tail_lo = 0
        self._tail_hi = 0
        self._limit = Self.LIMIT

    def overlay(mut self, under: UInt64, base: UInt64):
        """Make this empty column a workspace column over the parent's column below `base`.

        Its own chunks hold 2⁸, 2⁹, … entries up to `2^shift`, then `2^shift` each, under a top directory of
        16 pages. Entry `i < base` reads the parent's column, whose entries below `base` never change.

        Args:
            under: The address of the parent's column of the same field.
            base: The parent prefix's length of this column.
        """
        self._ws = True
        self._under = under
        self._base = base
        self._len = base
        if len(self._top) != _WS_PAGES:
            self._top = List[UInt64](length=_WS_PAGES, fill=0)
            self._top_ptr = self._top.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._limit = base + UInt64(_WS_PAGES * 256 - (Self.shift - 8)) * UInt64(Self.CHUNK)

    @always_inline
    def base(self) -> UInt64:
        """The parent prefix's length: entries below it read the parent's column.

        Returns:
            0 in the base.
        """
        return self._base

    @staticmethod
    @always_inline
    def _locate_ws(j: UInt64) -> Tuple[UInt64, UInt64]:
        """The chunk and offset of local position `j` in a workspace column."""
        var v = j + 256
        var level = UInt64(63 - Int(count_leading_zeros(v)))
        if level < UInt64(Self.shift):
            return (level - 8, v - (UInt64(1) << level))
        return (UInt64(Self.shift - 8) + (v >> UInt64(Self.shift)) - 1, v & Self._MASK)

    @staticmethod
    @always_inline
    def _chunk_entries_ws(c: UInt64) -> UInt64:
        if c < UInt64(Self.shift - 8):
            return UInt64(1) << (c + 8)
        return UInt64(Self.CHUNK)

    @always_inline
    def _local_ptr(self, j: UInt64) -> Self._P:
        """The address of own local position `j`, resident."""
        var c: UInt64
        var off: UInt64
        if self._ws:
            (c, off) = Self._locate_ws(j)
        else:
            c = j >> UInt64(Self.shift)
            off = j & Self._MASK
        var page = self._top_ptr[unsafe_offset=Int(c >> 8)]
        var chunk = _Addr(unsafe_from_address=Int(page))[unsafe_offset=Int(c & 255)]
        return Self._P(unsafe_from_address=Int(chunk)).unsafe_offset(Int(off))

    @always_inline
    def contiguous(self) -> Bool:
        """Whether every chunk has `CHUNK` entries: a column that is not a workspace's overlay.

        Returns:
            True outside a workspace.
        """
        return not self._ws

    @always_inline
    def resident_ptr(self, i: UInt64) -> Self._P:
        """The address of resident entry `i` of a `contiguous` column; entries `i` to the end of its chunk follow it.

        Args:
            i: The position, below the published length.

        Returns:
            The address.
        """
        return self._local_ptr(i)

    @no_inline
    def _get_ws(self, i: UInt64) raises BankError -> Self.T:
        if i < self._base:
            return Pointer[Self, MutUntrackedOrigin](unsafe_from_address=Int(self._under))[].get(i)
        return self._local_ptr(i - self._base)[]

    @no_inline
    def _get_resident_ws(self, i: UInt64) -> Self.T:
        if i < self._base:
            return Pointer[Self, MutUntrackedOrigin](unsafe_from_address=Int(self._under))[].get_resident(i)
        return self._local_ptr(i - self._base)[]

    @always_inline
    def __len__(self) -> Int:
        """The writer's entry count.

        Returns:
            The entries appended so far.
        """
        return Int(self._len)

    @always_inline
    def length(self) -> UInt64:
        """The writer's entry count.

        Returns:
            The entries appended so far.
        """
        return self._len

    @always_inline
    def get(self, i: UInt64) raises BankError -> Self.T:
        """Read entry `i`, which the caller knows to be published or its own, inside an epoch.

        A resident chunk is read with a plain load; a spilled one through the
        bank's frame cache, which verifies the block before any byte is read.

        Args:
            i: The position, below the published length.

        Returns:
            The entry.

        Raises:
            BankError: `STORAGE` when a spilled block cannot be loaded or fails its digest.
        """
        if self._ws:
            return self._get_ws(i)
        var c = i >> UInt64(Self.shift)
        var page = self._top_ptr[unsafe_offset=Int(c >> 8)]
        var entry = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](_Addr(unsafe_from_address=Int(page)).unsafe_offset(Int(c & 255)))
        if (entry & 1) == 0:
            return Self._P(unsafe_from_address=Int(entry)).unsafe_offset(Int(i & Self._MASK))[]
        return self._spilled_get(entry, i)

    def prefetch(self, first: UInt64, end: UInt64, mut remaining: Int) raises BankError:
        """Warm at most `remaining` spilled pages of a published range inside an epoch.

        Args:
            first: The first published entry.
            end: One past the last published entry.
            remaining: Page-probe allowance, decremented even for cache hits.

        Raises:
            BankError: The same integrity or storage failure as a demand read.
        """
        # Workspace inheritance is intentionally left to ordinary reads.
        if self._ws or not self._spill:
            return
        var i = first
        while i < end and remaining > 0:
            var c = i >> UInt64(Self.shift)
            var page = self._top_ptr[unsafe_offset=Int(c >> 8)]
            var entry = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](_Addr(unsafe_from_address=Int(page)).unsafe_offset(Int(c & 255)))
            var next_chunk = (c + 1) << UInt64(Self.shift)
            if (entry & 1) == 0:
                i = min(end, next_chunk)
                continue
            var offset = (((entry >> 1) & 255) * UInt64(Self.CHUNK) + (i & Self._MASK)) * UInt64(size_of[Self.T]())
            remaining -= 1
            _ = Pointer[SpillFile, MutUntrackedOrigin](unsafe_from_address=Int(self._spill))[].load[DType.uint8](entry >> 9, offset)
            var advance = (UInt64(65536) - (offset & 65535)) // UInt64(size_of[Self.T]())
            i = min(end, min(next_chunk, i + advance))

    @always_inline
    def get_resident(self, i: UInt64) -> Self.T:
        """Read entry `i` of a column that never spills: the log, its checkpoints, the records and the annotations.

        Args:
            i: The position, below the published length.

        Returns:
            The entry.
        """
        if self._ws:
            return self._get_resident_ws(i)
        return self._local_ptr(i)[]

    @no_inline
    def _spilled_get(self, entry: UInt64, i: UInt64) raises BankError -> Self.T:
        var block = entry >> 9
        var index = (entry >> 1) & 255
        var offset = (index * UInt64(Self.CHUNK) + (i & Self._MASK)) * UInt64(size_of[Self.T]())
        return Pointer[SpillFile, MutUntrackedOrigin](unsafe_from_address=Int(self._spill))[].load[Self.dtype](block, offset)

    @always_inline
    def set(self, i: UInt64, value: Self.T):
        """Overwrite entry `i`; only the writer calls it, and only for an entry it has not published.

        Args:
            i: The position, from `base()` to below `length()`.
            value: The new entry.
        """
        self._local_ptr(i - self._base)[] = value

    def reserve(mut self, n: UInt64) raises BankError:
        """Allocate the chunks that `n` more entries need, so that appending them cannot fail.

        Args:
            n: The entries to come.

        Raises:
            BankError: `CAPACITY` when the column would exceed its directory.
        """
        if n > self._limit - self._len:
            raise BankError(BankErrorKind.CAPACITY, "column directory full")
        var end = self._len - self._base + n
        while self._capacity < end:
            self._add_chunk()

    def bind_spill(mut self, spill: UInt64):
        """Read spilled chunks through the bank's spill file and frame cache.

        Args:
            spill: The address of the bank's `SpillFile`.
        """
        self._spill = spill

    def spill_chunks(mut self, below: UInt64, epoch: UInt64) raises BankError -> UInt64:
        """Spill the full chunks wholly below entry `below`, in blocks of `MIN_BLOCK` bytes, never the tail chunk; only the writer calls it.

        Each chunk's directory entry becomes a tag `(block << 8 | index) << 1 | 1`, stored with a release store
        after the block is written, and its memory is retired with `epoch`; `reclaim` frees it.

        Args:
            below: The first entry that must stay resident.
            epoch: The current epoch.

        Returns:
            The bytes retired.

        Raises:
            BankError: `STORAGE` or `CAPACITY` from the spill file.
        """
        if self._ws:
            return 0
        var chunk_bytes = Self.CHUNK * size_of[Self.T]()
        var per = max(MIN_BLOCK // chunk_bytes, 1)
        var limit = min(Int(below >> UInt64(Self.shift)), len(self._chunks) - 1)
        var freed: UInt64 = 0
        ref file = Pointer[SpillFile, MutUntrackedOrigin](unsafe_from_address=Int(self._spill))[]
        while self._spilled + per <= limit:
            var raw = List[UInt8](capacity=per * chunk_bytes)
            for j in range(self._spilled, self._spilled + per):
                var bytes = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(self._chunks[j].unsafe_ptr()))
                for k in range(chunk_bytes):
                    raw.append(bytes[unsafe_offset=k])
            var block = UInt64(file.append(Span(raw)))
            for j in range(per):
                var c = self._spilled + j
                var page = _Addr(unsafe_from_address=Int(self._top[c >> 8]))
                Atomic[UInt64].store[ordering=Ordering.RELEASE](page.unsafe_offset(c & 255), (((block << 8) | UInt64(j)) << 1) | 1)
                var old = List[Self.T]()
                swap(old, self._chunks[c])
                self._retired.append(old^)
                self._retired_at.append(epoch)
                freed += UInt64(chunk_bytes)
            self._spilled += per
        return freed

    def reclaim(mut self, oldest: UInt64):
        """Free retired chunks that every reader slot has moved past, crediting the meter.

        Args:
            oldest: The oldest epoch a reader holds.
        """
        var i = 0
        while i < len(self._retired):
            if self._retired_at[i] < oldest:
                credit(self._meter, UInt64(len(self._retired[i]) * size_of[Self.T]()))
                _ = self._retired.pop(i)
                _ = self._retired_at.pop(i)
            else:
                i += 1

    def bind_meter(mut self, meter: _Addr):
        """Charge this column's allocations to a memory meter.

        Args:
            meter: Two words: the bytes charged, and the limit.
        """
        self._meter = meter

    def _add_chunk(mut self) raises BankError:
        var c = UInt64(len(self._chunks))
        var p = Int(c >> 8)
        var entries = Self._chunk_entries_ws(c) if self._ws else UInt64(Self.CHUNK)
        if Int(self._meter) != 0:
            var bytes = entries * UInt64(size_of[Self.T]()) + (UInt64(2048) if self._top[p] == 0 else UInt64(0))
            charge(self._meter, bytes)
        if self._top[p] == 0:
            var page = List[UInt64](length=256, fill=0)
            var addr = _addr_of(page.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]())
            self._pages.append(page^)
            Atomic[UInt64].store[ordering=Ordering.RELEASE](self._top_ptr.unsafe_offset(p), addr)
        var chunk = List[Self.T](length=Int(entries), fill=0)
        var addr = _addr_of(chunk.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]())
        self._chunks.append(chunk^)
        self._capacity += entries
        var page_ptr = _Addr(unsafe_from_address=Int(self._top[p]))
        Atomic[UInt64].store[ordering=Ordering.RELEASE](page_ptr.unsafe_offset(Int(c & 255)), addr)

    @always_inline
    def _tail_ptr(mut self) -> Self._P:
        """The address of entry `_len`, through the cached tail chunk."""
        var j = self._len - self._base
        if j < self._tail_lo or j >= self._tail_hi:
            var c: UInt64
            var off: UInt64
            if self._ws:
                (c, off) = Self._locate_ws(j)
            else:
                c = j >> UInt64(Self.shift)
                off = j & Self._MASK
            self._tail_chunk = c
            self._tail_lo = j - off
            self._tail_hi = self._tail_lo + (Self._chunk_entries_ws(c) if self._ws else UInt64(Self.CHUNK))
            self._tail = UInt64(Int(self._local_ptr(self._tail_lo)))
        return Self._P(unsafe_from_address=Int(self._tail)).unsafe_offset(Int(j - self._tail_lo))

    @always_inline
    def push(mut self, value: Self.T) raises BankError:
        """Append one entry.

        Args:
            value: The entry.

        Raises:
            BankError: `CAPACITY` when the column is full.
        """
        if self._len - self._base == self._capacity:
            self.reserve(1)
        self._tail_ptr()[] = value
        self._len += 1

    @always_inline
    def push_reserved(mut self, value: Self.T):
        """Append one entry whose chunk `reserve` has already allocated.

        Args:
            value: The entry.
        """
        self._tail_ptr()[] = value
        self._len += 1

    def truncate(mut self, n: UInt64):
        """Drop the entries from `n` on: entries never published, or a workspace's above its mark. Chunks stay allocated.

        Args:
            n: The new length, from `base()` to the current one.
        """
        if n < self._len:
            self._len = max(n, self._base)

    def bytes(self) -> UInt64:
        """The bytes of allocated chunks and directory pages.

        Returns:
            The resident bytes of this column.
        """
        var resident = 0
        for c in range(len(self._chunks)):
            resident += len(self._chunks[c])
        for c in range(len(self._retired)):
            resident += len(self._retired[c])
        return UInt64(resident) * UInt64(size_of[Self.T]()) + UInt64(len(self._pages)) * 2048 + UInt64(len(self._top)) * 8


comptime Col8 = Column[DType.uint8, 16, 8]
"""A row column of `UInt8`."""
comptime Col16 = Column[DType.uint16, 16, 8]
"""A row column of `UInt16`."""
comptime Col32 = Column[DType.uint32, 16, 8]
"""A row column of `UInt32`."""
comptime Col64 = Column[DType.uint64, 16, 8]
"""A row column of `UInt64`."""
comptime Ops32 = Column[DType.uint32, 18, 14]
"""An operand column of `UInt32`, with room for 2⁴⁰ entries."""
comptime Ops64 = Column[DType.uint64, 18, 14]
"""An operand column of `UInt64`, with room for 2⁴⁰ entries."""
comptime Bytes = Column[DType.uint8, 20, 12]
"""The pool's byte column, in 2²⁰-byte chunks, with room for 2⁴⁰ bytes."""
