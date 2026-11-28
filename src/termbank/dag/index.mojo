"""The segment-local, pre-sized open-addressing interning index.

A table's ids are divided into index segments of consecutive ids: segment
`k` holds `min(C₀ · 2^(g·k), C_max)` ids, with growth shift `g` (1 by default). Each segment has an open-addressing
table of `4 · cap / 3 + 1` slots of `UInt64` (a load of at most 3/4), allocated at its full size when
the segment opens, so it never grows and never rehashes under a reader.

A slot holds `fragment << 32 | id`, where the fragment is the low 32 bits
of the key; an empty slot holds the id `NONE`. A key's home slot is
`((key >> 32) · n) >> 32`, and probing is linear. Only the writer stores a
slot, with one atomic 64-bit store, before it publishes the row; readers
load slots atomically and ignore ids at or above their view's count.

The index never decides equality: a lookup walks the candidates of a key
with `start` and `next`, and the caller compares each candidate's row
exactly (G15).

A sealed segment gains a blocked Bloom filter of 10 bits per id over its
slots' fragments; a lookup skips a segment whose filter excludes the key's
fragment. Every four sealed segments merge into a *run*: their slot words
(`fragment << 32 | id`) sorted, 8 B each, with its own filter, and every
four runs of one tier merge into one of the next. The writer publishes the
runs as an immutable run set with one atomic pointer store, advances the
epoch, retires the replaced run set, runs, tables and filters with the
epoch it advanced from, and frees retired memory once every reader slot is
clear or holds a later epoch. A reader loads the run set, and reads runs and sealed tables,
only inside an epoch (`_DagStore.enter_epoch`). Under `weak_hash` every
fragment is 0, no filter excludes anything and a run is scanned whole:
slow, but correct.

A run whose ids lie below its table's cold count spills (TD1.11): its
entries and check words go to verified spill blocks, its filter and one
fence per 512 entries stay resident, and a lookup reads it through the
frame cache with the same candidates in the same order.
"""
from std.atomic import Atomic, Ordering
from std.collections import Array as InlineArray
from std.memory import Pointer
from ..errors import BankError, BankErrorKind
from ..hash import mix64
from .column import charge, credit
from .ids import NONE
from .spill import MIN_BLOCK, SpillFile


@always_inline
def _bloom_set(mut bits: List[UInt64], blocks: UInt64, fragment: UInt64):
    """Set a fragment's seven bits in its 512-bit block: TD1.10's filter, over the slot's 32-bit fragment."""
    var g = mix64(fragment + 1)
    var base = ((g & 0xFFFF_FFFF) * blocks) >> 32
    var a = (g >> 32) & 511
    var b = ((g >> 41) & 511) | 1
    for i in range(7):
        var bit = (a + UInt64(i) * b) & 511
        bits[Int(base * 8 + (bit >> 6))] |= UInt64(1) << (bit & 63)

comptime _Slots = Pointer[UInt64, MutUntrackedOrigin]


trait KeySource:
    """The key of a table's row by id, recomputed from the row (for a workspace's truncation, TD1.12)."""

    def key_of(self, id: UInt32) raises BankError -> UInt64:
        """The key the row was indexed under.

        Args:
            id: A row below the table's count.

        Returns:
            The key.

        Raises:
            BankError: `STORAGE` from reading the row.
        """
        ...


def _lower_bound(entries: _Slots, m: UInt64, target: UInt64) -> UInt64:
    """The first position of a sorted run whose entry is at least `target`.

    Fragments are uniform outside `weak_hash`, so interpolation narrows the
    range in a few steps; a small or degenerate range falls back to bisection.
    """
    var lo: UInt64 = 0
    var hi = m
    while hi - lo > 64:
        var a = entries[unsafe_offset=Int(lo)]
        var b = entries[unsafe_offset=Int(hi - 1)]
        if target <= a:
            return lo
        if target > b:
            return hi
        # Interpolate on the high 32 bits, the fragments; equal fragments make the guess the middle.
        var fa = a >> 32
        var fb = b >> 32
        var ft = target >> 32
        var guess: UInt64
        if fb > fa:
            guess = lo + ((ft - fa) * (hi - 1 - lo)) // (fb - fa)
        else:
            guess = (lo + hi) >> 1
        guess = max(lo + 1, min(guess, hi - 2))
        # Bracket the target around the guess with a small window, then narrow.
        var step: UInt64 = 32
        if entries[unsafe_offset=Int(guess)] < target:
            lo = guess + 1
            var probe = min(guess + step, hi - 1)
            while probe < hi - 1 and entries[unsafe_offset=Int(probe)] < target:
                lo = probe + 1
                step <<= 1
                probe = min(probe + step, hi - 1)
            hi = min(hi, probe + 1)
        else:
            hi = guess + 1
            var probe = guess - min(step, guess - lo)
            while probe > lo and entries[unsafe_offset=Int(probe)] >= target:
                hi = probe + 1
                step <<= 1
                probe = probe - min(step, probe - lo)
            lo = max(lo, probe)
    while lo < hi:
        var mid = (lo + hi) >> 1
        if entries[unsafe_offset=Int(mid)] < target:
            lo = mid + 1
        else:
            hi = mid
    return lo


@always_inline
def _bloom_excludes(addr: UInt64, blocks: UInt64, fragment: UInt64) -> Bool:
    """Whether the filter at `addr` (0: none yet) shows that no entry has this fragment."""
    if addr == 0:
        return False
    var bits = _Slots(unsafe_from_address=Int(addr))
    var g = mix64(fragment + 1)
    var base = ((g & 0xFFFF_FFFF) * blocks) >> 32
    var a = (g >> 32) & 511
    var b = ((g >> 41) & 511) | 1
    for i in range(7):
        var bit = (a + UInt64(i) * b) & 511
        if (bits[unsafe_offset=Int(base * 8 + (bit >> 6))] >> (bit & 63)) & 1 == 0:
            return True
    return False
comptime _MAX_SEGMENTS = 4200
"""Enough segments for 2³² ids at `C_max = 2²⁰`."""
comptime _RS_HEAD = 2
"""Run-set words before the runs: the segments covered, the run count."""
comptime _RS_RUN = 8
"""Run-set words per run: entries address, entry count, Bloom address, Bloom blocks, tier, check words' address, the
spilled blocks' numbers' address (0 while resident), the fences' address."""
comptime _PAGE: UInt64 = 512
"""Entries per page of a spilled run (4 KiB): one resident fence, its first entry, per page."""
comptime _RUNS_NOT_STARTED = -2
comptime _MERGE_FAN = 4
"""Sealed segments, or runs of one tier, merged at once (TD1.10's size tiers)."""
comptime _EMPTY: UInt64 = 0xFFFF_FFFF
"""An empty slot: fragment 0, id `NONE`."""
comptime _Checks = Pointer[UInt32, MutUntrackedOrigin]
"""Check words: the key's high 32 bits, beside each slot or run entry, compared before a row is read."""


@always_inline
def _check_of(key: UInt64) -> UInt32:
    return UInt32(key >> 32)


@always_inline
def _checks(addr: UInt64) -> _Checks:
    return _Checks(unsafe_from_address=Int(addr))


def _check_words(n: UInt64) -> List[UInt64]:
    """Room for `n` check words, two to a 64-bit word."""
    return List[UInt64](length=Int((n + 1) // 2), fill=0)


comptime _TOMB: UInt64 = 0xFFFF_FFFE
"""A slot whose row a failed call rolled back: not empty, so probes pass it; above every count, so lookups ignore
it; reusable by the writer's next insert."""


@fieldwise_init
struct Probe(ImplicitlyCopyable):
    """A position in the candidates of one key, newest segment first."""

    var key: UInt64
    """The key."""
    var segment: Int
    """The segment being probed, or -1 when every segment is done."""
    var slot: UInt64
    """The next slot to read in that segment."""
    var top: Int
    """The newest segment probed."""
    var empty: UInt64
    """The empty slot that ended the probe of the newest segment, or `UInt64.MAX`: where the writer inserts after a miss."""
    var covered: Int
    """Segments below this one are searched in the run set's runs, not in their tables."""
    var runset: UInt64
    """The run set loaded at the start, or 0."""
    var run: Int
    """The run being searched, newest first; `_RUNS_NOT_STARTED` before the runs."""
    var pos: UInt64
    """The next entry of that run, or `UInt64.MAX` before its Bloom filter and binary search."""
    var steps: UInt64
    """Slots probed in the current segment: at most its size, so a segment without an empty slot ends the probe."""

    @staticmethod
    def none() -> Self:
        """A probe that has not started.

        Returns:
            The probe.
        """
        return Self(0, -1, 0, -1, UInt64.MAX, 0, 0, -1, UInt64.MAX, 0)


struct SegmentIndex(Movable):
    """The index segments of one table."""

    var _blooms: List[List[UInt64]]
    """The sealed segments' Bloom filters' owners; only the writer touches this list."""
    var _bloom_dir: List[UInt64]
    """Each segment's Bloom filter address, 0 until it is sealed; never reallocated."""
    var _bloom_ptr: _Slots
    var _bloom_blocks: List[UInt64]
    """Each sealed segment's filter size in 512-bit blocks; written before its address is published."""
    var _bloom_blocks_ptr: _Slots
    var _owners: List[List[UInt64]]
    """The slot arrays' owners; only the writer touches this list."""
    var _chk_owners: List[List[UInt64]]
    """The check-word arrays' owners, one per opened segment, two words to a `UInt64`."""
    var _chk_dir: List[UInt64]
    """The check-word arrays' addresses, stored before their segment's slot array; never reallocated."""
    var _chk_ptr: _Slots
    var _dir: List[UInt64]
    """The slot arrays' addresses, 0 until opened; never reallocated."""
    var _dir_ptr: _Slots
    var _start: List[UInt64]
    """The first id of each segment; fixed at construction."""
    var _cap: List[UInt64]
    """The ids each segment holds; fixed at construction."""
    var _n: List[UInt64]
    """The slots of each segment; fixed at construction."""
    var _count: Int
    """The segments the writer has opened."""
    var _head: List[UInt64]
    """One word: the address of the current run set, 0 before the first merge; never reallocated."""
    var _head_ptr: _Slots
    var _epochs: _Slots
    """The bank's epoch table: the global epoch, then the reader slots."""
    var _nslots: Int
    var _covered: Int
    """Sealed segments merged into runs (the writer's copy of the current run set's count)."""
    var _runs: List[List[UInt64]]
    """The live runs' sorted entries, oldest first; only the writer touches this list."""
    var _run_checks: List[List[UInt64]]
    """Each run's check words, in its entries' order."""
    var _run_blooms: List[List[UInt64]]
    var _run_tiers: List[Int]
    var _run_spill: List[List[UInt64]]
    """Each run's spill block numbers, empty while it is resident (TD1.11's cold index runs)."""
    var _run_fences: List[List[UInt64]]
    """Each spilled run's fences: the first entry of every page; empty while it is resident."""
    var _run_counts: List[UInt64]
    """Each run's entry count."""
    var _run_ends: List[UInt64]
    """Each run's id bound: every id it holds is below it."""
    var _spill: UInt64
    """The bank's `SpillFile`'s address, or 0: where cold runs spill."""
    var _runset: List[UInt64]
    """The current run set's words."""
    var _retired: List[List[UInt64]]
    """Memory a reader may still use, with the epoch at which it was retired."""
    var _retired_at: List[UInt64]
    var _pending: List[List[UInt64]]
    """Memory the next run set replaces: retired by `_publish_runs` with the epoch it advances from."""
    var _pending_dead: List[List[UInt64]]
    """Spill blocks of runs read back for a merge: dead once the next run set is published."""
    var _dead: List[List[UInt64]]
    """Dead spill blocks, with the epoch that retired them: released (hole-punched) once no reader can hold it."""
    var _dead_at: List[UInt64]
    var _meter: _Slots
    """The bank's memory meter, or null."""
    var _max: Int
    """The segments laid out: `_MAX_SEGMENTS` in the base, fewer in a workspace."""
    var _merge: Bool
    """Whether sealed segments merge into runs: in the base, not in a workspace, whose truncation deletes slots."""
    var _hold: Bool
    """Merges are deferred while a call that may roll back appends (`hold`)."""
    var _tombs: Bool
    var _spare: List[List[UInt64]]
    """Slot arrays `reserve_to` allocated for segments not yet open, in order."""
    var _spare_chk: List[List[UInt64]]
    var _diag: List[UInt64]
    """Debug counters, never reallocated: probes that found a segment without an empty slot, the last such segment,
    and spilled runs read back for a merge."""
    var _diag_ptr: _Slots
    """Whether a rollback left tombstones: a workspace's truncation then rebuilds the segment it shifts in."""

    def __init__(out self, first: UInt32, most: UInt32, growth_shift: UInt8, epochs: _Slots, nslots: Int,
                 origin: UInt64 = 0, max_segments: Int = _MAX_SEGMENTS, merge: Bool = True):
        """Lay out the segments; none is allocated yet.

        Args:
            first: `C₀`, at least 1.
            most: `C_max`, at least `first`.
            growth_shift: Each segment holds `2^growth_shift` times the previous one's ids, up to `most`.
            epochs: The bank's epoch table: word 0 the global epoch, then `nslots` reader slots.
            nslots: The reader slots.
            origin: The first id: a workspace's prefix count (TD1.12), 0 in the base.
            max_segments: The segments to lay out.
            merge: Whether sealed segments merge into runs.
        """
        self._max = max_segments
        self._merge = merge
        self._hold = False
        self._tombs = False
        self._spare = List[List[UInt64]]()
        self._spare_chk = List[List[UInt64]]()
        self._diag = List[UInt64](length=3, fill=0)
        self._diag_ptr = self._diag.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._head = List[UInt64](length=1, fill=0)
        self._head_ptr = self._head.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._epochs = epochs
        self._nslots = nslots
        self._covered = 0
        self._runs = List[List[UInt64]]()
        self._run_checks = List[List[UInt64]]()
        self._run_blooms = List[List[UInt64]]()
        self._run_tiers = List[Int]()
        self._run_spill = List[List[UInt64]]()
        self._run_fences = List[List[UInt64]]()
        self._run_counts = List[UInt64]()
        self._run_ends = List[UInt64]()
        self._spill = 0
        self._runset = List[UInt64]()
        self._retired = List[List[UInt64]]()
        self._retired_at = List[UInt64]()
        self._pending = List[List[UInt64]]()
        self._pending_dead = List[List[UInt64]]()
        self._dead = List[List[UInt64]]()
        self._dead_at = List[UInt64]()
        var null = 0
        self._meter = _Slots(unsafe_from_address=null)
        self._blooms = List[List[UInt64]]()
        self._bloom_dir = List[UInt64](length=max_segments, fill=0)
        self._bloom_ptr = self._bloom_dir.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._bloom_blocks = List[UInt64](length=max_segments, fill=0)
        self._bloom_blocks_ptr = self._bloom_blocks.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._owners = List[List[UInt64]]()
        self._chk_owners = List[List[UInt64]]()
        self._chk_dir = List[UInt64](length=max_segments, fill=0)
        self._chk_ptr = self._chk_dir.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._dir = List[UInt64](length=max_segments, fill=0)
        self._dir_ptr = self._dir.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._start = List[UInt64](capacity=max_segments)
        self._cap = List[UInt64](capacity=max_segments)
        self._n = List[UInt64](capacity=max_segments)
        self._count = 0
        var start = origin
        var cap = UInt64(max(first, 1))
        var top = UInt64(max(most, first))
        for _ in range(max_segments):
            var c = min(cap, top)
            self._start.append(start)
            self._cap.append(c)
            self._n.append(c + c // 3 + 1)
            start += c
            if cap < top:
                cap <<= UInt64(max(growth_shift, 1))

    def capacity(self) -> UInt64:
        """The ids the segments can hold in all.

        Returns:
            The first id beyond the last segment.
        """
        return self._start[self._max - 1] + self._cap[self._max - 1]

    @always_inline
    def _segments_below(self, count: UInt64) -> Int:
        """The number of segments that hold an id below `count`."""
        var k = 0
        while k < self._max and self._start[k] < count:
            k += 1
        return k

    @always_inline
    def _home(self, k: Int, key: UInt64) -> UInt64:
        return ((key >> 32) * self._n[k]) >> 32

    @always_inline
    def _load(self, k: Int, i: UInt64) -> UInt64:
        var slots = _Slots(unsafe_from_address=Int(self._dir_ptr[unsafe_offset=k]))
        return Atomic[UInt64].load[ordering=Ordering.ACQUIRE](slots.unsafe_offset(Int(i)))

    def start(self, key: UInt64, count: UInt64) -> Probe:
        """Begin walking the candidates of a key among ids below `count`.

        Args:
            key: The key.
            count: The table's count in the caller's view.

        Returns:
            A probe at the home slot of the newest segment.
        """
        var k = self._segments_below(count) - 1
        var rs = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._head_ptr)
        var covered = 0
        if rs != 0:
            covered = Int(_Slots(unsafe_from_address=Int(rs))[unsafe_offset=0])
        var slot: UInt64 = 0
        var segment = k if k >= covered else -1
        if segment >= 0:
            slot = self._home(segment, key)
        return Probe(key, segment, slot, k, UInt64.MAX, covered, rs, _RUNS_NOT_STARTED, UInt64.MAX, 0)

    def next(self, mut probe: Probe, count: UInt64) raises BankError -> UInt32:
        """Find the next candidate: an id below `count` whose slot's fragment matches the key.

        A spilled run gives the same candidates, in the same order, as it
        did resident: its fences locate the page where the key's entries
        begin, and its entries and check words are read through the
        verified frame cache (TD1.11).

        Args:
            probe: The walk so far; advanced past the candidate.
            count: The table's count in the caller's view.

        Returns:
            The candidate's id, or `NONE` when no candidate remains.

        Raises:
            BankError: `STORAGE` when a spilled run's block cannot be read or fails its digest.
        """
        var fragment = probe.key & 0xFFFF_FFFF
        var check = _check_of(probe.key)
        while probe.segment >= probe.covered and probe.segment >= 0:
            var k = probe.segment
            var n = self._n[k]
            var i = probe.slot
            while probe.steps < n:
                var s = self._load(k, i)
                var id = s & 0xFFFF_FFFF
                if id == UInt64(NONE):
                    if k == probe.top and probe.empty == UInt64.MAX:
                        probe.empty = i
                    break
                if id == _TOMB and k == probe.top and probe.empty == UInt64.MAX:
                    probe.empty = i
                var at = i
                i += 1
                if i == n:
                    i = 0
                probe.steps += 1
                # The check word was stored before the slot's release store that this load acquired.
                if (s >> 32) == fragment and id < count and _checks(self._chk_ptr[unsafe_offset=k])[unsafe_offset=Int(at)] == check:
                    probe.slot = i
                    return UInt32(id)
            if probe.steps == n:
                # A segment without an empty slot: impossible at a load of at most 3/4 unless stale slots built
                # up. Counted, so that a test or a CAPACITY can say which segment it was.
                _ = Atomic[UInt64].fetch_add(self._diag_ptr, 1)
                Atomic[UInt64].store[ordering=Ordering.RELAXED](self._diag_ptr.unsafe_offset(1), UInt64(k))
            probe.segment = k - 1
            while probe.segment >= probe.covered and probe.segment >= 0 and self._excludes(probe.segment, fragment):
                probe.segment -= 1
            probe.steps = 0
            if probe.segment >= probe.covered and probe.segment >= 0:
                probe.slot = self._home(probe.segment, probe.key)
        if probe.runset == 0:
            return NONE
        var rs = _Slots(unsafe_from_address=Int(probe.runset))
        if probe.run == _RUNS_NOT_STARTED:
            probe.run = Int(rs[unsafe_offset=1]) - 1
            probe.pos = UInt64.MAX
        while probe.run >= 0:
            var w = _RS_HEAD + _RS_RUN * probe.run
            var m = rs[unsafe_offset=w + 1]
            if probe.pos == UInt64.MAX and _bloom_excludes(rs[unsafe_offset=w + 2], rs[unsafe_offset=w + 3], fragment):
                probe.run -= 1
                continue
            var spilled = rs[unsafe_offset=w + 6]
            if spilled != 0:
                var blocks = _Slots(unsafe_from_address=Int(spilled))
                if probe.pos == UInt64.MAX:
                    probe.pos = self._spilled_lower_bound(blocks, _Slots(unsafe_from_address=Int(rs[unsafe_offset=w + 7])), m,
                                                          fragment << 32)
                while probe.pos < m:
                    var e = self._spilled[DType.uint64](blocks, probe.pos * 8)
                    if (e >> 32) != fragment:
                        break
                    probe.pos += 1
                    if (e & 0xFFFF_FFFF) < count and self._spilled[DType.uint32](blocks, m * 8 + (probe.pos - 1) * 4) == check:
                        return UInt32(e & 0xFFFF_FFFF)
                probe.run -= 1
                probe.pos = UInt64.MAX
                continue
            var entries = _Slots(unsafe_from_address=Int(rs[unsafe_offset=w]))
            var checks = _checks(rs[unsafe_offset=w + 5])
            if probe.pos == UInt64.MAX:
                probe.pos = _lower_bound(entries, m, fragment << 32)
            while probe.pos < m:
                var e = entries[unsafe_offset=Int(probe.pos)]
                if (e >> 32) != fragment:
                    break
                probe.pos += 1
                if (e & 0xFFFF_FFFF) < count and checks[unsafe_offset=Int(probe.pos - 1)] == check:
                    return UInt32(e & 0xFFFF_FFFF)
            probe.run -= 1
            probe.pos = UInt64.MAX
        return NONE

    @always_inline
    def _spilled[dtype: DType](self, blocks: _Slots, byte: UInt64) raises BankError -> Scalar[dtype]:
        # A spilled run's bytes are its entries (8 bytes each) then its check words (4 bytes each), in blocks of
        # `MIN_BLOCK` bytes; an entry or a check word never straddles a block or a sub-block.
        return Pointer[SpillFile, MutUntrackedOrigin](unsafe_from_address=Int(self._spill))[].load[dtype](
            blocks[unsafe_offset=Int(byte // UInt64(MIN_BLOCK))], byte % UInt64(MIN_BLOCK))

    def _spilled_lower_bound(self, blocks: _Slots, fences: _Slots, m: UInt64, target: UInt64) raises BankError -> UInt64:
        """The first position of a spilled run whose entry is at least `target`, or `m`: `_lower_bound`'s answer.

        Fence `p` is entry `p · _PAGE`. The first page whose fence is at
        least `target` bounds the answer; it lies in the page before it,
        after that page's first entry, which is below `target`.
        """
        var pages = (m + _PAGE - 1) // _PAGE
        var lo: UInt64 = 0
        var hi = pages
        while lo < hi:
            var mid = (lo + hi) >> 1
            if fences[unsafe_offset=Int(mid)] < target:
                lo = mid + 1
            else:
                hi = mid
        if lo == 0:
            return 0
        var l = (lo - 1) * _PAGE + 1
        var h = min(lo * _PAGE, m)
        while l < h:
            var mid = (l + h) >> 1
            if self._spilled[DType.uint64](blocks, mid * 8) < target:
                l = mid + 1
            else:
                h = mid
        return l

    def bind_spill(mut self, spill: UInt64):
        """Spill cold runs to the bank's spill file, and read them through its frame cache.

        Args:
            spill: The address of the bank's `SpillFile`.
        """
        self._spill = spill

    def spill_runs(mut self, below: UInt64) raises BankError -> UInt64:
        """Spill every resident run whose ids all lie below `below`: its entries and check words go to spill blocks;
        its Bloom filter and one fence per page stay resident. Only the writer calls it, with the writers' mutex
        where `submit` also inserts. A new run set is published; the old one and the runs' arrays are retired with
        the epoch, so a reader that loaded the old run set reads the resident arrays until it leaves.

        Args:
            below: The table's cold bound: the count below the verified watermark, or the hot window's start.

        Returns:
            The bytes retired.

        Raises:
            BankError: `STORAGE` or `CAPACITY` from the spill file, `LIMIT` from the memory meter. Runs spilled
                before the failure are published; the rest stay resident.
        """
        if self._spill == 0 or not self._merge or self._hold:
            return 0
        var retired: UInt64 = 0
        var changed = False
        try:
            for r in range(len(self._runs)):
                if len(self._run_spill[r]) > 0 or self._run_ends[r] > below or len(self._runs[r]) == 0:
                    continue
                var m = UInt64(len(self._runs[r]))
                var pages = (m + _PAGE - 1) // _PAGE
                var total = m * 12
                var nblocks = (total + UInt64(MIN_BLOCK) - 1) // UInt64(MIN_BLOCK)
                var charged = (pages + nblocks) * 8
                self._charge(charged)
                var fences = List[UInt64](capacity=Int(pages))
                for p in range(Int(pages)):
                    fences.append(self._runs[r][p * Int(_PAGE)])
                var eb = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(self._runs[r].unsafe_ptr()))
                var cb = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(self._run_checks[r].unsafe_ptr()))
                var blocks = List[UInt64](capacity=Int(nblocks))
                var buf = List[UInt8](capacity=MIN_BLOCK)
                var at: UInt64 = 0
                try:
                    while at < total:
                        buf.clear()
                        var end = min(at + UInt64(MIN_BLOCK), total)
                        for g in range(Int(at), Int(end)):
                            buf.append(eb[unsafe_offset=g] if UInt64(g) < m * 8 else cb[unsafe_offset=g - Int(m * 8)])
                        blocks.append(UInt64(Pointer[SpillFile, MutUntrackedOrigin](unsafe_from_address=Int(self._spill))[].append(Span(buf))))
                        at = end
                except e:
                    # The run stays resident; blocks already appended are never read.
                    credit(self._meter, charged)
                    raise e^
                retired += UInt64(len(self._runs[r]) + len(self._run_checks[r])) * 8
                var old = List[UInt64]()
                swap(old, self._runs[r])
                self._replace(old^)
                var old_chk = List[UInt64]()
                swap(old_chk, self._run_checks[r])
                self._replace(old_chk^)
                self._run_spill[r] = blocks^
                self._run_fences[r] = fences^
                changed = True
        except e:
            if changed:
                self._publish_runs()
            raise e^
        if changed:
            self._publish_runs()
        return retired

    def _materialize(mut self, r: Int) raises BankError:
        """Read a spilled run back, verifying every block, before a merge reads it; it is resident again. On a
        failure it stays spilled and its charge is credited back."""
        if len(self._run_spill[r]) == 0:
            return
        var m = self._run_counts[r]
        var charged = m * 8 + ((m + 1) // 2) * 8
        self._charge(charged)
        var entries = List[UInt64](length=Int(m), fill=0)
        var checks = _check_words(m)
        var eb = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(entries.unsafe_ptr()))
        var cb = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(checks.unsafe_ptr()))
        var buf = List[UInt8]()
        var at: UInt64 = 0
        try:
            for b in self._run_spill[r]:
                Pointer[SpillFile, MutUntrackedOrigin](unsafe_from_address=Int(self._spill))[].read(Int(b), buf)
                for i in range(len(buf)):
                    var g = at + UInt64(i)
                    if g < m * 8:
                        eb[unsafe_offset=Int(g)] = buf[i]
                    elif g < m * 12:
                        cb[unsafe_offset=Int(g - m * 8)] = buf[i]
                at += UInt64(len(buf))
            if at != m * 12:
                raise BankError(BankErrorKind.STORAGE, "a spilled index run has the wrong length")
        except e:
            credit(self._meter, charged)
            raise e^
        self._runs[r] = entries^
        self._run_checks[r] = checks^
        _ = Atomic[UInt64].fetch_add(self._diag_ptr.unsafe_offset(2), 1)
        var blocks = List[UInt64]()
        swap(blocks, self._run_spill[r])
        self._pending_dead.append(blocks^)
        var fences = List[UInt64]()
        swap(fences, self._run_fences[r])
        self._replace(fences^)

    def bind_meter(mut self, meter: _Slots):
        """Charge this index's allocations to a memory meter.

        Args:
            meter: Two words: the bytes charged, and the limit.
        """
        self._meter = meter

    def _charge(self, bytes: UInt64) raises BankError:
        if Int(self._meter) != 0:
            charge(self._meter, bytes)

    def reserve_to(mut self, id: UInt32) raises BankError:
        """Allocate, and charge, the slot arrays and filters that ids up to `id` need, without opening a segment:
        `prepare` opens them, in order, as ids reach them. A call that writes many rows reserves first, so that a
        `LIMIT` comes before anything is written, and no segment is sealed before its ids are in it.

        Args:
            id: The last id to come.

        Raises:
            BankError: `LIMIT` when the bank's memory share cannot hold them.
        """
        var k = self._count + len(self._spare)
        while k < self._max and self._start[k] <= UInt64(id):
            self._charge(self._n[k] * 12 + (max((self._cap[k - 1] * 10 + 511) // 512, 1) * 64 if k > 0 else 0))
            self._spare.append(List[UInt64](length=Int(self._n[k]), fill=_EMPTY))
            self._spare_chk.append(_check_words(self._n[k]))
            k += 1

    def prepare(mut self, id: UInt32) raises BankError:
        """Open the segment of `id` if the writer has not yet opened it; ids arrive in increasing order.

        Args:
            id: The id about to be inserted.

        Raises:
            BankError: `LIMIT` when the bank's memory share cannot hold a new segment or run.
        """
        while self._count < self._max and self._start[self._count] <= UInt64(id):
            var slots: List[UInt64]
            var chk: List[UInt64]
            if len(self._spare) > 0:
                slots = self._spare.pop(0)  # reserved and charged by `reserve_to`
                chk = self._spare_chk.pop(0)
            else:
                self._charge(self._n[self._count] * 12 + (max((self._cap[self._count - 1] * 10 + 511) // 512, 1) * 64 if self._count > 0 else 0))
                slots = List[UInt64](length=Int(self._n[self._count]), fill=_EMPTY)
                chk = _check_words(self._n[self._count])
            if self._count > 0:
                self._seal(self._count - 1)
            var chk_addr = UInt64(Int(chk.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
            self._chk_owners.append(chk^)
            Atomic[UInt64].store[ordering=Ordering.RELEASE](self._chk_ptr.unsafe_offset(self._count), chk_addr)
            var addr = UInt64(Int(slots.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
            self._owners.append(slots^)
            Atomic[UInt64].store[ordering=Ordering.RELEASE](self._dir_ptr.unsafe_offset(self._count), addr)
            self._count += 1
            self._maybe_merge()

    def _seal(mut self, k: Int):
        """Build a sealed segment's Bloom filter from its slots' fragments and publish it."""
        var n = self._n[k]
        var blocks = max((self._cap[k] * 10 + 511) // 512, 1)
        var bits = List[UInt64](length=Int(blocks * 8), fill=0)
        var slots = _Slots(unsafe_from_address=Int(self._dir_ptr[unsafe_offset=k]))
        for i in range(Int(n)):
            var s = slots[unsafe_offset=i]
            if (s & 0xFFFF_FFFF) < _TOMB:
                _bloom_set(bits, blocks, s >> 32)
        var addr = UInt64(Int(bits.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
        self._blooms.append(bits^)
        self._bloom_blocks_ptr[unsafe_offset=k] = blocks
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self._bloom_ptr.unsafe_offset(k), addr)

    @always_inline
    def _excludes(self, k: Int, fragment: UInt64) -> Bool:
        """Whether segment `k`'s Bloom filter, once published, shows that no entry has this fragment."""
        var addr = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._bloom_ptr.unsafe_offset(k))
        return _bloom_excludes(addr, self._bloom_blocks_ptr[unsafe_offset=k], fragment)

    # ================================================================= runs (TD1.10)

    def _maybe_merge(mut self) raises BankError:
        """Merge four sealed segments into a tier-0 run, then four runs of a tier into one of the next, and publish the new run set."""
        var sealed = self._count - 1
        if not self._merge or self._hold or sealed - self._covered < _MERGE_FAN:
            return
        # Charge the new run and its filter before building it; merged memory is credited when freed.
        var count: UInt64 = 0
        for k in range(self._covered, self._covered + _MERGE_FAN):
            var slots = _Slots(unsafe_from_address=Int(self._dir_ptr[unsafe_offset=k]))
            for i in range(Int(self._n[k])):
                if (slots[unsafe_offset=i] & 0xFFFF_FFFF) < _TOMB:
                    count += 1
        self._charge(count * 12 + max((count * 10 + 511) // 512, 1) * 64)
        # Sort (entry, check) pairs by entry, carrying each check word along.
        var pairs = List[UInt128](capacity=Int(count))
        for k in range(self._covered, self._covered + _MERGE_FAN):
            var slots = _Slots(unsafe_from_address=Int(self._dir_ptr[unsafe_offset=k]))
            var chk = _checks(self._chk_ptr[unsafe_offset=k])
            for i in range(Int(self._n[k])):
                var e = slots[unsafe_offset=i]
                if (e & 0xFFFF_FFFF) < _TOMB:
                    pairs.append((UInt128(e) << 32) | UInt128(chk[unsafe_offset=i]))
            var old_slots = List[UInt64]()
            swap(old_slots, self._owners[k])
            self._replace(old_slots^)
            var old_chk = List[UInt64]()
            swap(old_chk, self._chk_owners[k])
            self._replace(old_chk^)
            var old_bloom = List[UInt64]()
            swap(old_bloom, self._blooms[k])
            self._replace(old_bloom^)
        sort(pairs)
        var entries = List[UInt64](capacity=Int(count))
        var checks = _check_words(count)
        var cp = _checks(UInt64(Int(checks.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]())))
        for j in range(len(pairs)):
            entries.append(UInt64(pairs[j] >> 32))
            cp[unsafe_offset=j] = UInt32(pairs[j] & 0xFFFF_FFFF)
        _ = pairs^
        self._covered += _MERGE_FAN
        self._push_run(entries^, checks^, 0, self._start[self._covered])
        try:
            while len(self._runs) >= _MERGE_FAN:
                var last = len(self._runs) - 1
                var tier = self._run_tiers[last]
                var same = True
                for j in range(_MERGE_FAN):
                    same = same and self._run_tiers[last - j] == tier
                if not same:
                    break
                for j in range(_MERGE_FAN):
                    self._materialize(last - j)
                var end = self._run_ends[last]
                var total: UInt64 = 0
                for j in range(_MERGE_FAN):
                    total += UInt64(len(self._runs[last - j]))
                self._charge(total * 12 + max((total * 10 + 511) // 512, 1) * 64)
                # A linear merge of the four sorted runs, each entry with its check word.
                var merged = List[UInt64](capacity=Int(total))
                var merged_checks = _check_words(total)
                var mc = _checks(UInt64(Int(merged_checks.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]())))
                var at = InlineArray[Int, _MERGE_FAN](fill=0)
                var out = 0
                while out < Int(total):
                    var best = -1
                    var best_e = UInt64.MAX
                    for j in range(_MERGE_FAN):
                        var r = last - j
                        if at[j] < len(self._runs[r]) and (best < 0 or self._runs[r][at[j]] < best_e):
                            best = j
                            best_e = self._runs[r][at[j]]
                    var rr = last - best
                    merged.append(best_e)
                    mc[unsafe_offset=out] = _checks(UInt64(Int(self._run_checks[rr].unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]())))[unsafe_offset=at[best]]
                    at[best] += 1
                    out += 1
                for _ in range(_MERGE_FAN):
                    var run = self._runs.pop()
                    var bloom = self._run_blooms.pop()
                    var chk = self._run_checks.pop()
                    _ = self._run_tiers.pop()
                    _ = self._run_counts.pop()
                    _ = self._run_ends.pop()
                    var blocks = self._run_spill.pop()
                    var fences = self._run_fences.pop()
                    self._replace(run^)
                    self._replace(bloom^)
                    self._replace(chk^)
                    self._replace(blocks^)
                    self._replace(fences^)
                self._push_run(merged^, merged_checks^, tier + 1, end)
        except e:
            # A read-back or a charge failed: the runs merged so far, and any read back, are complete and equal to
            # what they replace, so the run set that names them is published before the error propagates.
            self._publish_runs()
            raise e^
        self._publish_runs()

    def _publish_runs(mut self):
        """Publish the new run set, advance the epoch, and retire the old run set and what it alone named with the
        epoch the advance started from: a reader that loaded the old run set entered at or before it, so nothing it
        can hold is freed before it leaves, however long the writer took to build the new one."""
        var words = List[UInt64](length=_RS_HEAD + _RS_RUN * len(self._runs), fill=0)
        words[0] = UInt64(self._covered)
        words[1] = UInt64(len(self._runs))
        for r in range(len(self._runs)):
            var w = _RS_HEAD + _RS_RUN * r
            words[w] = UInt64(Int(self._runs[r].unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
            words[w + 1] = UInt64(len(self._runs[r]))
            words[w + 2] = UInt64(Int(self._run_blooms[r].unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
            words[w + 3] = UInt64(len(self._run_blooms[r]) // 8)
            words[w + 4] = UInt64(self._run_tiers[r])
            words[w + 5] = UInt64(Int(self._run_checks[r].unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
            words[w + 1] = self._run_counts[r]
            if len(self._run_spill[r]) > 0:
                words[w] = 0
                words[w + 5] = 0
                words[w + 6] = UInt64(Int(self._run_spill[r].unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
                words[w + 7] = UInt64(Int(self._run_fences[r].unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
        var addr = UInt64(Int(words.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
        swap(words, self._runset)
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self._head_ptr, addr)
        var epoch = Atomic[UInt64].fetch_add(self._epochs, 1)
        self._retire(words^, epoch)
        while len(self._pending) > 0:
            self._retire(self._pending.pop(), epoch)
        while len(self._pending_dead) > 0:
            self._dead.append(self._pending_dead.pop())
            self._dead_at.append(epoch)
        self._reclaim()

    def _push_run(mut self, var entries: List[UInt64], var checks: List[UInt64], tier: Int, end: UInt64):
        var blocks = max((UInt64(len(entries)) * 10 + 511) // 512, 1)
        var bits = List[UInt64](length=Int(blocks * 8), fill=0)
        for e in entries:
            _bloom_set(bits, blocks, e >> 32)
        self._run_counts.append(UInt64(len(entries)))
        self._runs.append(entries^)
        self._run_checks.append(checks^)
        self._run_blooms.append(bits^)
        self._run_tiers.append(tier)
        self._run_ends.append(end)
        self._run_spill.append(List[UInt64]())
        self._run_fences.append(List[UInt64]())

    def _replace(mut self, var memory: List[UInt64]):
        # Memory the next published run set no longer names: retired when it is published.
        if len(memory) > 0:
            self._pending.append(memory^)

    def _retire(mut self, var memory: List[UInt64], epoch: UInt64):
        if len(memory) == 0:
            return
        self._retired.append(memory^)
        self._retired_at.append(epoch)

    def _reclaim(mut self):
        """Free retired memory that every reader slot has moved past."""
        var oldest = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._epochs)
        for i in range(self._nslots):
            var e = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._epochs.unsafe_offset(1 + i))
            if e != 0 and e - 1 < oldest:
                oldest = e - 1
        var kept = 0
        for i in range(len(self._retired)):
            if self._retired_at[i] < oldest:
                credit(self._meter, UInt64(len(self._retired[i])) * 8)
            else:
                self._retired.swap_elements(kept, i)
                self._retired_at[kept] = self._retired_at[i]
                kept += 1
        self._retired.shrink(kept)
        self._retired_at.shrink(kept)
        # Dead spill blocks no reader can reach any more: free their disk space (TD1.11).
        kept = 0
        for i in range(len(self._dead)):
            if self._dead_at[i] < oldest:
                for b in self._dead[i]:
                    Pointer[SpillFile, MutUntrackedOrigin](unsafe_from_address=Int(self._spill))[].release(b)
                credit(self._meter, UInt64(len(self._dead[i])) * 8)
            else:
                self._dead.swap_elements(kept, i)
                self._dead_at[kept] = self._dead_at[i]
                kept += 1
        self._dead.shrink(kept)
        self._dead_at.shrink(kept)

    def insert_probed(mut self, probe: Probe, id: UInt32) raises BankError:
        """Insert a new row's id after a miss, at the empty slot that ended the probe when it lies in the id's segment (one probe per miss).

        Args:
            probe: The finished probe of the miss, with the row's key.
            id: The row's id, the largest so far.

        Raises:
            BankError: `LIMIT` as `prepare`.
        """
        self.prepare(id)
        var k = self._count - 1
        while k > 0 and self._start[k] > UInt64(id):
            k -= 1
        if probe.top == k and probe.empty != UInt64.MAX:
            var slots = _Slots(unsafe_from_address=Int(self._dir_ptr[unsafe_offset=k]))
            _checks(self._chk_ptr[unsafe_offset=k])[unsafe_offset=Int(probe.empty)] = _check_of(probe.key)
            Atomic[UInt64].store[ordering=Ordering.RELEASE](slots.unsafe_offset(Int(probe.empty)),
                ((probe.key & 0xFFFF_FFFF) << 32) | UInt64(id))
            return
        self.insert(probe.key, id)

    def insert(mut self, key: UInt64, id: UInt32) raises BankError:
        """Insert a new row's id, which is the largest so far; only the writer calls it, before publishing.

        Args:
            key: The row's key.
            id: The row's id.

        Raises:
            BankError: `LIMIT` as `prepare`.
        """
        self.prepare(id)
        var k = self._count - 1
        while k > 0 and self._start[k] > UInt64(id):
            k -= 1
        var n = self._n[k]
        var i = self._home(k, key)
        var slots = _Slots(unsafe_from_address=Int(self._dir_ptr[unsafe_offset=k]))
        var probes: UInt64 = 0
        while (slots[unsafe_offset=Int(i)] & 0xFFFF_FFFF) != UInt64(NONE) and (slots[unsafe_offset=Int(i)] & 0xFFFF_FFFF) != _TOMB:
            i += 1
            if i == n:
                i = 0
            probes += 1
            if probes == n:
                _ = Atomic[UInt64].fetch_add(self._diag_ptr, 1)
                Atomic[UInt64].store[ordering=Ordering.RELAXED](self._diag_ptr.unsafe_offset(1), UInt64(k))
                raise BankError(BankErrorKind.CAPACITY, String("index segment ", k, " (ids ", self._start[k], " to ",
                                self._start[k] + self._cap[k], ", ", n, " slots) has no empty slot"))
        _checks(self._chk_ptr[unsafe_offset=k])[unsafe_offset=Int(i)] = _check_of(key)
        Atomic[UInt64].store[ordering=Ordering.RELEASE](slots.unsafe_offset(Int(i)), ((key & 0xFFFF_FFFF) << 32) | UInt64(id))

    def reclaim(mut self):
        """Free retired memory that every reader slot has moved past (the writer also does it at each merge)."""
        self._reclaim()

    def full_probes(self) -> UInt64:
        """Probes that found a segment without an empty slot; 0 unless stale slots built up (debug).

        Returns:
            The count.
        """
        return Atomic[UInt64].load[ordering=Ordering.RELAXED](self._diag_ptr)

    def read_backs(self) -> UInt64:
        """Spilled runs read back for a merge so far.

        Returns:
            The count.
        """
        return Atomic[UInt64].load[ordering=Ordering.RELAXED](self._diag_ptr.unsafe_offset(2))

    def hold(mut self):
        """Defer merges into runs until `release`: a call that may roll its appends back holds them (TD1.12(6))."""
        self._hold = True

    def release(mut self):
        """Allow merges again and run any that became due; a merge the memory share refuses changes nothing and
        is retried at the next segment."""
        self._hold = False
        try:
            self._maybe_merge()
        except:
            pass

    def rollback(mut self, count: UInt32):
        """Undo the segments opened for ids at or above `count`, after a failed call restored the table's count
        (TD1.12(6)): later segments are retired, and the segment that holds `count` is open again, without its
        filter. Its stale slots stay, harmless (TD1.13). Merges were held, so no run covers that segment.

        Args:
            count: The restored count.
        """
        var epoch = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._epochs)
        var changed = False
        while self._count > 1 and self._start[self._count - 1] >= UInt64(count):
            var k = self._count - 1
            Atomic[UInt64].store[ordering=Ordering.RELEASE](self._dir_ptr.unsafe_offset(k), 0)
            var slots = self._owners.pop()
            self._retire(slots^, epoch)
            var chk = self._chk_owners.pop()
            self._retire(chk^, epoch)
            if len(self._blooms) > k:
                Atomic[UInt64].store[ordering=Ordering.RELEASE](self._bloom_ptr.unsafe_offset(k), 0)
                var bits = self._blooms.pop()
                self._retire(bits^, epoch)
            self._count -= 1
            changed = True
        var k = self._count - 1
        if k >= 0 and len(self._blooms) > k:
            Atomic[UInt64].store[ordering=Ordering.RELEASE](self._bloom_ptr.unsafe_offset(k), 0)
            var bits = self._blooms.pop()
            self._retire(bits^, epoch)
            changed = True
        # The rolled-back ids' slots become tombstones, which the next inserts reuse, so a segment never fills
        # with stale slots. Readers ignore them (their id is above every count) and probe past them.
        if k >= 0:
            var slots = _Slots(unsafe_from_address=Int(self._dir_ptr[unsafe_offset=k]))
            for i in range(Int(self._n[k])):
                var id = slots[unsafe_offset=i] & 0xFFFF_FFFF
                if id != UInt64(NONE) and id != _TOMB and id >= UInt64(count):
                    Atomic[UInt64].store[ordering=Ordering.RELEASE](slots.unsafe_offset(i), _TOMB)
                    self._tombs = True
        if changed:
            _ = Atomic[UInt64].fetch_add(self._epochs, 1)
            self._reclaim()

    def truncate[K: KeySource](mut self, below: UInt32, end: UInt32, keys: K) raises BankError:
        """Delete every id from `below` to `end` in a workspace's index, which no reader observes.

        Segments that start at or above `below` are freed. The segment that then is the newest loses its
        filter, becoming open again, and its ids from `below` on are deleted by backward shift, each probe
        sequence rehomed by its key. Time is proportional to what is dropped.

        Parameters:
            K: The source of a row's key.

        Args:
            below: The first id to delete.
            end: The table's count before the truncation.
            keys: The key of each id below `end`, read from the rows before they are dropped.

        Raises:
            BankError: `STORAGE` from reading a row.
        """
        if self._merge:
            return
        while self._count > 0 and self._start[self._count - 1] >= UInt64(below):
            var k = self._count - 1
            credit(self._meter, UInt64(len(self._owners[k]) + len(self._chk_owners[k])) * 8)
            _ = self._owners.pop()
            _ = self._chk_owners.pop()
            self._dir_ptr[unsafe_offset=k] = 0
            self._chk_ptr[unsafe_offset=k] = 0
            if len(self._blooms) > k:
                credit(self._meter, UInt64(len(self._blooms[k])) * 8)
                _ = self._blooms.pop()
                self._bloom_ptr[unsafe_offset=k] = 0
            self._count -= 1
        if self._count == 0:
            return
        var k = self._count - 1
        if len(self._blooms) > k:
            credit(self._meter, UInt64(len(self._blooms[k])) * 8)
            _ = self._blooms.pop()
            self._bloom_ptr[unsafe_offset=k] = 0
        var lo = max(UInt64(below), self._start[k])
        var hi = min(UInt64(end), self._start[k] + self._cap[k])
        var slots = _Slots(unsafe_from_address=Int(self._dir_ptr[unsafe_offset=k]))
        var chk = _checks(self._chk_ptr[unsafe_offset=k])
        var n = self._n[k]
        if self._tombs:
            # A rollback left tombstones: rebuild the segment from the ids it keeps, rehomed by their keys.
            var keep = List[UInt64]()
            for i in range(Int(n)):
                var e = slots[unsafe_offset=i]
                if (e & 0xFFFF_FFFF) < UInt64(below):
                    keep.append(e)
                slots[unsafe_offset=i] = _EMPTY
            for e in keep:
                var key = keys.key_of(UInt32(e & 0xFFFF_FFFF))
                var j = self._home(k, key)
                while slots[unsafe_offset=Int(j)] != _EMPTY:
                    j = j + 1 if j + 1 < n else 0
                slots[unsafe_offset=Int(j)] = e
                chk[unsafe_offset=Int(j)] = _check_of(key)
            self._tombs = False
            return
        for idi in range(Int(lo), Int(hi)):
            var id = UInt64(idi)
            var key = keys.key_of(UInt32(id))
            var i = self._home(k, key)
            var found = False
            for _ in range(Int(n)):
                var e = slots[unsafe_offset=Int(i)]
                if (e & 0xFFFF_FFFF) == UInt64(NONE):
                    break
                if (e & 0xFFFF_FFFF) == id:
                    found = True
                    break
                i = i + 1 if i + 1 < n else 0
            if not found:
                continue
            # Backward shift: move each later entry of the cluster whose home is not cyclically in (i, j] into i.
            slots[unsafe_offset=Int(i)] = _EMPTY
            var j = i
            while True:
                j = j + 1 if j + 1 < n else 0
                var e = slots[unsafe_offset=Int(j)]
                if (e & 0xFFFF_FFFF) == UInt64(NONE):
                    break
                var h = self._home(k, keys.key_of(UInt32(e & 0xFFFF_FFFF)))
                var stays = (i < h and h <= j) if i <= j else (i < h or h <= j)
                if stays:
                    continue
                slots[unsafe_offset=Int(i)] = e
                chk[unsafe_offset=Int(i)] = chk[unsafe_offset=Int(j)]
                slots[unsafe_offset=Int(j)] = _EMPTY
                i = j

    def bytes(self) -> UInt64:
        """The bytes of the opened segments' slot arrays.

        Returns:
            Resident index bytes.
        """
        var total: UInt64 = 0
        for k in range(len(self._owners)):
            total += UInt64(len(self._owners[k])) * 8
        for k in range(len(self._chk_owners)):
            total += UInt64(len(self._chk_owners[k])) * 8
        for k in range(len(self._blooms)):
            total += UInt64(len(self._blooms[k])) * 8
        for r in range(len(self._runs)):
            total += UInt64(len(self._runs[r]) + len(self._run_blooms[r]) + len(self._run_checks[r])) * 8
            total += UInt64(len(self._run_spill[r]) + len(self._run_fences[r])) * 8
        for r in range(len(self._dead)):
            total += UInt64(len(self._dead[r])) * 8
        for r in range(len(self._retired)):
            total += UInt64(len(self._retired[r])) * 8
        for r in range(len(self._spare)):
            total += UInt64(len(self._spare[r]) + len(self._spare_chk[r])) * 8
        return total
