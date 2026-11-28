"""Spill blocks: append-only, digest-verified out-of-core storage, read through a validated frame cache.

The bank appends a block's raw bytes to its private spill file and keeps
its descriptor in RAM: offset, stored and raw lengths, codec and the
SHA-256 of the raw bytes. Descriptors live in a two-level directory that
readers address without a lock: the writer stores a page's address once,
with a release store, before it publishes any block in it.

The integrity of a block is kept per 64 KiB sub-block: one SHA-256 each,
in RAM. A reader of a spilled chunk goes through a bounded,
8-way set-associative cache of 64 KiB frames, each with one atomic state
word: `(sub-block + 1) << 35 | LOADING | version`. A reader that finds its
sub-block in its set reads the entry between two loads of the word and
keeps it only when they are equal: a hit writes nothing shared. One that
misses serializes frame selection briefly within the set, prefers an empty
way, and joins a matching in-flight fill through fp notification. Otherwise
it claims a non-loading frame and changes its version, reads the sub-block's stored
bytes into it, checks their SHA-256, and only then publishes it. A
mismatch, a short read or an unknown codec raises `STORAGE`, and no byte of
an unverified block is ever returned. Which blocks are resident affects
timing only (G1). The digest covers the raw bytes, so the codec is outside
the trusted base; the reader writes only inside its frame.

Codec 0 (stored) is the only codec.
"""
from std.atomic import Atomic, Ordering, fence
from std.collections import Array as InlineArray
from std.ffi import c_int, c_size_t, c_ssize_t, external_call
from std.memory import Pointer
from std.sys import CompilationTarget
from fp.data import Ok, Result
from fp.effects import EffectFailure
from fp.effects.async_runtime import IO, run
from fp.effects.async_runtime.protocols import Context, Machine, Signal, Step, Wait
from ..errors import BankError, BankErrorKind
from ..hash import mix64
from ..sha256 import sha256

comptime MIN_BLOCK = 1 << 20
"""The raw size of a spill block of chunks; also the least size of other blocks, except a segment's last."""
comptime SUB_BLOCK = 1 << 16
"""The raw bytes one sub-block digest covers and one cache frame holds."""
comptime FRAME_BYTES = SUB_BLOCK
"""The bytes of one cache frame: one sub-block."""
comptime CODEC_STORED: UInt8 = 0
"""The codec that stores the raw bytes unchanged."""

comptime _O_RDWR = 0x2
comptime _O_CREAT = 0x200 if CompilationTarget.is_macos() else 0x40
comptime _O_EXCL = 0x800 if CompilationTarget.is_macos() else 0x80
comptime _O_CLOEXEC = 0x1000000 if CompilationTarget.is_macos() else 0x80000
comptime _FALLOC_PUNCH = 0x03
"""`FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE`: free a range's disk blocks, keeping every offset."""

comptime _Words = Pointer[UInt64, MutUntrackedOrigin]
comptime _PAGE_BLOCKS = 4096
"""Descriptors per directory page."""
comptime _DIR_PAGES = 1024
"""Directory pages: room for 4M blocks, 4 TiB of 1 MiB blocks."""
comptime _DESC = 8
"""Words per descriptor: offset, stored | raw << 32, codec, first sub-block, digest (4 words)."""
comptime _PAGE_SUBS = 4096
"""Sub-block digests per digest page (4 words each)."""
comptime _SUB_PAGES = 1 << 16
"""Digest pages: room for 2^28 sub-blocks, 16 TiB."""
comptime _WAYS = 8
"""Frames per cache set: a sub-block may sit only in its set, so a lookup reads 8 state words."""
comptime _TAG_SHIFT: UInt64 = 35
"""A frame's state word: `(sub-block + 1) << 35 | LOADING | version`; sub-blocks number below 2^28."""
comptime _LOADING: UInt64 = 1 << 34
comptime _IDENTITY: UInt64 = ~((1 << 34) - 1)
"""The identity and loading bits: equal to a sub-block's tag exactly when the frame holds it, verified."""
comptime _VERSION: UInt64 = (1 << 34) - 1
"""Changed by every claim of the frame, so a reader detects a claim between its two reads of the word."""


def _words_of(digest: InlineArray[UInt8, 32], dest: _Words):
    for w in range(4):
        var word: UInt64 = 0
        for k in range(8):
            word |= UInt64(digest[w * 8 + k]) << UInt64(8 * k)
        dest[unsafe_offset=w] = word


def _same(digest: InlineArray[UInt8, 32], words: _Words) -> Bool:
    for w in range(4):
        var word: UInt64 = 0
        for k in range(8):
            word |= UInt64(digest[w * 8 + k]) << UInt64(8 * k)
        if word != words[unsafe_offset=w]:
            return False
    return True


@fieldwise_init
struct _CacheChanged(Machine):
    var signal: Signal
    var revision: UInt64
    comptime Value = Int
    comptime Error = Never

    def poll(mut self, context: Context[Never]) -> Step[Int, Never]:
        if context.canceled():
            return Step[Int, Never].ready(None)
        if self.signal.revision() != self.revision:
            return Step[Int, Never].ready(Optional(Result[Int, EffectFailure[Never]](Ok(0))))
        return Step[Int, Never].pending(Wait.changed(self.signal, self.revision))


@no_inline
def _wait_cache(signal: Signal, revision: UInt64):
    # The fp host parks this requesting thread; no blocking job is submitted.
    # Wait.changed atomically registers against the previously read revision.
    _ = run(IO[Int, Never].lift(_CacheChanged(signal.copy(), revision)))


struct SpillFile(Movable):
    """A bank's private, append-only spill file and its frame cache; created when the first block spills, deleted with the bank.

    It lives in one heap box whose address columns keep, so its fields that readers use never move. A disabled
    spill file (no path, as in a workspace) allocates nothing.
    """

    var _path: String
    var _fd: c_int
    var _end: UInt64
    var _words: List[UInt64]
    """Word 0: the published block count; word 1: the cache's clock hand; word 2: the sub-blocks digested; word 3:
    the sub-blocks read into frames (misses); word 4: the bytes released by `release`."""
    var _words_ptr: _Words
    var _pages: List[List[UInt64]]
    var _dir: List[UInt64]
    var _dir_ptr: _Words
    var _sub_pages: List[List[UInt64]]
    var _sub_dir: List[UInt64]
    """Digest pages' addresses; allocated with the first block, before any block is published."""
    var _sub_dir_ptr: _Words
    var _frames: Int
    """The frame count, a multiple of `_WAYS`; frames are allocated when the first block spills."""
    var _sets: Int
    var _state: List[UInt64]
    var _state_ptr: _Words
    var _claims: List[UInt64]
    var _claims_ptr: _Words
    var _changed: Optional[Signal]
    var _claims_changed: Optional[Signal]
    var _buffers: List[List[UInt8]]
    var _buffer_addr: List[UInt64]
    var _buffer_ptr: _Words

    def __init__(out self, path: String, cache_bytes: UInt64):
        """Name the spill file; an empty path disables spilling.

        Args:
            path: The file to create when the first block spills.
            cache_bytes: The frame cache's bytes: `cache_bytes / FRAME_BYTES` frames, rounded up to whole sets.
        """
        self._path = path
        self._fd = -1
        self._end = 0
        self._words = List[UInt64](length=5, fill=0)
        self._words_ptr = self._words.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._pages = List[List[UInt64]]()
        self._sub_pages = List[List[UInt64]]()
        var on = path.byte_length() > 0
        self._dir = List[UInt64](length=_DIR_PAGES if on else 1, fill=0)
        self._dir_ptr = self._dir.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._sub_dir = List[UInt64](length=1, fill=0)
        self._sub_dir_ptr = self._sub_dir.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._sets = max(Int(cache_bytes // UInt64(FRAME_BYTES * _WAYS)), 1) if on else 0
        self._frames = self._sets * _WAYS
        self._state = List[UInt64](length=max(self._frames, 1), fill=0)
        self._state_ptr = self._state.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._claims = List[UInt64](length=max(self._sets, 1), fill=0)
        self._claims_ptr = self._claims.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._changed = None
        self._claims_changed = None
        self._buffers = List[List[UInt8]]()
        self._buffer_addr = List[UInt64](length=max(self._frames, 1), fill=0)
        self._buffer_ptr = self._buffer_addr.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()

    def enabled(self) -> Bool:
        """Whether this bank may spill.

        Returns:
            True when a spill path was given.
        """
        return self._path.byte_length() > 0

    def set_path(mut self, path: String, cache_bytes: UInt64) raises BankError:
        """Configure a virgin spill file in place, preserving the address held by columns and indexes.

        Args:
            path: Private file to create; empty disables spilling.
            cache_bytes: Frame-cache allowance when enabling the file.

        Raises:
            BankError: `WORKSPACE` if changing the path after file or cache activity; `STORAGE` for a NUL in the
                path. The same path is a no-op. Call only while this bank's writer is idle.
        """
        if path == self._path:
            return
        if self._fd >= 0 or self.frames_allocated() or self.blocks() != 0:
            raise BankError(BankErrorKind.WORKSPACE, "the spill path cannot change after spilling starts")
        for byte in path.as_bytes():
            if byte == 0:
                raise BankError(BankErrorKind.STORAGE, "NUL in the spill path")
        self = Self(path, cache_bytes)

    def frame_bytes(self) -> UInt64:
        """The bytes the frame cache takes once allocated.

        Returns:
            Frames times `FRAME_BYTES`.
        """
        return UInt64(self._frames) * UInt64(FRAME_BYTES)

    def frames(self) -> Int:
        """The cache's frames.

        Returns:
            The count.
        """
        return self._frames

    def frames_allocated(self) -> Bool:
        """Whether the frame cache is allocated.

        Returns:
            True after the first spill.
        """
        return len(self._buffers) > 0

    def _c_path(self) raises BankError -> List[UInt8]:
        if self._path.byte_length() == 0:
            raise BankError(BankErrorKind.STORAGE, "this bank has no spill file")
        var out = List[UInt8](capacity=self._path.byte_length() + 1)
        for b in self._path.as_bytes():
            if b == 0:
                raise BankError(BankErrorKind.STORAGE, "NUL in the spill path")
            out.append(b)
        out.append(0)
        return out^

    @always_inline
    def _desc(self, block: UInt64) -> _Words:
        var page = _Words(unsafe_from_address=Int(self._dir_ptr[unsafe_offset=Int(block // UInt64(_PAGE_BLOCKS))]))
        return page.unsafe_offset(Int((block % UInt64(_PAGE_BLOCKS)) * UInt64(_DESC)))

    @always_inline
    def _sub(self, g: UInt64) -> _Words:
        var page = _Words(unsafe_from_address=Int(self._sub_dir_ptr[unsafe_offset=Int(g // UInt64(_PAGE_SUBS))]))
        return page.unsafe_offset(Int((g % UInt64(_PAGE_SUBS)) * 4))

    def append(mut self, raw: Span[UInt8, _]) raises BankError -> Int:
        """Spill one block of raw bytes with the stored codec, keeping its digest and one per 64 KiB sub-block;
        only the writer calls it.

        Args:
            raw: The block's raw bytes.

        Returns:
            The block's number.

        Raises:
            BankError: `STORAGE` when the file cannot be created or written, `CAPACITY` for a block of 2³² bytes or
                more or a full directory.
        """
        if UInt64(len(raw)) > UInt64(UInt32.MAX):
            raise BankError(BankErrorKind.CAPACITY, "a spill block holds fewer than 2^32 bytes")
        var n = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._words_ptr)
        var subs = UInt64((len(raw) + SUB_BLOCK - 1) // SUB_BLOCK)
        var first = self._words_ptr[unsafe_offset=2]
        if n >= UInt64(_PAGE_BLOCKS * _DIR_PAGES) or first + subs > UInt64(_PAGE_SUBS * _SUB_PAGES):
            raise BankError(BankErrorKind.CAPACITY, "the spill directory is full")
        if self._fd < 0:
            var p = self._c_path()
            self._fd = external_call["open", c_int, num_fixed_args=2](p.unsafe_ptr(), c_int(_O_RDWR | _O_CREAT | _O_EXCL | _O_CLOEXEC), UInt32(0o600))
            if self._fd < 0:
                raise BankError(BankErrorKind.STORAGE, String("cannot create the spill file ", self._path))
            # The digest directory, before any block is published; readers acquire the block count first.
            self._sub_dir = List[UInt64](length=_SUB_PAGES, fill=0)
            self._sub_dir_ptr = self._sub_dir.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        var done = 0
        while done < len(raw):
            var w = external_call["pwrite", c_ssize_t](self._fd, raw.unsafe_ptr().unsafe_offset(done), c_size_t(len(raw) - done), Int64(self._end) + Int64(done))
            if w <= 0:
                raise BankError(BankErrorKind.STORAGE, "spill write failed")
            done += Int(w)
        if n % UInt64(_PAGE_BLOCKS) == 0:
            var page = List[UInt64](length=_PAGE_BLOCKS * _DESC, fill=0)
            var addr = UInt64(Int(page.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
            self._pages.append(page^)
            Atomic[UInt64].store[ordering=Ordering.RELEASE](self._dir_ptr.unsafe_offset(Int(n // UInt64(_PAGE_BLOCKS))), addr)
        for k in range(Int(subs)):
            var g = first + UInt64(k)
            if g % UInt64(_PAGE_SUBS) == 0:
                var page = List[UInt64](length=_PAGE_SUBS * 4, fill=0)
                var addr = UInt64(Int(page.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
                self._sub_pages.append(page^)
                Atomic[UInt64].store[ordering=Ordering.RELEASE](self._sub_dir_ptr.unsafe_offset(Int(g // UInt64(_PAGE_SUBS))), addr)
            var lo = k * SUB_BLOCK
            var hi = min(lo + SUB_BLOCK, len(raw))
            _words_of(sha256(raw[lo:hi]), self._sub(g))
        var d = self._desc(n)
        d[unsafe_offset=0] = self._end
        d[unsafe_offset=1] = UInt64(len(raw)) | (UInt64(len(raw)) << 32)
        d[unsafe_offset=2] = UInt64(CODEC_STORED)
        d[unsafe_offset=3] = first
        _words_of(sha256(raw), d.unsafe_offset(4))
        self._words_ptr[unsafe_offset=2] = first + subs
        self._end += UInt64(len(raw))
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self._words_ptr, n + 1)
        return Int(n)

    def ensure_frames(mut self):
        """Allocate the frame buffers; the writer calls it before it publishes the first spilled chunk."""
        if len(self._buffers) > 0:
            return
        if self._frames:
            self._changed = Signal()
            self._claims_changed = Signal()
        for i in range(self._frames):
            var buf = List[UInt8](length=FRAME_BYTES, fill=0)
            self._buffer_ptr[unsafe_offset=i] = UInt64(Int(buf.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()))
            self._buffers.append(buf^)

    def _known(self, block: UInt64) raises BankError -> _Words:
        if block >= Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._words_ptr) or self._fd < 0:
            raise BankError(BankErrorKind.STORAGE, String("no spill block ", block))
        var d = self._desc(block)
        if d[unsafe_offset=2] != UInt64(CODEC_STORED) or (d[unsafe_offset=1] & 0xFFFF_FFFF) != (d[unsafe_offset=1] >> 32):
            raise BankError(BankErrorKind.STORAGE, "unknown spill codec")
        return d

    def _pread(self, dest: Pointer[UInt8, MutUntrackedOrigin], length: Int, offset: UInt64) raises BankError:
        var done = 0
        while done < length:
            var n = external_call["pread", c_ssize_t](self._fd, dest.unsafe_offset(done), c_size_t(length - done), Int64(offset) + Int64(done))
            if n <= 0:
                raise BankError(BankErrorKind.STORAGE, "short spill read")
            done += Int(n)

    def _fill_sub(self, block: UInt64, k: UInt64, dest: Pointer[UInt8, MutUntrackedOrigin]) raises BankError:
        """Read sub-block `k` of a block into a frame and verify its digest before anything reads it."""
        var d = self._known(block)
        var raw = d[unsafe_offset=1] >> 32
        var lo = k * UInt64(SUB_BLOCK)
        if lo >= raw:
            raise BankError(BankErrorKind.STORAGE, String("no sub-block ", k, " in spill block ", block))
        var length = Int(min(UInt64(SUB_BLOCK), raw - lo))
        self._pread(dest, length, d[unsafe_offset=0] + lo)
        if not _same(sha256(Span[UInt8, MutUntrackedOrigin](unsafe_ptr=dest, length=length)), self._sub(d[unsafe_offset=3] + k)):
            raise BankError(BankErrorKind.STORAGE, String("spill block ", block, " fails its digest at sub-block ", k))

    def read(self, block: Int, mut out: List[UInt8]) raises BankError:
        """Read a block back, verify every sub-block's digest and the block's, and replace `out`'s contents with its raw bytes.

        Args:
            block: The block's number.
            out: The caller's buffer; on failure its contents are unspecified.

        Raises:
            BankError: `STORAGE` for an unknown block, a short read, an unknown codec or a digest mismatch.
        """
        if block < 0:
            raise BankError(BankErrorKind.STORAGE, String("no spill block ", block))
        var d = self._known(UInt64(block))
        var raw = Int(d[unsafe_offset=1] >> 32)
        out.clear()
        out.resize(raw, 0)
        var dest = out.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self._pread(dest, raw, d[unsafe_offset=0])
        for k in range((raw + SUB_BLOCK - 1) // SUB_BLOCK):
            var lo = k * SUB_BLOCK
            if not _same(sha256(Span(out)[lo:min(lo + SUB_BLOCK, raw)]), self._sub(d[unsafe_offset=3] + UInt64(k))):
                raise BankError(BankErrorKind.STORAGE, String("spill block ", block, " fails its digest at sub-block ", k))
        if not _same(sha256(Span(out)), d.unsafe_offset(4)):
            raise BankError(BankErrorKind.STORAGE, String("spill block ", block, " fails its digest"))

    def release(self, block: UInt64):
        """Free a dead block's disk space, keeping every offset of the file (TD1.11): no reader may read it again.

        The caller guarantees that: the block belonged to an index run whose
        run set no reader can still hold (its retiring epoch is reclaimed).
        On Linux the range becomes a hole; elsewhere, or when the file
        system refuses, nothing happens and the bytes stay allocated.

        Args:
            block: The block.
        """
        comptime if CompilationTarget.is_linux():
            if self._fd < 0 or block >= Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._words_ptr):
                return
            var d = self._desc(block)
            var length = d[unsafe_offset=1] & 0xFFFF_FFFF
            if external_call["fallocate", c_int](self._fd, c_int(_FALLOC_PUNCH), Int64(d[unsafe_offset=0]), Int64(length)) == 0:
                _ = Atomic[UInt64].fetch_add(self._words_ptr.unsafe_offset(4), length)

    def released_bytes(self) -> UInt64:
        """The bytes of dead blocks freed so far (`release`).

        Returns:
            The count.
        """
        return Atomic[UInt64].load[ordering=Ordering.RELAXED](self._words_ptr.unsafe_offset(4))

    def misses(self) -> UInt64:
        """The sub-blocks read into frames so far: the cache's misses.

        Returns:
            The count.
        """
        return Atomic[UInt64].load[ordering=Ordering.RELAXED](self._words_ptr.unsafe_offset(3))

    def blocks(self) -> Int:
        """The blocks spilled so far.

        Returns:
            The count.
        """
        return Int(Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._words_ptr))

    def load[dtype: DType](self, block: UInt64, byte_offset: UInt64) raises BankError -> Scalar[dtype]:
        """Read one entry of a spilled block through the frame cache, validating the frame's state word around the read.

        A hit takes no lock and writes nothing shared: it reads the state word, the entry, then the state word
        again, and keeps the entry only when both reads are equal and show its sub-block resident. Every claim of a
        frame changes the word's version, so equal words mean no claim and no fill overlapped the read.

        Parameters:
            dtype: The entry type.

        Args:
            block: The block.
            byte_offset: The entry's offset in the block's raw bytes; an entry never straddles a sub-block.

        Returns:
            The entry.

        Raises:
            BankError: `STORAGE` when the sub-block cannot be loaded or fails its digest.
        """
        if block >= Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._words_ptr):
            raise BankError(BankErrorKind.STORAGE, String("no spill block ", block))
        var k = byte_offset >> 16
        var off = byte_offset & UInt64(SUB_BLOCK - 1)
        var g = self._desc(block)[unsafe_offset=3] + k
        var tag = (g + 1) << _TAG_SHIFT
        var base = Int((mix64(g) % UInt64(self._sets)) * UInt64(_WAYS))
        while True:
            # A resident copy in its set: read it between two equal state words.
            for w in range(_WAYS):
                var i = base + w
                var s = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._state_ptr.unsafe_offset(i))
                if s & _IDENTITY == tag:
                    var value = Pointer[Scalar[dtype], MutUntrackedOrigin](unsafe_from_address=Int(self._buffer_ptr[unsafe_offset=i] + off))[]
                    fence[Ordering.ACQUIRE]()
                    if Atomic[UInt64].load[ordering=Ordering.RELAXED](self._state_ptr.unsafe_offset(i)) == s:
                        return value
            self._miss(block, k, tag, base)

    @no_inline
    def _miss(self, block: UInt64, k: UInt64, tag: UInt64, base: Int) raises BankError:
        # Keep synchronization, I/O, and digest state off the lock-free hit path.
        # Serialize only selection/publication of the claim within this
        # set. Disk I/O and hashing run after releasing the claim guard.
        var claim_revision = self._claims_changed.value().revision()
        var revision = self._changed.value().revision()
        var lock = self._claims_ptr.unsafe_offset(base // _WAYS)
        var expected: UInt64 = 0
        if not Atomic[UInt64].compare_exchange(lock, expected, 1):
            _wait_cache(self._claims_changed.value(), claim_revision)
            return
        var found = False
        var loading = False
        var empty = -1
        var victim = -1
        var start = Int(Atomic[UInt64].load[ordering=Ordering.RELAXED](self._words_ptr.unsafe_offset(1)) % UInt64(_WAYS))
        for j in range(_WAYS):
            var i = base + (start + j) % _WAYS
            var s = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self._state_ptr.unsafe_offset(i))
            if (s & (_IDENTITY & ~_LOADING)) == tag:
                found = True
                loading = (s & _LOADING) != 0
                break
            # Pack empty ways from the front, where the hit scan starts.
            # The rotating hand is only for choosing an occupied victim.
            if s & _IDENTITY == 0 and (empty < 0 or i < empty):
                empty = i
            if (s & _LOADING) == 0 and victim < 0:
                victim = i
        var chosen = empty if empty >= 0 else victim
        var version: UInt64 = 0
        if not found and chosen >= 0:
            var s = Atomic[UInt64].load[ordering=Ordering.RELAXED](self._state_ptr.unsafe_offset(chosen))
            version = (s + 1) & _VERSION
            Atomic[UInt64].store[ordering=Ordering.RELEASE](self._state_ptr.unsafe_offset(chosen), tag | _LOADING | version)
            _ = Atomic[UInt64].fetch_add(self._words_ptr.unsafe_offset(1), 1)
        Atomic[UInt64].store[ordering=Ordering.RELEASE](lock, 0)
        self._claims_changed.value().notify()
        if found or chosen < 0:
            if not found or loading:
                _wait_cache(self._changed.value(), revision)
            return
        try:
            self._fill_sub(block, k, Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=Int(self._buffer_ptr[unsafe_offset=chosen])))
        except e:
            Atomic[UInt64].store[ordering=Ordering.RELEASE](self._state_ptr.unsafe_offset(chosen), version)
            self._changed.value().notify()
            raise e^
        _ = Atomic[UInt64].fetch_add(self._words_ptr.unsafe_offset(3), 1)
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self._state_ptr.unsafe_offset(chosen), tag | version)
        self._changed.value().notify()

    def __deinit__(deinit self):
        """Close and delete the spill file."""
        if self._fd >= 0:
            _ = external_call["close", c_int](self._fd)
            try:
                var p = self._c_path()
                _ = external_call["unlink", c_int](p.unsafe_ptr())
            except:
                pass
