"""The prebuilt core's runtime: the session registry, slot tables, failures and marshalling.

The generated shims (`libjudgment.mojo`) use these pieces; they hold no
facade knowledge and make no judgment. See `docs/content/spec/prebuilt-core.md`.

**Registry.** One process-wide table, created on first use through
`std.ffi._Global` (Mojo 1.2 has no module-level variables). `_Global` keys
the value by name in the Mojo runtime, which every Mojo image of the process
shares, so there is exactly one registry per process even when a client and
the core are separate images. The registry maps a session id to its box, and
keeps each session's busy flag and deferred frees. All of these change only
under the registry's spin lock, so validating a session id and claiming the
session are one atomic step: a freed or foreign session id is refused with
`BAD_HANDLE` and can never reach freed memory, even from a raw C caller.

**Identifiers.** A session id is `index (16 bits) | serial (48)`. An object
handle is `kind (6) | slot (22) | serial (36)`. Serials are never reused: a
session (or the data arena) takes them from the registry in blocks of 4096,
and the registry records which session took each block. A slot records the
serial of its occupant, so a freed, stale or foreign handle never matches,
whatever slot it names. Serials run out after 2^36 handles in a process; then
further handles are refused with `LIMIT`.

**Foreign handles.** Only when a handle has failed its session's check does
the core look up its block's owner: a handle of another live session is the
facade's `WRONG_KERNEL`; a freed, stale, never-issued or garbage handle is
`BAD_HANDLE`. A successful call does no lookup.

**Atomic failure (G9).** A shim reserves room for every result before it
calls the facade, so a full table refuses the call before anything changes.
A list result reserves `LIST_RESERVE` entries.

**Objects.** A movable value that belongs to no session (a Scalar profile,
the Store's `Library`) lives in a process-wide table of its type
(`Objects`), each value in its own allocation. A call claims every object it
uses, like a session: a claimed object refuses another call with `BUSY`, so
one object takes one call at a time, and the table's lock is held only to
claim, release, add or remove. Freeing a claimed object defers its
destruction to its release.

**Values.** Records (value structs with public fields), apn integers and
rationals, dictionaries and lists of them cross as one byte buffer in the
encoding of `Reader` and `Writer`; `abi.json` states it.
"""

from std.atomic import Atomic
from std.ffi import _Global, external_call
from std.memory import alloc
from std.os import abort

from judgment_shell.errors import LibError

comptime OK: Int32 = 0
comptime ERROR: Int32 = 1
comptime BAD_HANDLE: Int32 = 2
comptime BUSY: Int32 = 3

comptime DOMAIN_LIB: Int32 = 0
comptime DOMAIN_STORE: Int32 = 1

comptime LIB_SHAPE: Int32 = 2
comptime LIB_LIMIT: Int32 = 4
comptime LIB_WRONG_KERNEL: Int32 = 5
comptime LIB_FORMAT: Int32 = 7

comptime KIND_SHIFT = 58
comptime SLOT_SHIFT = 36
comptime SLOT_MASK: UInt64 = (1 << 22) - 1
comptime SERIAL_MASK: UInt64 = (1 << 36) - 1
comptime MAX_SLOTS = 1 << 22
comptime MAX_SESSIONS = 1 << 16
comptime BLOCK_BITS = 12
"""Serials per block: a session takes 4096 serials from the registry at a time."""
comptime MAX_BLOCKS = 1 << 24
comptime LIST_RESERVE = 1 << 16
"""Slots a list result reserves before its call."""


# ---------------------------------------------------------------------------
# Failures


struct Fail(Movable):
    """A refusal on its way to a status and, for `ERROR`, a `jd_error`."""

    var status: Int32
    var kind: Int32
    var kernel_kind: Int32
    var kernel_name: String
    var message: String
    var handle: UInt64
    """For `BAD_HANDLE`, the handle that failed its session's check; 0 otherwise."""
    var domain: Int32
    """`DOMAIN_LIB` for a `LibError` kind, `DOMAIN_STORE` for a `StoreErrorKind`."""
    var offset: Int
    """A `StoreError`'s byte offset; -1 for none."""

    def __init__(out self, status: Int32, message: String = "", handle: UInt64 = 0):
        self.status = status
        self.kind = 0
        self.kernel_kind = 0
        self.kernel_name = String()
        self.message = message
        self.handle = handle
        self.domain = DOMAIN_LIB
        self.offset = -1

    @implicit
    def __init__(out self, e: LibError):
        """Keep the facade's `LibError` kind, kernel kind and message unchanged."""
        self.status = ERROR
        self.kind = Int32(e.kind.code)
        self.message = e.message
        self.handle = 0
        self.domain = DOMAIN_LIB
        self.offset = -1
        if e.kernel_kind:
            self.kernel_kind = Int32(e.kernel_kind.value().code)
            self.kernel_name = String(e.kernel_kind.value())
        else:
            self.kernel_kind = 0
            self.kernel_name = String()

    @staticmethod
    def lib(kind: Int32, message: String) -> Self:
        var f = Self(ERROR, message)
        f.kind = kind
        return f^

    @staticmethod
    def store(kind: Int32, message: String, offset: Int) -> Self:
        """A `StoreError`: its kind, message and offset (-1 for none)."""
        var f = Self(ERROR, message)
        f.domain = DOMAIN_STORE
        f.kind = kind
        f.offset = offset
        return f^


struct JdError(Movable):
    """The `jd_error` value: its domain and kind, the kernel kind, the message and a Store offset."""

    var domain: Int32
    var kind: Int32
    var kernel_kind: Int32
    var kernel_name: String
    var message: String
    var offset: Int

    def __init__(out self, f: Fail):
        self.domain = f.domain
        self.kind = f.kind
        self.kernel_kind = f.kernel_kind
        self.kernel_name = f.kernel_name
        self.message = f.message
        self.offset = f.offset


def fail_context() raises Fail:
    """Does nothing; a shim calls it first so that its `try` block's error type is `Fail`."""
    pass


def report(f: Fail, err: Int, s: UInt64 = 0) -> Int32:
    """The status of a refusal; for `ERROR`, also store a `jd_error` in `*err` when `err` is not null.

    A `BAD_HANDLE` refusal on session `s` whose handle another live session issued becomes `WRONG_KERNEL`, as
    the facade reports a handle of another session.
    """
    if f.status == BAD_HANDLE and f.handle != 0 and s != 0:
        var owner = block_owner(f.handle & SERIAL_MASK)
        if owner != 0 and owner != s:
            var g = Fail.lib(LIB_WRONG_KERNEL, "a handle of another session")
            return report(g, err)
    if f.status == ERROR and err != 0:
        var box = alloc[JdError](1)
        box.unsafe_write(JdError(f))
        Pointer[Int, MutAnyOrigin](unsafe_from_address=err)[] = Int(box)
    return f.status


def error_ptr(e: Int) -> Pointer[JdError, MutAnyOrigin]:
    return Pointer[JdError, MutAnyOrigin](unsafe_from_address=e)


# ---------------------------------------------------------------------------
# The registry


struct Registry(Movable):
    """Live sessions by index, with their serials, boxes, busy flags and deferred frees."""

    var lock: Atomic[Int32]
    var next: Atomic[UInt64]
    var owners: List[UInt64]
    """The session id that took each serial block; 0 for the data arena and for block 0, which is never issued."""
    var serials: List[UInt64]
    var boxes: List[Int]
    var busy: List[Bool]
    var deferred: List[List[UInt64]]
    var free: List[Int]

    def __init__(out self):
        self.lock = Atomic[Int32](0)
        self.next = Atomic[UInt64](1)
        self.owners = [UInt64(0)]
        self.serials = List[UInt64]()
        self.boxes = List[Int]()
        self.busy = List[Bool]()
        self.deferred = List[List[UInt64]]()
        self.free = List[Int]()


def _registry_init() -> Registry:
    return Registry()


comptime _REGISTRY = _Global["judgment_prebuilt_core_registry_v1", _registry_init]


def registry() -> Pointer[Registry, MutAnyOrigin]:
    try:
        return Pointer[Registry, MutAnyOrigin](unsafe_from_address=Int(_REGISTRY.get_or_create_ptr()))
    except:
        abort("libjudgment: cannot create the session registry")
    return Pointer[Registry, MutAnyOrigin](unsafe_from_address=0)


def spin_lock(lock: Pointer[Atomic[Int32], MutAnyOrigin]):
    while True:
        var expected: Int32 = 0
        if lock[].compare_exchange(expected, 1):
            return
        _ = external_call["sched_yield", Int32]()


def spin_unlock(lock: Pointer[Atomic[Int32], MutAnyOrigin]):
    lock[].store(0)


def _reg_lock(r: Pointer[Registry, MutAnyOrigin]):
    spin_lock(Pointer[Atomic[Int32], MutAnyOrigin](unsafe_from_address=Int(Pointer(to=r[].lock))))


def _reg_unlock(r: Pointer[Registry, MutAnyOrigin]):
    r[].lock.store(0)


def next_serial(n: Int = 1) raises Fail -> UInt64:
    """Take `n` fresh session serials (48 bits); the first is returned."""
    var s = registry()[].next.fetch_add(UInt64(n))
    if s + UInt64(n) >= (1 << 48):
        raise Fail.lib(LIB_LIMIT, "the process has issued all session serials")
    return s


def take_block(owner: UInt64) raises Fail -> UInt64:
    """Take a block of handle serials for `owner` (a session id, or 0 for the data arena); returns its number."""
    var r = registry()
    _reg_lock(r)
    var b = len(r[].owners)
    if b >= MAX_BLOCKS:
        _reg_unlock(r)
        raise Fail.lib(LIB_LIMIT, "the process has issued all 2^36 handle serials")
    r[].owners.append(owner)
    _reg_unlock(r)
    return UInt64(b)


def block_owner(serial: UInt64) -> UInt64:
    """The live session that took the block of `serial`, or 0 when it is the arena's, unissued or freed."""
    var r = registry()
    _reg_lock(r)
    var b = Int(serial >> BLOCK_BITS)
    var owner: UInt64 = 0
    if b < len(r[].owners):
        owner = r[].owners[b]
        if owner != 0 and _valid(r, owner) < 0:
            owner = 0
    _reg_unlock(r)
    return owner


struct SerialSource(Movable):
    """Fresh handle serials for one session or the data arena, taken from the registry a block at a time."""

    var owner: UInt64
    var next: UInt64
    var end: UInt64

    def __init__(out self, owner: UInt64 = 0):
        self.owner = owner
        self.next = 0
        self.end = 0

    def take(mut self) raises Fail -> UInt64:
        if self.next == self.end:
            var b = take_block(self.owner)
            self.next = b << BLOCK_BITS
            self.end = self.next + (1 << BLOCK_BITS)
        var s = self.next
        self.next += 1
        return s


def register_session(box: Int) raises Fail -> UInt64:
    """Enter a new session box; returns its id."""
    var serial = next_serial()
    var r = registry()
    _reg_lock(r)
    var index: Int
    if len(r[].free):
        index = r[].free.pop()
        r[].serials[index] = serial
        r[].boxes[index] = box
        r[].busy[index] = False
        r[].deferred[index] = List[UInt64]()
    else:
        index = len(r[].serials)
        if index >= MAX_SESSIONS:
            _reg_unlock(r)
            raise Fail.lib(LIB_LIMIT, "65536 sessions are live")
        r[].serials.append(serial)
        r[].boxes.append(box)
        r[].busy.append(False)
        r[].deferred.append(List[UInt64]())
    _reg_unlock(r)
    return (UInt64(index) << 48) | (serial & ((1 << 48) - 1))


def _valid(r: Pointer[Registry, MutAnyOrigin], s: UInt64) -> Int:
    """The session's index, or -1 for an id that names no live session. Under the lock."""
    var index = Int(s >> 48)
    if s == 0 or index >= len(r[].serials):
        return -1
    var serial = r[].serials[index]
    if serial == 0 or (serial & ((1 << 48) - 1)) != (s & ((1 << 48) - 1)):
        return -1
    return index


def enter(s: UInt64) -> Int:
    """Claim a session: its box address, or `-BAD_HANDLE` or `-BUSY`."""
    var r = registry()
    _reg_lock(r)
    var index = _valid(r, s)
    if index < 0:
        _reg_unlock(r)
        return -Int(BAD_HANDLE)
    if r[].busy[index]:
        _reg_unlock(r)
        return -Int(BUSY)
    r[].busy[index] = True
    var box = r[].boxes[index]
    _reg_unlock(r)
    return box


def take_deferred(s: UInt64) -> List[UInt64]:
    """The frees queued while the session was busy; the caller holds the session."""
    var r = registry()
    _reg_lock(r)
    var index = Int(s >> 48)
    var out = List[UInt64]()
    if len(r[].deferred[index]):
        out = r[].deferred[index].copy()
        r[].deferred[index] = List[UInt64]()
    _reg_unlock(r)
    return out^


def leave(s: UInt64):
    var r = registry()
    _reg_lock(r)
    r[].busy[Int(s >> 48)] = False
    _reg_unlock(r)


def enter_or_defer(s: UInt64, h: UInt64) -> Int:
    """For `jd_handle_free`: claim the session, or queue `h` if it is busy (returns 0)."""
    var r = registry()
    _reg_lock(r)
    var index = _valid(r, s)
    if index < 0:
        _reg_unlock(r)
        return -Int(BAD_HANDLE)
    if r[].busy[index]:
        r[].deferred[index].append(h)
        _reg_unlock(r)
        return 0
    r[].busy[index] = True
    var box = r[].boxes[index]
    _reg_unlock(r)
    return box


def defer_free(s: UInt64, h: UInt64) -> Int32:
    """Queue a free for the session's next call, without claiming the session (for frees from finalizers)."""
    var r = registry()
    _reg_lock(r)
    var index = _valid(r, s)
    if index < 0:
        _reg_unlock(r)
        return BAD_HANDLE
    r[].deferred[index].append(h)
    _reg_unlock(r)
    return OK


def unregister(s: UInt64) -> Int:
    """Remove a session that is not busy: its box address, or `-BAD_HANDLE` or `-BUSY`."""
    var r = registry()
    _reg_lock(r)
    var index = _valid(r, s)
    if index < 0:
        _reg_unlock(r)
        return -Int(BAD_HANDLE)
    if r[].busy[index]:
        _reg_unlock(r)
        return -Int(BUSY)
    var box = r[].boxes[index]
    r[].serials[index] = 0
    r[].boxes[index] = 0
    r[].deferred[index] = List[UInt64]()
    r[].free.append(index)
    _reg_unlock(r)
    return box


def live_sessions() -> Int:
    var r = registry()
    _reg_lock(r)
    var n = 0
    for i in range(len(r[].serials)):
        if r[].serials[i] != 0:
            n += 1
    _reg_unlock(r)
    return n


# ---------------------------------------------------------------------------
# Slot tables


def handle_kind(h: UInt64) -> UInt64:
    return h >> KIND_SHIFT


struct Slots[T: Movable & Deinitable](Movable):
    """One kind's slots: values, the serial of each slot's occupant, free slots and reservations."""

    var kind: UInt64
    var items: List[Optional[Self.T]]
    var serials: List[UInt64]
    var free: List[Int]
    var reserved: Int

    def __init__(out self, kind: UInt64):
        self.kind = kind
        self.items = List[Optional[Self.T]]()
        self.serials = List[UInt64]()
        self.free = List[Int]()
        self.reserved = 0

    def room(self) -> Int:
        return len(self.free) + (MAX_SLOTS - len(self.items)) - self.reserved

    def reserve(mut self, n: Int) raises Fail:
        """Reserve room for `n` results, or refuse before the call changes anything (G9)."""
        if self.room() < n:
            raise Fail.lib(LIB_LIMIT, "the handle table is full")
        self.reserved += n

    def unreserve(mut self, n: Int):
        self.reserved = max(0, self.reserved - n)

    def put(mut self, var value: Self.T, serial: UInt64, reserved: Bool = False) raises Fail -> UInt64:
        """Add a value. A session table takes one of its reservations (its shim restores the count afterwards);
        `reserved`: the caller reserved the slot and releases the reservation itself (the shared data arena)."""
        if reserved:
            if len(self.free) + (MAX_SLOTS - len(self.items)) < 1:  # a list result past its reservation
                raise Fail.lib(LIB_LIMIT, "the handle table is full")
        elif self.reserved > 0:
            self.reserved -= 1
        elif self.room() < 1:
            raise Fail.lib(LIB_LIMIT, "the handle table is full")
        var i: Int
        if len(self.free):
            i = self.free.pop()
            self.items[i] = Optional(value^)
            self.serials[i] = serial
        else:
            i = len(self.items)
            self.items.append(Optional(value^))
            self.serials.append(serial)
        return (self.kind << KIND_SHIFT) | (UInt64(i) << SLOT_SHIFT) | serial

    def put_arena(mut self, var value: Self.T, serial: UInt64, from_reserve: Bool) raises Fail -> UInt64:
        """Add a value to a shared process-wide arena table without stealing other calls' reservations."""
        if from_reserve:
            if len(self.free) + (MAX_SLOTS - len(self.items)) < 1:
                raise Fail.lib(LIB_LIMIT, "the handle table is full")
            self.reserved = max(0, self.reserved - 1)
        elif self.room() < 1:
            raise Fail.lib(LIB_LIMIT, "the handle table is full")
        var i: Int
        if len(self.free):
            i = self.free.pop()
            self.items[i] = Optional(value^)
            self.serials[i] = serial
        else:
            i = len(self.items)
            self.items.append(Optional(value^))
            self.serials.append(serial)
        return (self.kind << KIND_SHIFT) | (UInt64(i) << SLOT_SHIFT) | serial

    def index(self, h: UInt64) raises Fail -> Int:
        if handle_kind(h) != self.kind:
            raise Fail(BAD_HANDLE, "a handle of another kind")
        var i = Int((h >> SLOT_SHIFT) & SLOT_MASK)
        if i >= len(self.items) or self.serials[i] != (h & SERIAL_MASK) or not self.items[i]:
            raise Fail(BAD_HANDLE, "a freed, stale or foreign handle", h)
        return i

    def ptr(mut self, h: UInt64) raises Fail -> Pointer[Self.T, MutAnyOrigin]:
        var i = self.index(h)
        return Pointer[Self.T, MutAnyOrigin](unsafe_from_address=Int(Pointer(to=self.items[i].value())))

    def take(mut self, h: UInt64) raises Fail -> Self.T:
        var i = self.index(h)
        var v = self.items[i].take()
        self.serials[i] = 0
        self.free.append(i)
        return v^

    def release(mut self, h: UInt64) raises Fail:
        var i = self.index(h)
        self.items[i] = None
        self.serials[i] = 0
        self.free.append(i)

    def live(self) -> Int:
        var n = 0
        for i in range(len(self.items)):
            if self.items[i]:
                n += 1
        return n


# ---------------------------------------------------------------------------
# Strings and arrays. Pointers cross as addresses (Int).


def text(p: Int, n: Int) raises Fail -> String:
    if n < 0 or (n > 0 and p == 0):
        raise Fail.lib(LIB_SHAPE, "a null or negative-length string")
    if n == 0:
        return String()
    try:
        return String(from_utf8=Span(unsafe_ptr=Pointer[UInt8, ImmutAnyOrigin](unsafe_from_address=p), length=n))
    except:
        raise Fail.lib(LIB_FORMAT, "a string that is not UTF-8")


def opt_text(p: Int, n: Int) raises Fail -> Optional[String]:
    if n == -1:
        return None
    return text(p, n)


def _u32(p: Pointer[UInt8, ImmutAnyOrigin], at: Int) -> Int:
    return Int(p[at]) | (Int(p[at + 1]) << 8) | (Int(p[at + 2]) << 16) | (Int(p[at + 3]) << 24)


def strings(p: Int, n: Int) raises Fail -> List[String]:
    """A string list: a little-endian u32 count, then each string's u32 length and bytes; `n` bytes in all."""
    if n < 4 or p == 0:
        raise Fail.lib(LIB_SHAPE, "a malformed string list")
    var src = Pointer[UInt8, ImmutAnyOrigin](unsafe_from_address=p)
    var count = _u32(src, 0)
    var at = 4
    var out = List[String]()
    for _ in range(count):
        if at + 4 > n:
            raise Fail.lib(LIB_SHAPE, "a malformed string list")
        var k = _u32(src, at)
        at += 4
        if at + k > n:
            raise Fail.lib(LIB_SHAPE, "a malformed string list")
        out.append(text(p + at, k))
        at += k
    return out^


def opt_strings(p: Int, n: Int) raises Fail -> Optional[List[String]]:
    if n == -1:
        return None
    return strings(p, n)


def words(p: Int, n: Int) raises Fail -> List[UInt64]:
    if n < 0 or (n > 0 and p == 0):
        raise Fail.lib(LIB_SHAPE, "a null or negative-length array")
    var src = Pointer[UInt64, ImmutAnyOrigin](unsafe_from_address=p)
    var out = List[UInt64](capacity=n)
    for i in range(n):
        out.append(src[i])
    return out^


def ints(p: Int, n: Int) raises Fail -> List[Int]:
    var w = words(p, n)
    var out = List[Int](capacity=len(w))
    for x in w:
        out.append(Int(x))
    return out^


def nested_words(p: Int, n: Int) raises Fail -> List[List[UInt64]]:
    """A list of lists as words: for each inner list, its length, then its items; `n` words in all."""
    var w = words(p, n)
    var out = List[List[UInt64]]()
    var at = 0
    while at < len(w):
        var k = Int(w[at])
        at += 1
        if k < 0 or at + k > len(w):
            raise Fail.lib(LIB_SHAPE, "a malformed nested list")
        var row = List[UInt64](capacity=k)
        for i in range(k):
            row.append(w[at + i])
        at += k
        out.append(row^)
    return out^


def give_bytes(s: String, out_p: Int, out_n: Int):
    var n = s.byte_length()
    var p = alloc[UInt8](max(n, 1))
    var src = s.unsafe_ptr()
    for i in range(n):
        p[i] = src[i]
    Pointer[Int, MutAnyOrigin](unsafe_from_address=out_p)[] = Int(p)
    Pointer[Int, MutAnyOrigin](unsafe_from_address=out_n)[] = n


def give_opt_bytes(s: Optional[String], out_p: Int, out_n: Int):
    if s:
        give_bytes(s.value(), out_p, out_n)
    else:
        Pointer[Int, MutAnyOrigin](unsafe_from_address=out_p)[] = 0
        Pointer[Int, MutAnyOrigin](unsafe_from_address=out_n)[] = -1


def _put_u32(mut out: List[UInt8], v: Int):
    out.append(UInt8(v & 0xFF))
    out.append(UInt8((v >> 8) & 0xFF))
    out.append(UInt8((v >> 16) & 0xFF))
    out.append(UInt8((v >> 24) & 0xFF))


def give_strings(items: List[String], out_p: Int, out_n: Int):
    var buf = List[UInt8]()
    _put_u32(buf, len(items))
    for i in range(len(items)):
        var n = items[i].byte_length()
        _put_u32(buf, n)
        var src = items[i].unsafe_ptr()
        for j in range(n):
            buf.append(src[j])
    var p = alloc[UInt8](max(len(buf), 1))
    for i in range(len(buf)):
        p[i] = buf[i]
    Pointer[Int, MutAnyOrigin](unsafe_from_address=out_p)[] = Int(p)
    Pointer[Int, MutAnyOrigin](unsafe_from_address=out_n)[] = len(buf)


def give_string_lists(items: List[List[String]], out_p: Int, out_n: Int):
    """A list of string lists: a u32 count, then each string list's u32 byte length and encoding."""
    var buf = List[UInt8]()
    _put_u32(buf, len(items))
    for i in range(len(items)):
        var ip = 0
        var inn = 0
        give_strings(items[i], Int(Pointer(to=ip)), Int(Pointer(to=inn)))
        _put_u32(buf, inn)
        var src = Pointer[UInt8, MutAnyOrigin](unsafe_from_address=ip)
        for j in range(inn):
            buf.append(src[j])
        src.free()
    var p = alloc[UInt8](max(len(buf), 1))
    for i in range(len(buf)):
        p[i] = buf[i]
    Pointer[Int, MutAnyOrigin](unsafe_from_address=out_p)[] = Int(p)
    Pointer[Int, MutAnyOrigin](unsafe_from_address=out_n)[] = len(buf)


def give_words(items: List[UInt64], out_p: Int, out_n: Int):
    var p = alloc[UInt64](max(len(items), 1))
    for i in range(len(items)):
        p[i] = items[i]
    Pointer[Int, MutAnyOrigin](unsafe_from_address=out_p)[] = Int(p)
    Pointer[Int, MutAnyOrigin](unsafe_from_address=out_n)[] = len(items)


def give_ints(items: List[Int], out_p: Int, out_n: Int):
    var w = List[UInt64](capacity=len(items))
    for x in items:
        w.append(UInt64(x))
    give_words(w, out_p, out_n)


def store[T: ImplicitlyCopyable & Deinitable](out_p: Int, value: T):
    Pointer[T, MutAnyOrigin](unsafe_from_address=out_p)[] = value


# ---------------------------------------------------------------------------
# Objects: process-wide movable values, claimed one call at a time


struct Objects[T: Movable & Deinitable](Movable):
    """One object type's table: each value in its own allocation, with its serial, claim and pending free."""

    var lock: Atomic[Int32]
    var kind: UInt64
    var serials: SerialSource
    var addrs: List[Int]
    var slot_serials: List[UInt64]
    var claims: List[Int32]
    """0 = idle, -1 = exclusive claim, > 0 = shared read claim count."""
    var doomed: List[Bool]
    var free: List[Int]
    var reserved: Int

    def __init__(out self, kind: UInt64):
        self.lock = Atomic[Int32](0)
        self.kind = kind
        self.serials = SerialSource()
        self.addrs = List[Int]()
        self.slot_serials = List[UInt64]()
        self.claims = List[Int32]()
        self.doomed = List[Bool]()
        self.free = List[Int]()
        self.reserved = 0

    def _lock(mut self):
        spin_lock(Pointer[Atomic[Int32], MutAnyOrigin](unsafe_from_address=Int(Pointer(to=self.lock))))

    def _unlock(mut self):
        self.lock.store(0)

    def _slot(self, h: UInt64) -> Int:
        """The slot of a live handle, or -1. Under the lock."""
        if handle_kind(h) != self.kind:
            return -1
        var i = Int((h >> SLOT_SHIFT) & SLOT_MASK)
        if i >= len(self.addrs) or self.addrs[i] == 0 or self.slot_serials[i] != (h & SERIAL_MASK):
            return -1
        return i

    def _room(self) -> Int:
        return len(self.free) + (MAX_SLOTS - len(self.addrs)) - self.reserved

    def reserve(mut self, n: Int) raises Fail:
        self._lock()
        if self._room() < n:
            self._unlock()
            raise Fail.lib(LIB_LIMIT, "the object table is full")
        self.reserved += n
        self._unlock()

    def unreserve(mut self, n: Int):
        self._lock()
        self.reserved = max(0, self.reserved - n)
        self._unlock()

    def put(mut self, var value: Self.T, reserved: Bool = False) raises Fail -> UInt64:
        """Add an object; `reserved`: the call reserved its slot (and releases the reservation when it ends)."""
        var box = alloc[Self.T](1)
        box.unsafe_write(value^)
        self._lock()
        if (not reserved and self._room() < 1) or len(self.free) + (MAX_SLOTS - len(self.addrs)) < 1:
            self._unlock()
            _ = box.unsafe_take_pointee()
            box.free()
            raise Fail.lib(LIB_LIMIT, "the object table is full")
        var serial: UInt64
        try:
            serial = self.serials.take()
        except f:
            self._unlock()
            _ = box.unsafe_take_pointee()
            box.free()
            raise f^
        var i: Int
        if len(self.free):
            i = self.free.pop()
            self.addrs[i] = Int(box)
            self.slot_serials[i] = serial
            self.claims[i] = 0
            self.doomed[i] = False
        else:
            i = len(self.addrs)
            self.addrs.append(Int(box))
            self.slot_serials.append(serial)
            self.claims.append(0)
            self.doomed.append(False)
        self._unlock()
        return (self.kind << KIND_SHIFT) | (UInt64(i) << SLOT_SHIFT) | serial

    def claim(mut self, h: UInt64) raises Fail -> Pointer[Self.T, MutAnyOrigin]:
        """Claim the object exclusively for one call: `BAD_HANDLE` for freed/foreign, `BUSY` while claimed."""
        self._lock()
        var i = self._slot(h)
        if i < 0 or self.doomed[i]:
            self._unlock()
            raise Fail(BAD_HANDLE, "a freed, stale or foreign object handle")
        if self.claims[i] != 0:
            self._unlock()
            raise Fail(BUSY, "the object is busy with another call")
        self.claims[i] = -1
        var a = self.addrs[i]
        self._unlock()
        return Pointer[Self.T, MutAnyOrigin](unsafe_from_address=a)

    def claim_shared(mut self, h: UInt64) raises Fail -> Pointer[Self.T, MutAnyOrigin]:
        """Claim an immutable object for concurrent read-only use: `BAD_HANDLE` for freed/foreign, `BUSY` while exclusively held."""
        self._lock()
        var i = self._slot(h)
        if i < 0 or self.doomed[i]:
            self._unlock()
            raise Fail(BAD_HANDLE, "a freed, stale or foreign object handle")
        if self.claims[i] < 0:
            self._unlock()
            raise Fail(BUSY, "the object is busy with another call")
        self.claims[i] += 1
        var a = self.addrs[i]
        self._unlock()
        return Pointer[Self.T, MutAnyOrigin](unsafe_from_address=a)

    def _remove(mut self, i: Int) -> Int:
        """Empty slot `i`; returns the value's address. Under the lock."""
        var a = self.addrs[i]
        self.addrs[i] = 0
        self.slot_serials[i] = 0
        self.claims[i] = 0
        self.doomed[i] = False
        self.free.append(i)
        return a

    @staticmethod
    def _destroy(a: Int):
        var p = Pointer[Self.T, MutAnyOrigin](unsafe_from_address=a)
        _ = p.unsafe_take_pointee()
        p.free()

    def release(mut self, h: UInt64):
        """End an exclusive claim; an object freed while claimed is destroyed now."""
        self._lock()
        var i = self._slot(h)
        var a = 0
        if i >= 0 and self.claims[i] == -1:
            self.claims[i] = 0
            if self.doomed[i]:
                a = self._remove(i)
        self._unlock()
        if a != 0:
            Self._destroy(a)

    def release_shared(mut self, h: UInt64):
        """End a shared read claim; an object freed while claimed is destroyed when the last reader leaves."""
        self._lock()
        var i = self._slot(h)
        var a = 0
        if i >= 0 and self.claims[i] > 0:
            self.claims[i] -= 1
            if self.claims[i] == 0 and self.doomed[i]:
                a = self._remove(i)
        self._unlock()
        if a != 0:
            Self._destroy(a)

    def take(mut self, h: UInt64) raises Fail -> Self.T:
        """Move the object out of the table (a consumed argument)."""
        self._lock()
        var i = self._slot(h)
        if i < 0 or self.doomed[i]:
            self._unlock()
            raise Fail(BAD_HANDLE, "a freed, stale or foreign object handle")
        if self.claims[i] != 0:
            self._unlock()
            raise Fail(BUSY, "the object is busy with another call")
        var a = self._remove(i)
        self._unlock()
        var p = Pointer[Self.T, MutAnyOrigin](unsafe_from_address=a)
        var v = p.unsafe_take_pointee()
        p.free()
        return v^

    def release_handle(mut self, h: UInt64) -> Int32:
        """Free the object, or mark it to be freed when all active claims end."""
        self._lock()
        var i = self._slot(h)
        if i < 0 or self.doomed[i]:
            self._unlock()
            return BAD_HANDLE
        if self.claims[i] != 0:
            self.doomed[i] = True
            self._unlock()
            return OK
        var a = self._remove(i)
        self._unlock()
        Self._destroy(a)
        return OK

    def live(mut self) -> Int:
        self._lock()
        var n = 0
        for a in self.addrs:
            if a != 0:
                n += 1
        self._unlock()
        return n


# ---------------------------------------------------------------------------
# The value encoding: little-endian; see `abi.json` ("conventions", "value").


struct Reader(Movable):
    """Reads one argument's value buffer; every read checks the bounds (`SHAPE` past the end)."""

    var p: Int
    var n: Int
    var at: Int

    def __init__(out self, p: Int, n: Int) raises Fail:
        if n < 0 or (n > 0 and p == 0):
            raise Fail.lib(LIB_SHAPE, "a null or negative-length value")
        self.p = p
        self.n = n
        self.at = 0

    def _need(mut self, k: Int) raises Fail -> Int:
        if k < 0 or self.at + k > self.n:
            raise Fail.lib(LIB_SHAPE, "a value buffer that ends early")
        var a = self.at
        self.at += k
        return a

    def byte(mut self, at: Int) -> UInt8:
        return Pointer[UInt8, ImmutAnyOrigin](unsafe_from_address=self.p + at)[]

    def u8(mut self) raises Fail -> UInt8:
        return self.byte(self._need(1))

    def word(mut self, k: Int) raises Fail -> UInt64:
        var a = self._need(k)
        var v: UInt64 = 0
        for i in range(k):
            v |= UInt64(self.byte(a + i)) << UInt64(8 * i)
        return v

    def u32(mut self) raises Fail -> UInt32:
        return UInt32(self.word(4))

    def u64(mut self) raises Fail -> UInt64:
        return self.word(8)

    def int(mut self) raises Fail -> Int:
        return Int(Int64(self.word(8)))

    def bool(mut self) raises Fail -> Bool:
        var b = self.u8()
        if b > 1:
            raise Fail.lib(LIB_SHAPE, "a Bool that is not 0 or 1")
        return b == 1

    def f64(mut self) raises Fail -> Float64:
        var bits = self.word(8)
        return Pointer[Float64, ImmutAnyOrigin](unsafe_from_address=Int(Pointer(to=bits)))[]

    def count(mut self) raises Fail -> Int:
        """A list, dictionary or string length."""
        var k = Int(self.u32())
        if k > self.n - self.at:
            raise Fail.lib(LIB_SHAPE, "a length past the end of the value buffer")
        return k

    def string(mut self) raises Fail -> String:
        var k = self.count()
        var a = self._need(k)
        return text(self.p + a, k)

    def bytes(mut self, k: Int) raises Fail -> List[UInt8]:
        var a = self._need(k)
        var out = List[UInt8](capacity=k)
        for i in range(k):
            out.append(self.byte(a + i))
        return out^

    def done(self) raises Fail:
        if self.at != self.n:
            raise Fail.lib(LIB_SHAPE, "a value buffer with trailing bytes")


struct Writer(Movable):
    """Builds one result's value buffer, recording any handles minted during encoding for rollback on failure."""

    var buf: List[UInt8]
    var session_handles: List[UInt64]
    var data_handles: List[UInt64]
    var data_reserves: List[Tuple[UInt64, Int]]

    def __init__(out self):
        self.buf = List[UInt8]()
        self.session_handles = List[UInt64]()
        self.data_handles = List[UInt64]()
        self.data_reserves = List[Tuple[UInt64, Int]]()

    def set_data_reserve(mut self, kind: UInt64, n: Int):
        """Seed the call's reserved arena slot count for data handle `kind`."""
        for i in range(len(self.data_reserves)):
            if self.data_reserves[i][0] == kind:
                self.data_reserves[i] = (kind, n)
                return
        self.data_reserves.append((kind, n))

    def has_data_reserve(self, kind: UInt64) -> Bool:
        """Whether the call still holds a reserved arena slot for data handle `kind`."""
        for i in range(len(self.data_reserves)):
            if self.data_reserves[i][0] == kind:
                return self.data_reserves[i][1] > 0
        return False

    def consume_data_reserve(mut self, kind: UInt64):
        """Account for one reserved arena slot consumed by `arena_put_*`."""
        for i in range(len(self.data_reserves)):
            if self.data_reserves[i][0] == kind and self.data_reserves[i][1] > 0:
                self.data_reserves[i] = (kind, self.data_reserves[i][1] - 1)
                return

    def remaining_data_reserve(self, kind: UInt64) -> Int:
        """Unused reserved arena slots remaining for data handle `kind`."""
        for i in range(len(self.data_reserves)):
            if self.data_reserves[i][0] == kind:
                return self.data_reserves[i][1]
        return 0

    def note_session(mut self, h: UInt64):
        """Record a session-owned handle minted during encoding and write it to the buffer."""
        self.session_handles.append(h)
        self.u64(h)

    def note_data(mut self, h: UInt64):
        """Record a data-arena handle minted during encoding and write it to the buffer."""
        self.data_handles.append(h)
        self.u64(h)

    def u8(mut self, v: UInt8):
        self.buf.append(v)

    def word(mut self, v: UInt64, k: Int):
        for i in range(k):
            self.buf.append(UInt8((v >> UInt64(8 * i)) & 0xFF))

    def u32(mut self, v: UInt32):
        self.word(UInt64(v), 4)

    def u64(mut self, v: UInt64):
        self.word(v, 8)

    def int(mut self, v: Int):
        self.word(UInt64(Int64(v)), 8)

    def bool(mut self, v: Bool):
        self.buf.append(UInt8(1) if v else UInt8(0))

    def f64(mut self, v: Float64):
        var x = v
        self.word(Pointer[UInt64, ImmutAnyOrigin](unsafe_from_address=Int(Pointer(to=x)))[], 8)

    def count(mut self, k: Int):
        self.word(UInt64(k), 4)

    def string(mut self, s: String):
        var k = s.byte_length()
        self.count(k)
        var src = s.unsafe_ptr()
        for i in range(k):
            self.buf.append(src[i])

    def bytes(mut self, b: Span[UInt8, _]):
        for x in b:
            self.buf.append(x)

    def give(self, out_p: Int, out_n: Int):
        var p = alloc[UInt8](max(len(self.buf), 1))
        for i in range(len(self.buf)):
            p[i] = self.buf[i]
        Pointer[Int, MutAnyOrigin](unsafe_from_address=out_p)[] = Int(p)
        Pointer[Int, MutAnyOrigin](unsafe_from_address=out_n)[] = len(self.buf)


def budget_in(p: Int) raises Fail -> UInt64:
    """A `mut budget: Budget` argument: the remaining work, read through its in/out pointer."""
    if p == 0:
        raise Fail.lib(LIB_SHAPE, "a null budget")
    return Pointer[UInt64, ImmutAnyOrigin](unsafe_from_address=p)[]


def budget_out(p: Int, remaining: UInt64):
    """Write back the remaining work, after the call whether or not it succeeded (as the facade's `mut`)."""
    if p != 0:
        Pointer[UInt64, MutAnyOrigin](unsafe_from_address=p)[] = remaining
