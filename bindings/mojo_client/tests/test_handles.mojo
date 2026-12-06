"""The core's handle checks, called directly through its C interface.

- The registry: many sessions get distinct ids; a freed or never-issued id is `BAD_HANDLE`, also after its index is reused.
- Handles: freed, stale, wrong-kind and garbage handles are `BAD_HANDLE`; a handle of another live session is
  `WRONG_KERNEL`, as the facade reports it, and one of a freed session is `BAD_HANDLE`.
- Atomic failure (G9): a full table refuses a call before anything changes.
- Deferred frees: a free on a busy session is queued and released on its next call.
- Concurrency: one session takes one call at a time; the others get `BUSY`.
- Malformed text is `FORMAT`; null error handles are refused, not read.
- Through the client: refusals arrive as `LibError` kinds (`WRONG_KERNEL` for mixed sessions); `StopSignal` works.
"""

from std.atomic import Atomic
from std.ffi import external_call

from judgment import DependencyClass, EvidenceLevel, LibErrorKind, Session, StopSignal
from std.testing import assert_equal

comptime SESSIONS = 100
"""Live sessions at once in the registry test; each facade session holds its own workspace."""
comptime OK: Int32 = 0
comptime ERROR: Int32 = 1
comptime BAD_HANDLE: Int32 = 2
comptime BUSY: Int32 = 3
comptime K_EXPR: UInt64 = 1
comptime LIB_LIMIT: Int32 = 4
comptime LIB_WRONG_KERNEL: Int32 = 5
comptime LIB_FORMAT: Int32 = 7


def expect(label: String, got: Int32, want: Int32) raises:
    if got != want:
        raise Error(String(label, ": status ", got, ", expected ", want))
    print("ok", label)


def new_session() raises -> UInt64:
    var s: UInt64 = 0
    var err = 0
    if external_call["jd_session_new", Int32](UInt64(1000000), Int(Pointer(to=s)), Int(Pointer(to=err))) != OK:
        raise Error("jd_session_new failed")
    return s


def free_session(s: UInt64) -> Int32:
    return external_call["jd_session_free", Int32](s)


def prop(s: UInt64, name: String, mut h: UInt64, mut err: Int) -> Int32:
    return external_call["jd_session_prop", Int32](s, Int(name.unsafe_ptr()), name.byte_length(), Int(Pointer(to=h)),
                                                   Int(Pointer(to=err)))


def conj(s: UInt64, a: UInt64, b: UInt64, mut h: UInt64, mut err: Int) -> Int32:
    return external_call["jd_expr_and", Int32](s, a, b, Int(Pointer(to=h)), Int(Pointer(to=err)))


def fmt(s: UInt64, e: UInt64) -> Int32:
    var p = 0
    var n = 0
    var err = 0
    var st = external_call["jd_expr_format", Int32](s, e, Int(Pointer(to=p)), Int(Pointer(to=n)), Int(Pointer(to=err)))
    if st == OK:
        external_call["jd_bytes_free", NoneType](p)
    elif st == ERROR:
        external_call["jd_error_free", NoneType](err)
    return st


def fmt_kind(s: UInt64, e: UInt64) -> Int32:
    """The status of formatting `e` in `s`, or for `ERROR` its error kind negated."""
    var p = 0
    var n = 0
    var err = 0
    var st = external_call["jd_expr_format", Int32](s, e, Int(Pointer(to=p)), Int(Pointer(to=n)), Int(Pointer(to=err)))
    if st == OK:
        external_call["jd_bytes_free", NoneType](p)
    elif st == ERROR:
        return -error_kind_and_free(err)
    return st


def free_handle(s: UInt64, h: UInt64) -> Int32:
    return external_call["jd_handle_free", Int32](s, h)


def live_handles(s: UInt64) raises -> Int:
    var n = 0
    if external_call["jd_debug_live_handles", Int32](s, Int(Pointer(to=n))) != OK:
        raise Error("jd_debug_live_handles failed")
    return n


def live_sessions() -> Int:
    var n = 0
    _ = external_call["jd_debug_live_sessions", Int32](Int(Pointer(to=n)))
    return n


def error_kind_and_free(err: Int) -> Int32:
    var k = external_call["jd_error_kind", Int32](err)
    external_call["jd_error_free", NoneType](err)
    return k


def test_registry() raises:
    var before = live_sessions()
    var ids = List[UInt64]()
    for _ in range(SESSIONS):
        ids.append(new_session())
    if live_sessions() != before + SESSIONS:
        raise Error("the registry does not count the new sessions")
    for i in range(len(ids)):
        for j in range(i + 1, min(len(ids), i + 50)):
            if ids[i] == ids[j]:
                raise Error("two sessions share an id")
    var e: UInt64 = 0
    var err = 0
    expect("prop in the first session", prop(ids[0], "P", e, err), OK)
    # A handle of one live session is WRONG_KERNEL in every other.
    var foreign_refused = 0
    for i in range(1, len(ids)):
        if fmt_kind(ids[i], e) == -LIB_WRONG_KERNEL:
            foreign_refused += 1
    if foreign_refused != len(ids) - 1:
        raise Error("a handle of another live session was not refused with WRONG_KERNEL")
    print("ok another live session's handle refused with WRONG_KERNEL by", SESSIONS - 1, "sessions")
    for s in ids:
        _ = free_session(s)
    if live_sessions() != before:
        raise Error("freed sessions are still counted")
    expect("freed session id", fmt(ids[0], e), BAD_HANDLE)
    var witness = new_session()
    expect("a handle of a freed session", fmt(witness, e), BAD_HANDLE)
    _ = free_session(witness)
    expect("double session free", free_session(ids[0]), BAD_HANDLE)
    # Reusing the freed index gives a new id; the old id stays dead.
    var again = new_session()
    if again == ids[len(ids) - 1] or again == ids[0]:
        raise Error("a freed session id was reissued")
    expect("old id after index reuse", fmt(ids[len(ids) - 1], e), BAD_HANDLE)
    expect("never-issued id", fmt(0xDEAD0000BEEF, e), BAD_HANDLE)
    expect("null id", fmt(0, e), BAD_HANDLE)
    _ = free_session(again)


def test_handles() raises:
    var a = new_session()
    var b = new_session()
    var err = 0
    var p: UInt64 = 0
    var q: UInt64 = 0
    var x: UInt64 = 0
    expect("prop P", prop(a, "P", p, err), OK)
    expect("prop Q", prop(a, "Q", q, err), OK)
    expect("prop X in b", prop(b, "X", x, err), OK)
    expect("format live", fmt(a, p), OK)
    expect("free P", free_handle(a, p), OK)
    expect("format freed", fmt(a, p), BAD_HANDLE)
    expect("double free", free_handle(a, p), BAD_HANDLE)
    var r: UInt64 = 0
    expect("P and Q reuses the slot", conj(a, q, q, r, err), OK)
    expect("format stale", fmt(a, p), BAD_HANDLE)
    expect("format another live session's handle (WRONG_KERNEL)", fmt_kind(a, x), -LIB_WRONG_KERNEL)
    expect("free another session's handle", free_handle(a, x), BAD_HANDLE)
    expect("format a handle of another kind", fmt(a, (UInt64(3) << 58) | (q & ((1 << 58) - 1))), BAD_HANDLE)
    expect("format garbage", fmt(a, 0xDEADBEEF), BAD_HANDLE)
    var bytes: List[UInt8] = [0xFF, 0xFE]
    var h: UInt64 = 0
    var st = external_call["jd_session_prop", Int32](a, Int(bytes.unsafe_ptr()), len(bytes), Int(Pointer(to=h)),
                                                     Int(Pointer(to=err)))
    _ = bytes^
    expect("non-UTF-8 name", st, ERROR)
    if error_kind_and_free(err) != LIB_FORMAT:
        raise Error("non-UTF-8 name: expected FORMAT")
    # Null error handles are refused, not read.
    if external_call["jd_error_kind", Int32](0) != 0 or external_call["jd_error_kernel_kind", Int32](0) != 0:
        raise Error("a null error handle was read")
    var tp = 0
    var tn = 0
    expect("message of a null error", external_call["jd_error_message", Int32](0, Int(Pointer(to=tp)), Int(Pointer(to=tn))),
           BAD_HANDLE)
    external_call["jd_error_free", NoneType](0)
    print("ok null error handles")
    _ = free_session(b)
    expect("a handle of a freed session", fmt(a, x), BAD_HANDLE)
    _ = free_session(a)


def test_atomic_failure() raises:
    """A full expression table refuses `prop` before the constant is declared (G9)."""
    var s = new_session()
    var err = 0
    var before = live_handles(s)
    # Reserve every remaining slot of the expression table, as a full table would be.
    _ = external_call["jd_debug_reserve", Int32](s, K_EXPR, 1 << 22)
    var h: UInt64 = 0
    expect("prop R with a full table", prop(s, "R", h, err), ERROR)
    if error_kind_and_free(err) != LIB_LIMIT:
        raise Error("a full table should refuse with LIMIT")
    if live_handles(s) != before:
        raise Error("a refused call left a handle")
    _ = external_call["jd_debug_reserve", Int32](s, K_EXPR, -(1 << 22))
    # Had the refused call declared R, declaring it again would clash.
    expect("prop R after the table has room", prop(s, "R", h, err), OK)
    _ = free_session(s)


comptime _CALLS = 3000


struct _Race(Movable):
    var s: UInt64
    var e: UInt64
    var busy: Atomic[Int]
    var done: Atomic[Int]
    var stop: Atomic[Int]

    def __init__(out self, s: UInt64, e: UInt64):
        self.s = s
        self.e = e
        self.busy = Atomic[Int](0)
        self.done = Atomic[Int](0)
        self.stop = Atomic[Int](0)


def _worker(arg: Int) abi("C") -> Int:
    var race = Pointer[_Race, MutAnyOrigin](unsafe_from_address=arg)
    for _ in range(_CALLS):
        var st = fmt(race[].s, race[].e)
        if st == BUSY:
            _ = race[].busy.fetch_add(1)
        elif st == OK:
            _ = race[].done.fetch_add(1)
    return 0


def _hammer(arg: Int) abi("C") -> Int:
    var race = Pointer[_Race, MutAnyOrigin](unsafe_from_address=arg)
    while race[].stop.load() == 0:
        _ = fmt(race[].s, race[].e)
    return 0


def test_concurrency() raises:
    var s = new_session()
    var err = 0
    var e: UInt64 = 0
    _ = prop(s, "P", e, err)
    var race = _Race(s, e)
    var tids = List[UInt64](length=4, fill=0)
    for i in range(4):
        _ = external_call["pthread_create", Int32](tids.unsafe_ptr() + i, 0, _worker, Int(Pointer(to=race)))
    for i in range(4):
        _ = external_call["pthread_join", Int32](tids[i], 0)
    print("concurrent calls: ok", race.done.load() > 0, "busy", race.busy.load() > 0)
    if race.done.load() + race.busy.load() != 4 * _CALLS:
        raise Error("a concurrent call returned neither OK nor BUSY")
    # Deferred frees: free 2000 handles while another thread keeps the session busy.
    var made = List[UInt64]()
    for _ in range(2000):
        var h: UInt64 = 0
        _ = conj(s, e, e, h, err)
        made.append(h)
    var base = live_handles(s)
    var hammer = _Race(s, e)
    var tid: UInt64 = 0
    _ = external_call["pthread_create", Int32](Pointer(to=tid), 0, _hammer, Int(Pointer(to=hammer)))
    for h in made:
        if free_handle(s, h) != OK:
            raise Error("a free on a busy session was not accepted")
    hammer.stop.store(1)
    _ = external_call["pthread_join", Int32](tid, 0)
    var after = live_handles(s)
    if after != base - 2000:
        raise Error(String("deferred frees: ", base - after, " of 2000 released"))
    print("ok 2000 frees during concurrent calls, all released")
    _ = free_session(s)


def test_client() raises:
    var s = Session()
    var other = Session()
    var P = s.prop("P")
    var R = other.prop("R")
    var refused = False
    try:
        _ = P & R
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
        print("  mixed sessions:", e)
    if not refused:
        raise Error("mixed sessions were not refused with WRONG_KERNEL")
    print("ok client: another session's handle raises WRONG_KERNEL, as in the facade")
    var kinds = False
    try:
        _ = s.prop("P")
    except e:
        kinds = e.kind == LibErrorKind.KERNEL and Bool(e.kernel_kind) and e.kernel_kind.value().name == "NAME_CLASH"
        print("  redeclared:", e)
    if not kinds:
        raise Error("a redeclared constant did not carry the kernel kind NAME_CLASH")
    print("ok client: a KERNEL refusal carries its kernel kind")
    var stop = StopSignal()
    var copy = stop
    if stop.requested():
        raise Error("a new StopSignal is already requested")
    copy.request()
    if not stop.requested():
        raise Error("a copy of a StopSignal does not share its request")
    print("ok client: StopSignal() and request() through the core")
    var kept: Optional[String] = None
    var expr = Session().prop("kept")
    kept = expr.format()
    print("ok client: an object outlives its Session value:", kept.value())


def test_code_transport_display() raises:
    # Mutable client records are transport values. Their formatter remains
    # total; the core independently validates bytes crossing the C boundary.
    var names: List[String] = ["CORE", "PROFILE_AXIOM", "LITERAL_KIND", "ACU", "DEFINITION", "THEOREM",
                              "INSTANCE", "IMPORTED_STATEMENT", "EXTERNAL", "CHECKER", "UNCLASSIFIED"]
    var levels: List[String] = ["CHECKED", "UNCHECKED"]
    for code in range(256):
        var cls = DependencyClass.CORE
        cls.code = UInt8(code)
        assert_equal(String(cls), names[code] if code < len(names) else String("UNKNOWN"))
        var level = EvidenceLevel.CHECKED
        level.code = UInt8(code)
        assert_equal(String(level), levels[code] if code < len(levels) else String("UNKNOWN"))
    print("ok client: evidence transport display is total for every byte")


def main() raises:
    test_registry()
    test_handles()
    test_atomic_failure()
    test_concurrency()
    test_client()
    test_code_transport_display()
    print("all handle tests passed")
