"""The Mojo client's runtime: handle ownership, status checks and marshalling helpers.

A client object owns a handle of its session's slot table (`_Handle`) and a
reference to its session (`_SessionRef`), so the session is freed after the
last of its objects. A data value owns a handle of the process-wide data
arena (`_DataHandle`). Copyable values share one handle through `ArcPointer`.
"""

from std.ffi import OwnedDLHandle, RTLD, _DLCallable, _get_global, external_call
from std.memory import ArcPointer, OwnedPointer
from std.os import abort, getenv
from std.os.path import exists
from std.sys import CompilationTarget

from ._build_info import BUILD_INFO
from ._abi import CLIENT_ABI_VERSION
from .errors import ErrorKind, LibError, LibErrorKind, StoreError, StoreErrorKind

comptime OK: Int32 = 0
comptime ERROR: Int32 = 1
comptime BAD_HANDLE: Int32 = 2
comptime BUSY: Int32 = 3

comptime _OpaquePtr = Pointer[NoneType, MutUntrackedOrigin]
comptime _SHLIB_EXT = ".dylib" if CompilationTarget.is_macos() else ".so"


struct _LoadedCore(Movable):
    """The process's handle to `libjudgment` / `libjudgment_store`, or why loading it failed."""

    var handle: Optional[OwnedDLHandle]
    var error: String

    def __init__(out self):
        # 1. If the executable was linked directly against libjudgment*, reuse the in-process symbols.
        try:
            var in_proc = OwnedDLHandle(RTLD.LAZY)
            _ = in_proc.get_function[UInt32]("jd_abi_version")
            self.handle = in_proc^
            self.error = String()
            return
        except:
            pass

        # 2. Explicit override via JUDGMENT_CORE.
        var explicit = getenv("JUDGMENT_CORE")
        if explicit.byte_length() > 0:
            try:
                self.handle = OwnedDLHandle(explicit)
                self.error = String()
                return
            except e:
                self.handle = None
                self.error = String("failed to load JUDGMENT_CORE '", explicit, "': ", e)
                return

        # 3. Search installed conda prefix, repository checkout, and dynamic loader search path.
        var candidates = List[String]()
        var prefix = getenv("CONDA_PREFIX")
        if prefix.byte_length() > 0:
            var store_p = String(prefix, "/lib/libjudgment_store", _SHLIB_EXT)
            var def_p = String(prefix, "/lib/libjudgment", _SHLIB_EXT)
            if exists(store_p):
                candidates.append(store_p^)
            if exists(def_p):
                candidates.append(def_p^)
        var dev_store = String(".cache/prebuilt-core/lib/libjudgment_store", _SHLIB_EXT)
        var dev_def = String(".cache/prebuilt-core/lib/libjudgment", _SHLIB_EXT)
        if exists(dev_store):
            candidates.append(dev_store^)
        if exists(dev_def):
            candidates.append(dev_def^)
        candidates.append(String("libjudgment_store", _SHLIB_EXT))
        candidates.append(String("libjudgment", _SHLIB_EXT))

        var last_err = String()
        for path in candidates:
            try:
                self.handle = OwnedDLHandle(path)
                self.error = String()
                return
            except e:
                last_err = String(e)

        self.handle = None
        self.error = String(
            "could not load libjudgment_store", _SHLIB_EXT, " or libjudgment", _SHLIB_EXT,
            " (checked $JUDGMENT_CORE, $CONDA_PREFIX/lib, .cache/prebuilt-core/lib, and loader path): ", last_err
        )


def _load_core() -> Optional[_OpaquePtr]:
    return rebind[_OpaquePtr](OwnedPointer(_LoadedCore()).unsafe_take_allocation().unsafe_leak())


def _keep_core_loaded(_p: Optional[_OpaquePtr]):
    # Keep the shared library mapped until process exit so late destructors and shared Mojo runtime state stay valid.
    pass


def _core_state() -> Pointer[_LoadedCore, MutUntrackedOrigin]:
    return rebind[Pointer[_LoadedCore, MutUntrackedOrigin]](
        _get_global["judgment.core_dl", _load_core, _keep_core_loaded]().value()
    )


def _sym[name: StaticString, ret: RegisterPassable = Int32]() raises LibError -> _DLCallable[ret, MutUntrackedOrigin]:
    """Resolve a symbol from the loaded core shared library, raising `LibError` on failure."""
    var state = _core_state()
    if not state[].handle:
        raise LibError(LibErrorKind.UNSUPPORTED, state[].error)
    try:
        return state[].handle.value().get_function[ret](String(name))
    except e:
        raise LibError(LibErrorKind.UNSUPPORTED, String("libjudgment is missing symbol ", name, ": ", e))


def _sym_store[name: StaticString, ret: RegisterPassable = Int32]() raises StoreError -> _DLCallable[ret, MutUntrackedOrigin]:
    """Resolve a Store symbol from the loaded core shared library, raising `StoreError` on failure."""
    var state = _core_state()
    if not state[].handle:
        raise StoreError(StoreErrorKind.LIBRARY, state[].error)
    try:
        return state[].handle.value().get_function[ret](String(name))
    except e:
        raise StoreError(
            StoreErrorKind.LIBRARY,
            String("this core was built without the Store (missing ", name, "): ", e),
        )


def _sym_or_abort[name: StaticString, ret: RegisterPassable = Int32]() -> _DLCallable[ret, MutUntrackedOrigin]:
    """Resolve a symbol for a non-raising or destructor call, aborting if unavailable."""
    var state = _core_state()
    if not state[].handle:
        abort(state[].error)
    try:
        return state[].handle.value().get_function[ret](String(name))
    except e:
        abort(String("libjudgment is missing symbol ", name, ": ", e))


def _bytes_free(p: Int):
    _sym_or_abort["jd_bytes_free", NoneType]()(p)


def _take_string(p: Int, n: Int) -> String:
    """Copy a core-allocated string and release the core's buffer."""
    var s = String()
    if n > 0:
        s = String(unsafe_from_utf8=Span(unsafe_ptr=Pointer[UInt8, ImmutAnyOrigin](unsafe_from_address=p), length=n))
    _bytes_free(p)
    return s^


def _ensure_core() raises LibError:
    """Refuse a core built by another toolchain or for another ABI: they would share one Mojo runtime."""
    var v = _sym["jd_abi_version", UInt32]()()
    if v != CLIENT_ABI_VERSION:
        raise LibError(LibErrorKind.UNSUPPORTED, String("libjudgment ABI ", v, " but the client expects ", CLIENT_ABI_VERSION))
    var p = 0
    var n = 0
    _ = _sym["jd_build_info", Int32]()(Int(Pointer(to=p)), Int(Pointer(to=n)))
    var info = _take_string(p, n)
    if info != BUILD_INFO:
        raise LibError(LibErrorKind.UNSUPPORTED, String("libjudgment was built as '", info, "' but the client expects '",
                                                        BUILD_INFO, "'"))


def _error(status: Int32, err: Int) -> LibError:
    if status == ERROR:
        var p = 0
        var n = 0
        _ = _sym_or_abort["jd_error_message", Int32]()(err, Int(Pointer(to=p)), Int(Pointer(to=n)))
        var message = _take_string(p, n)
        var kind = LibErrorKind(UInt8(_sym_or_abort["jd_error_kind", Int32]()(err)))
        var kk = _sym_or_abort["jd_error_kernel_kind", Int32]()(err)
        var kernel_kind = Optional[ErrorKind](None)
        if kk != 0:
            _ = _sym_or_abort["jd_error_kernel_name", Int32]()(err, Int(Pointer(to=p)), Int(Pointer(to=n)))
            kernel_kind = ErrorKind(UInt8(kk), _take_string(p, n))
        _sym_or_abort["jd_error_free", NoneType]()(err)
        return LibError(kind, message, kernel_kind)
    if status == BAD_HANDLE:
        return LibError(LibErrorKind.BAD_HANDLE, "a freed, stale or foreign handle")
    if status == BUSY:
        return LibError(LibErrorKind.BUSY, "the session or object is busy with another call")
    return LibError(LibErrorKind.UNSUPPORTED, String("unknown core status ", status))


def _check(status: Int32, err: Int) raises LibError:
    """Raise the refusal a status reports; return on `OK`."""
    if status != OK:
        raise _error(status, err)


def _check_store(status: Int32, err: Int) raises StoreError:
    """Raise the Store's refusal a status reports (a `StoreError`); return on `OK`."""
    if status == OK:
        return
    if status == ERROR and _sym_or_abort["jd_error_domain", Int32]()(err) == 1:
        var p = 0
        var n = 0
        _ = _sym_or_abort["jd_error_message", Int32]()(err, Int(Pointer(to=p)), Int(Pointer(to=n)))
        var message = _take_string(p, n)
        var kind = StoreErrorKind(UInt8(_sym_or_abort["jd_error_kind", Int32]()(err)))
        var offset = -1
        _ = _sym_or_abort["jd_error_offset", Int32]()(err, Int(Pointer(to=offset)))
        _sym_or_abort["jd_error_free", NoneType]()(err)
        raise StoreError(kind, message, Optional[Int](offset) if offset >= 0 else Optional[Int](None))
    var e = _error(status, err)
    # A refusal of the prebuilt core itself (a freed or busy object) in the Store's error type.
    raise StoreError(StoreErrorKind.LIBRARY, String(e))


def _check_or_abort(status: Int32, err: Int):
    """For a method the facade declares non-raising: abort on a refusal (only a freed, foreign or busy session)."""
    if status != OK:
        abort(String("libjudgment refused a non-raising call: ", _error(status, err)))


def _write_status(mut writer: Some[Writer], status: Int32, err: Int, p: Int, n: Int):
    if status == OK:
        writer.write(_take_string(p, n))
    else:
        writer.write("<", _error(status, err).kind, ">")


struct _SessionRef(Movable):
    """Owns a core session id; frees the session when the last client object of it goes."""

    var id: UInt64
    var owned: Bool

    def __init__(out self, id: UInt64, owned: Bool = True):
        self.id = id
        self.owned = owned

    def __deinit__(deinit self):
        # Borrowed session references (e.g. across a shared-library boundary) must not close the owner's session.
        if not self.owned or self.id == 0:
            return
        # Only a raw caller can hold the session busy here; wait for it rather than leak the session.
        while _sym_or_abort["jd_session_free", Int32]()(self.id) == BUSY:
            _ = external_call["sched_yield", Int32]()


struct _Handle(Movable):
    """Owns one slot of a session's table; 0 after the value was consumed."""

    var session: ArcPointer[_SessionRef]
    var h: UInt64
    var owned: Bool

    def __init__(out self, session: ArcPointer[_SessionRef], h: UInt64, owned: Bool = True):
        self.session = session.copy()
        self.h = h
        self.owned = owned

    def __deinit__(deinit self):
        # On a busy session the core queues the free and releases it on the session's next call.
        if self.owned and self.h != 0:
            _ = _sym_or_abort["jd_handle_free", Int32]()(self.session[].id, self.h)


struct _DataHandle(Movable):
    """Owns one slot of the process-wide data arena."""

    var h: UInt64
    var owned: Bool

    def __init__(out self, h: UInt64, owned: Bool = True):
        self.h = h
        self.owned = owned

    def __deinit__(deinit self):
        if self.owned and self.h != 0:
            _ = _sym_or_abort["jd_data_free", Int32]()(self.h)


def _put_u32(mut out: List[UInt8], v: Int):
    out.append(UInt8(v & 0xFF))
    out.append(UInt8((v >> 8) & 0xFF))
    out.append(UInt8((v >> 16) & 0xFF))
    out.append(UInt8((v >> 24) & 0xFF))


def _u32(p: Pointer[UInt8, ImmutAnyOrigin], at: Int) -> Int:
    return Int(p[at]) | (Int(p[at + 1]) << 8) | (Int(p[at + 2]) << 16) | (Int(p[at + 3]) << 24)


def _encode_strings(items: List[String]) -> List[UInt8]:
    """A string list: a little-endian u32 count, then each string's u32 length and bytes."""
    var buf = List[UInt8]()
    _put_u32(buf, len(items))
    for s in items:
        _put_u32(buf, s.byte_length())
        var src = s.unsafe_ptr()
        for j in range(s.byte_length()):
            buf.append(src[j])
    return buf^


def _decode_strings_at(src: Pointer[UInt8, ImmutAnyOrigin], start: Int) -> List[String]:
    var count = _u32(src, start)
    var at = start + 4
    var out = List[String]()
    for _ in range(count):
        var k = _u32(src, at)
        at += 4
        if k > 0:
            out.append(String(unsafe_from_utf8=Span(unsafe_ptr=src + at, length=k)))
        else:
            out.append(String())
        at += k
    return out^


def _decode_strings(p: Int, n: Int) -> List[String]:
    var out = _decode_strings_at(Pointer[UInt8, ImmutAnyOrigin](unsafe_from_address=p), 0)
    _bytes_free(p)
    return out^


def _decode_string_lists(p: Int, n: Int) -> List[List[String]]:
    var src = Pointer[UInt8, ImmutAnyOrigin](unsafe_from_address=p)
    var count = _u32(src, 0)
    var at = 4
    var out = List[List[String]]()
    for _ in range(count):
        var k = _u32(src, at)
        at += 4
        out.append(_decode_strings_at(src, at))
        at += k
    _bytes_free(p)
    return out^


def _decode_words_int(p: Int, n: Int) -> List[Int]:
    var src = Pointer[UInt64, ImmutAnyOrigin](unsafe_from_address=p)
    var out = List[Int](capacity=n)
    for i in range(n):
        out.append(Int(src[i]))
    _bytes_free(p)
    return out^


def _decode_words_uint64(p: Int, n: Int) -> List[UInt64]:
    var src = Pointer[UInt64, ImmutAnyOrigin](unsafe_from_address=p)
    var out = List[UInt64](capacity=n)
    for i in range(n):
        out.append(src[i])
    _bytes_free(p)
    return out^


def _decode_words_uint32(p: Int, n: Int) -> List[UInt32]:
    var src = Pointer[UInt64, ImmutAnyOrigin](unsafe_from_address=p)
    var out = List[UInt32](capacity=n)
    for i in range(n):
        out.append(UInt32(src[i]))
    _bytes_free(p)
    return out^


trait _FromHandle(Movable):
    def __init__(out self, *, _session: ArcPointer[_SessionRef], _handle: UInt64):
        ...


trait _FromDataHandle(Movable):
    def __init__(out self, *, _handle: UInt64):
        ...


def _decode_list[T: _FromHandle](session: ArcPointer[_SessionRef], p: Int, n: Int) -> List[T]:
    var src = Pointer[UInt64, ImmutAnyOrigin](unsafe_from_address=p)
    var out = List[T](capacity=n)
    for i in range(n):
        out.append(T(_session=session, _handle=src[i]))
    _bytes_free(p)
    return out^


def _decode_data_list[T: _FromDataHandle](p: Int, n: Int) -> List[T]:
    var src = Pointer[UInt64, ImmutAnyOrigin](unsafe_from_address=p)
    var out = List[T](capacity=n)
    for i in range(n):
        out.append(T(_handle=src[i]))
    _bytes_free(p)
    return out^


@fieldwise_init
struct Budget(ImplicitlyCopyable, Writable):
    """A count of steps that a call may still take, as `termbank.Budget`: a call that takes it updates `remaining`,
    also when the call fails."""

    var remaining: UInt64
    """The steps left."""

    def write_to(self, mut writer: Some[Writer]):
        """Write the remaining steps.

        Args:
            writer: The writer to write to.
        """
        writer.write("Budget(", self.remaining, ")")


struct _Writer(Movable):
    """Builds an argument's value buffer (bindings/generator/values.py)."""

    var buf: List[UInt8]

    def __init__(out self):
        self.buf = List[UInt8]()

    def address(self) -> Int:
        return Int(self.buf.unsafe_ptr())

    def word(mut self, v: UInt64, k: Int):
        for i in range(k):
            self.buf.append(UInt8((v >> UInt64(8 * i)) & 0xFF))

    def u8(mut self, v: UInt8):
        self.buf.append(v)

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
        for b in s.as_bytes():
            self.buf.append(b)


struct _Reader(Movable):
    """Reads a value buffer the core wrote, and releases it."""

    var p: Int
    var n: Int
    var at: Int

    def __init__(out self, p: Int, n: Int):
        self.p = p
        self.n = n
        self.at = 0

    def __deinit__(deinit self):
        if self.p != 0:
            _bytes_free(self.p)

    def _need(mut self, k: Int) raises LibError -> Int:
        if self.at + k > self.n:
            raise LibError(LibErrorKind.FORMAT, "a value from the core that ends early")
        var a = self.at
        self.at += k
        return a

    def byte(self, at: Int) -> UInt8:
        return Pointer[UInt8, ImmutAnyOrigin](unsafe_from_address=self.p + at)[]

    def word(mut self, k: Int) raises LibError -> UInt64:
        var a = self._need(k)
        var v: UInt64 = 0
        for i in range(k):
            v |= UInt64(self.byte(a + i)) << UInt64(8 * i)
        return v

    def u8(mut self) raises LibError -> UInt8:
        return UInt8(self.word(1))

    def u32(mut self) raises LibError -> UInt32:
        return UInt32(self.word(4))

    def u64(mut self) raises LibError -> UInt64:
        return self.word(8)

    def int(mut self) raises LibError -> Int:
        return Int(Int64(self.word(8)))

    def bool(mut self) raises LibError -> Bool:
        return self.word(1) != 0

    def f64(mut self) raises LibError -> Float64:
        var bits = self.word(8)
        return Pointer[Float64, ImmutAnyOrigin](unsafe_from_address=Int(Pointer(to=bits)))[]

    def count(mut self) raises LibError -> Int:
        return Int(self.word(4))

    def string(mut self) raises LibError -> String:
        var k = self.count()
        var a = self._need(k)
        if k == 0:
            return String()
        return String(unsafe_from_utf8=Span(unsafe_ptr=Pointer[UInt8, ImmutAnyOrigin](unsafe_from_address=self.p + a),
                                            length=k))

    def bytes(mut self, k: Int) raises LibError -> List[UInt8]:
        var a = self._need(k)
        var out = List[UInt8](capacity=k)
        for i in range(k):
            out.append(self.byte(a + i))
        return out^

    def finish(mut self) raises LibError:
        """Check that the value used the whole buffer, and release the buffer."""
        var ok = self.at == self.n
        _bytes_free(self.p)
        self.p = 0
        if not ok:
            raise LibError(LibErrorKind.FORMAT, "a value from the core with trailing bytes")
