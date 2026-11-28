"""The Python client's runtime: loading the core, ownership, marshalling, errors and overload dispatch.

The core is `libjudgment.so`, built by `pixi run build-core`, or its Store
variant `libjudgment_store.so` (`pixi run build-core-store`), which has the
same functions and the Store's. It is not relocatable in version 1: the
package finds it through the `JUDGMENT_CORE` environment variable or in the
repository's build directory, where it takes the Store variant when that is
built. On a core without the Store, the Store's functions raise
`JudgmentError` of kind `UNSUPPORTED`.

Ownership. Every Python object owns one core handle and holds its `Session`
object, so a session is freed after the last of its objects. Handles are
released by `weakref.finalize`, also when the garbage collector runs on
another thread: a free that meets a busy session is queued by the core and
released on the session's next call. Copyable values (expressions, facts,
steps, ...) are immutable, so Python references to one object share its
handle. A method that consumes a movable value would spend its argument once
the core has taken it; `build_library` only borrows its `poly`. Objects
(profiles, libraries) belong to no session and are freed by their finalizer.

Values. Records (`ExactValue`, `TheoremInfo`, ...) are plain Python values;
apn integers are `int` and rationals `fractions.Fraction` (an `int` is
accepted for a rational); they cross in the value encoding of `abi.json`.

Threads. `ctypes` releases the GIL during every core call. One session takes
one call at a time: a call on a busy session raises `JudgmentError` of kind
`BUSY`, except for methods the facade declares non-raising, which wait.
"""

from ._abi import ABI_VERSION as _CLIENT_ABI

import ctypes
import json
from ctypes import byref, c_char_p, c_int32, c_int64, c_uint32, c_uint64, c_void_p
from enum import IntEnum
from fractions import Fraction
import operator
import os
from pathlib import Path
import struct
import sys
import threading
import time
import weakref

_OK, _ERROR, _BAD_HANDLE, _BUSY = 0, 1, 2, 3
_EMPTY = object()
"""The default of a list parameter: an empty list (a fresh one per call)."""
_DEFAULT = object()
"""The default of a parameter whose default is an expression: evaluated per call."""


class LibErrorKind(IntEnum):
    """The facade's `LibErrorKind`, with the same codes."""

    KERNEL = 1
    SHAPE = 2
    NO_MATCH = 3
    LIMIT = 4
    WRONG_KERNEL = 5
    UNSUPPORTED = 6
    FORMAT = 7
    BAD_HANDLE = 8
    BUSY = 9

    def __str__(self):
        """The kind's name, as Mojo writes a `LibErrorKind`."""
        return self.name

    __format__ = object.__format__


class ErrorKind:
    """The kernel's kind of a `KERNEL` refusal: its code and name.

    The kernel's kinds are class attributes (`ErrorKind.ILL_TYPED`, ...), so `error.kernel_kind ==
    ErrorKind.NAME_CLASH` compares as in Mojo.
    """

    __slots__ = ('code', 'name')

    def __init__(self, code, name):
        self.code = code
        self.name = name

    def __eq__(self, other):
        return isinstance(other, ErrorKind) and other.code == self.code

    def __hash__(self):
        return hash(self.code)

    def __str__(self):
        return self.name

    def __repr__(self):
        return f'ErrorKind({self.code}, {self.name!r})'

    def __reduce__(self):
        return (ErrorKind, (self.code, self.name))


class StoreErrorKind(IntEnum):
    """The Store's `StoreErrorKind`, with the same codes."""

    FORMAT = 1
    DIGEST = 2
    IDENTITY = 3
    MISSING_DEPENDENCY = 4
    KERNEL = 5
    LIBRARY = 6
    REPLAY = 7
    VERSION = 8
    LIMIT = 9
    IO = 10
    CONFLICT = 11
    LOCKED = 12

    def __str__(self):
        return self.name

    __format__ = object.__format__


class StoreError(Exception):
    """A refusal of the Store, as the Mojo `StoreError`: `kind` (a `StoreErrorKind`), `message`, and `offset` (a
    byte offset, or None)."""

    def __init__(self, kind, message, offset=None):
        try:
            self.kind = StoreErrorKind(kind)
        except ValueError:
            self.kind = int(kind)  # a kind this package does not know: still a StoreError, written UNKNOWN
        self.message = message
        self.offset = offset
        super().__init__(str(self))

    def __reduce__(self):
        return (StoreError, (int(self.kind), self.message, self.offset))

    def __str__(self):
        at = f' at byte {self.offset}' if self.offset is not None else ''
        return f'{getattr(self.kind, "name", "UNKNOWN")}{at}: {self.message}'


class Budget:
    """The facade's `Budget`: the steps a call may still take. A call that takes a budget updates `remaining`, also
    when it fails. One call uses a budget at a time: a call while another call on any thread holds the same budget
    raises `JudgmentError` of kind `BUSY` (as `termbank.Budget` is a value one Mojo call holds `mut`)."""

    __slots__ = ('remaining', '_lock')

    def __init__(self, remaining):
        self.remaining = _need_int(remaining, 'remaining', 'uint64')
        self._lock = threading.Lock()

    def __repr__(self):
        return f'Budget({self.remaining})'

    __str__ = __repr__

    def __copy__(self):
        return Budget(self.remaining)

    def __deepcopy__(self, memo):
        return Budget(self.remaining)

    def __reduce__(self):
        return (Budget, (self.remaining,))


def _need_budget(budget, name):
    if not isinstance(budget, Budget):
        raise TypeError(f'{name}: expected Budget, got {type(budget).__name__}')


def _budget_take(budget, name):
    """Hold the budget for one call; returns the core's in/out word."""
    if not budget._lock.acquire(blocking=False):
        raise JudgmentError(LibErrorKind.BUSY, None, f'{name}: the Budget is in use by another call')
    try:
        return c_uint64(_need_int(budget.remaining, f'{name}.remaining', 'uint64'))
    except BaseException:
        budget._lock.release()
        raise


def _budget_give(budget, word):
    """Write back what the call left (the core writes it after the call, also on failure) and release the budget."""
    budget.remaining = word.value
    budget._lock.release()


def _set_kernel_kinds(kinds):
    """Install the kernel's `ErrorKind` constants (from the ABI description) as class attributes."""
    for name, code in kinds.items():
        setattr(ErrorKind, name, ErrorKind(code, name))


class JudgmentError(Exception):
    """A refusal, as the Mojo API reports it: `kind`, `kernel_kind` (an `ErrorKind` for `KERNEL`, else None) and
    `message`.

    `str(error)` is the Mojo `LibError` text: `KIND(kernel kind): message`. Errors pickle and copy.
    """

    def __init__(self, kind, kernel_kind, message):
        self.kind = LibErrorKind(kind)
        self.kernel_kind = kernel_kind
        self.message = message
        super().__init__(str(self))

    def __reduce__(self):
        return (JudgmentError, (int(self.kind), self.kernel_kind, self.message))

    def __str__(self):
        k = f'({self.kernel_kind})' if self.kernel_kind else ''
        return f'{self.kind.name}{k}: {self.message}'


# ---------------------------------------------------------------------------
# Loading

_SHLIB_EXT = '.dylib' if sys.platform == 'darwin' else '.so'


def _installed_library():
    """Find `libjudgment_store` or `libjudgment` in a bundled wheel or installed conda/Python prefix."""
    candidates = [
        Path(__file__).resolve().parent / '_lib',
        Path(sys.prefix) / 'lib',
    ]
    conda_prefix = os.environ.get('CONDA_PREFIX', '').strip()
    if conda_prefix:
        candidates.append(Path(conda_prefix) / 'lib')
    # Package under <prefix>/lib/pythonX.Y/site-packages/judgment/_core.py -> <prefix>/lib.
    pkg_lib = Path(__file__).resolve().parents[3]
    if pkg_lib.name == 'lib':
        candidates.append(pkg_lib)
    seen = set()
    for directory in candidates:
        resolved = directory.resolve()
        if resolved in seen or not resolved.is_dir():
            continue
        seen.add(resolved)
        for name in (f'libjudgment_store{_SHLIB_EXT}', f'libjudgment{_SHLIB_EXT}'):
            path = resolved / name
            if path.is_file():
                return path
    return None


def _library_path():
    """`JUDGMENT_CORE` as an absolute path, the build directory of a repository checkout (the
    Store variant when it is built there, else the default core), or the installed prefix's `lib/`.

    The identity check (`_verify_core`) runs after the library is loaded: it guards against a mismatched build,
    not against a hostile library, and is not a security boundary.
    """
    explicit = os.environ.get('JUDGMENT_CORE')
    if explicit:
        return Path(explicit).expanduser().resolve()
    repo = Path(__file__).resolve().parents[3]
    if (repo / 'pixi.toml').is_file() and (repo / 'bindings' / 'abi.json').is_file():
        lib = repo / '.cache' / 'prebuilt-core' / 'lib'
        store, default = lib / f'libjudgment_store{_SHLIB_EXT}', lib / f'libjudgment{_SHLIB_EXT}'
        return store if _store_is_current(repo, lib) else default
    installed = _installed_library()
    if installed is not None:
        return installed
    raise ImportError(
        f'libjudgment{_SHLIB_EXT} not found in {Path(sys.prefix) / "lib"} or a repository checkout ({repo}); '
        f'reinstall the judgment package or set JUDGMENT_CORE to the path of libjudgment{_SHLIB_EXT}.')


def _store_is_current(repo, lib):
    """Whether the repository's Store variant was built from the packages now built and no earlier than the
    default core: `pixi run build-core` or `build-store` alone leaves an older Store variant behind."""
    s_stamp, d_stamp = lib / 'libjudgment_store.stamp', lib / 'libjudgment.stamp'
    packages = lib / 'libjudgment_store.packages.json'
    if not ((lib / f'libjudgment_store{_SHLIB_EXT}').is_file() and s_stamp.is_file() and packages.is_file()):
        return False
    if d_stamp.is_file() and s_stamp.stat().st_mtime < d_stamp.stat().st_mtime:
        return False
    try:
        built = json.loads(packages.read_text())
        return all((repo / 'build' / f'{name}.stamp').read_text().strip() == key for name, key in built.items())
    except (OSError, ValueError):
        return False


_RUNTIME_PRELOADED = []


def _preload_mojo_runtime():
    """Preload Modular's Mojo runtime libraries from site-packages/modular/lib or an active prefix."""
    candidates = [
        Path(__file__).resolve().parents[1] / 'modular' / 'lib',
        Path(sys.prefix) / 'lib',
    ]
    conda_prefix = os.environ.get('CONDA_PREFIX', '').strip()
    if conda_prefix:
        candidates.append(Path(conda_prefix) / 'lib')
    libs = (
        f'libMSupportGlobals{_SHLIB_EXT}',
        f'libAsyncRTRuntimeGlobals{_SHLIB_EXT}',
        f'libKGENCompilerRTShared{_SHLIB_EXT}',
    )
    for directory in candidates:
        if not directory.is_dir():
            continue
        if not (directory / libs[-1]).is_file():
            continue
        for name in libs:
            lib_path = directory / name
            if lib_path.is_file():
                _RUNTIME_PRELOADED.append(ctypes.CDLL(str(lib_path), mode=ctypes.RTLD_GLOBAL))
        return True
    return False


def _load():
    path = _library_path()
    if not path.is_file():
        raise ImportError(
            f'libjudgment{_SHLIB_EXT} not found at {path}. Build it with `pixi run build-core`, or set JUDGMENT_CORE '
            'to its path. The prebuilt core is not relocatable in version 1: it must stay where the build put it, '
            'inside the pixi environment that built it.')
    try:
        return ctypes.CDLL(str(path))
    except OSError:
        if _preload_mojo_runtime():
            return ctypes.CDLL(str(path))
        raise


_lib = _load()

_abi_first = _lib.jd_abi_version
_abi_first.restype = c_uint32
_abi_first.argtypes = []
if _abi_first() != _CLIENT_ABI:
    raise ImportError(f'{_lib._name} speaks ABI {_abi_first()}, but this package speaks ABI {_CLIENT_ABI}: rebuild '
                      'the core (`pixi run build-core`) or use the package generated with it')


def _fn(name, argtypes, variant='default'):
    """A core function; one of the Store variant's that this core lacks raises `UNSUPPORTED` when called."""
    try:
        f = getattr(_lib, name)
    except AttributeError:
        if variant != 'store':
            raise

        def missing(*args, **kwargs):
            raise JudgmentError(LibErrorKind.UNSUPPORTED, None,
                                f'this core ({_lib._name}) was built without the Store; build libjudgment_store with '
                                '`pixi run build-core-store`, or set JUDGMENT_CORE to it')
        return missing
    f.argtypes = argtypes
    f.restype = c_int32
    return f


_abi_version = _lib.jd_abi_version
_abi_version.restype = c_uint32
_abi_version.argtypes = []
_build_info = _fn('jd_build_info', [ctypes.c_void_p, ctypes.c_void_p])
_bytes_free = _lib.jd_bytes_free
_bytes_free.argtypes = [c_int64]
_bytes_free.restype = None
_error_kind = _fn('jd_error_kind', [c_int64])
_error_domain = _fn('jd_error_domain', [c_int64])
_error_offset = _fn('jd_error_offset', [c_int64, ctypes.c_void_p])
_error_kernel_kind = _fn('jd_error_kernel_kind', [c_int64])
_error_kernel_name = _fn('jd_error_kernel_name', [c_int64, ctypes.c_void_p, ctypes.c_void_p])
_error_message = _fn('jd_error_message', [c_int64, ctypes.c_void_p, ctypes.c_void_p])
_error_free = _lib.jd_error_free
_error_free.argtypes = [c_int64]
_error_free.restype = None
_session_free = _fn('jd_session_free', [c_uint64])
_handle_free = _fn('jd_handle_free', [c_uint64, c_uint64])
_handle_free_deferred = _fn('jd_handle_free_deferred', [c_uint64, c_uint64])
_data_free = _fn('jd_data_free', [c_uint64])


def build_info():
    """The core's build identity: toolchain, package version, ABI, generator hash and shim hash."""
    p, n = c_int64(0), c_int64(0)
    _build_info(byref(p), byref(n))
    return _take_text(p.value, n.value)


def _verify_core(abi_version, generator_hash):
    """Refuse a core generated from another ABI description than this package."""
    v = _abi_version()
    if v != abi_version:
        raise ImportError(f'libjudgment ABI {v}, but this package was generated for ABI {abi_version}')
    info = build_info()
    if f'generator {generator_hash};' not in info:
        raise ImportError(f'libjudgment was built as {info!r}, but this package was generated for generator '
                          f'{generator_hash}; rebuild the core (`pixi run build-core`) or regenerate the package')


def _yield():
    os.sched_yield()


def _backoff(attempt):
    """Wait before retrying a busy session: yield a few times, then sleep up to 1 ms; returns the next attempt."""
    if _FORKED:
        raise _forked_error()
    if attempt < 8:
        os.sched_yield()
    else:
        time.sleep(min(1e-3, 1e-6 * (1 << min(attempt - 8, 10))))
    return attempt + 1


# ---------------------------------------------------------------------------
# Fork


_FORKED = False
_API_GLOBALS = []


def _forked_error():
    return RuntimeError('the judgment core cannot be used in a process forked from one that loaded it: the Mojo '
                        'runtime and the sessions belong to the parent. Create sessions in the child after a fresh '
                        'import, or use the "spawn" start method.')


def _refuse_in_child(*args, **kwargs):
    raise _forked_error()


def _after_fork_in_child():
    """Disable finalizers and refuse calls: the child shares the parent's handles but not its threads."""
    global _FORKED
    _FORKED = True
    for module_globals in _API_GLOBALS:
        for name in list(module_globals):
            if name.startswith('_F_'):
                module_globals[name] = _refuse_in_child


def _register_api(module_globals):
    _API_GLOBALS.append(module_globals)


if hasattr(os, 'register_at_fork'):
    os.register_at_fork(after_in_child=_after_fork_in_child)


# ---------------------------------------------------------------------------
# Errors


def _error(st, err):
    if st == _ERROR:
        e = err.value
        try:
            p, n = c_int64(0), c_int64(0)
            _error_message(e, byref(p), byref(n))
            message = _take_bytes(p.value, n.value).decode('utf-8', 'replace')
            kind = _error_kind(e)
            if _error_domain(e) == 1:
                off = c_int64(-1)
                _error_offset(e, byref(off))
                return StoreError(kind, message, None if off.value < 0 else off.value)
            kk = _error_kernel_kind(e)
            kernel = None
            if kk:
                _error_kernel_name(e, byref(p), byref(n))
                kernel = ErrorKind(kk, _take_bytes(p.value, n.value).decode('utf-8', 'replace'))
        finally:
            _error_free(e)
        return JudgmentError(kind, kernel, message)
    if st == _BAD_HANDLE:
        return JudgmentError(LibErrorKind.BAD_HANDLE, None, 'a freed, stale or foreign handle')
    if st == _BUSY:
        return JudgmentError(LibErrorKind.BUSY, None, 'the session or object is busy with another call')
    return JudgmentError(LibErrorKind.UNSUPPORTED, None, f'unknown core status {st}')


def _check(st, err):
    if st != _OK:
        raise _error(st, err)


# ---------------------------------------------------------------------------
# Objects and ownership


_CLASSES = {}


class _Handle:
    """The base of every bound type: one core handle, its session, and its finalizer."""

    __slots__ = ('_h', '_s', '_id', '_fin', '__weakref__')

    def __repr__(self):
        return f'<judgment.{type(self).__name__} handle {getattr(self, "_h", 0):#x}>'

    def __reduce_ex__(self, protocol):
        raise TypeError(f'a judgment.{type(self).__name__} cannot be pickled: it names a value inside this '
                        "process's core; rebuild it in the other process")

    def __copy__(self):
        return self  # copyable values are immutable and share one handle; a copy is the same object

    def __deepcopy__(self, memo):
        return self


def _register(*classes):
    """Record the generated classes by name, for dispatch and wrapping; user subclasses are not entered."""
    for cls in classes:
        _CLASSES[cls.__name__] = cls


def _free_handle(sid, h):
    # Queue only: a finalizer may run on any thread (the garbage collector's), and must never make another
    # thread's ordinary call on the session see BUSY.
    if h and not _FORKED:
        _handle_free_deferred(sid, h)


def _free_data(h):
    if h and not _FORKED:
        _data_free(h)


_SESSION_FREE_PATIENCE = 5.0
"""Seconds a session's free waits for a call on another thread to finish; after that the session is leaked."""


def _free_session(sid):
    if _FORKED:
        return
    deadline = time.monotonic() + _SESSION_FREE_PATIENCE
    attempt = 0
    while _session_free(sid) == _BUSY:
        if time.monotonic() > deadline:
            return  # leak rather than hang (at exit, a daemon thread may hold the session forever)
        attempt = _backoff(attempt)


def _init_handle(obj, session, h):
    obj._h = h
    obj._s = session
    obj._fin = weakref.finalize(obj, _free_handle, session._id, h)


def _init_data(obj, h):
    obj._h = h
    obj._s = None
    obj._fin = weakref.finalize(obj, _free_data, h)


def _init_session(obj, sid):
    obj._h = 0
    obj._s = None
    obj._id = sid
    obj._fin = weakref.finalize(obj, _free_session, sid)


def _wrap(cls, session, h):
    obj = cls.__new__(cls)
    _init_handle(obj, session, h)
    return obj


def _wrap_data(cls, h):
    obj = cls.__new__(cls)
    _init_data(obj, h)
    return obj


def _wrap_session(sid):
    obj = _CLASSES['Session'].__new__(_CLASSES['Session'])
    _init_session(obj, sid)
    return obj


def _spend(obj):
    """A consumed movable value: its slot now belongs to the core's call; the object refuses further use."""
    if obj._h:
        obj._fin.detach()
        obj._h = 0


def _h(value, cls):
    if not isinstance(value, cls):
        raise TypeError(f'expected {cls.__name__}, got {type(value).__name__}')
    return value._h


def _scope(value):
    """The session of an object (or the session itself)."""
    if isinstance(value, _CLASSES['Session']):
        return value
    if not isinstance(value, _Handle) or value._s is None:
        raise TypeError(f'expected a session-owned value, got {type(value).__name__}')
    return value._s


def _list_scope(values, component):
    values = _list(values, 'list')
    if not values:
        raise JudgmentError(LibErrorKind.SHAPE, None, 'an empty list names no session')
    return _scope(values[0][component])


def _session_id(value):
    if not isinstance(value, _CLASSES['Session']):
        raise TypeError(f'expected Session, got {type(value).__name__}')
    return value._id


def _no_truth(self):
    raise TypeError(f'a {type(self).__name__} has no truth value: `==` builds an equation; compare identities '
                    'with same_as()')


# ---------------------------------------------------------------------------
# Marshalling


def _text(value):
    if not isinstance(value, str):
        raise TypeError(f'expected str, got {type(value).__name__}')
    return str.encode(value, 'utf-8')


_RANGES = {'int': (-(1 << 63), (1 << 63) - 1), 'uint64': (0, (1 << 64) - 1), 'uint32': (0, (1 << 32) - 1),
           'uint8': (0, 255)}


def _need_int(value, name, kind='int'):
    """The int value (via `operator.index`) in the range of the Mojo parameter's type; out of range is refused."""
    if isinstance(value, bool):
        raise TypeError(f'{name}: expected int, got bool')
    try:
        value = operator.index(value)
    except TypeError:
        raise TypeError(f'{name}: expected int, got {type(value).__name__}') from None
    lo, hi = _RANGES[kind]
    if not lo <= value <= hi:
        raise OverflowError(f'{name}: {value} is outside the range of the Mojo {kind} parameter [{lo}, {hi}]')
    return value


def _list(value, name):
    """A list parameter: a list or tuple (as dispatch requires), materialized once."""
    if isinstance(value, list):
        return value
    if isinstance(value, tuple):
        return list(value)
    raise TypeError(f'{name}: expected a list or tuple, got {type(value).__name__}')


def _need_bool(value, name):
    if not isinstance(value, bool):
        raise TypeError(f'{name}: expected bool, got {type(value).__name__}')


def _int_item(value):
    return _need_int(value, 'item') & 0xFFFFFFFFFFFFFFFF  # an Int's two's-complement word; the core reads it as Int


def _nested(rows, name, item):
    """A list of lists as words: each row's length, then its items; each row is materialized once."""
    out = []
    for row in _list(rows, name):
        row = _list(row, name)
        out.append(len(row))
        out += [item(x) for x in row]
    return _words(out)


def _words(values):
    values = list(values)
    return (c_uint64 * len(values))(*values)


def _encode_strings(values):
    out = bytearray(len(values).to_bytes(4, 'little'))
    for v in values:
        b = _text(v)
        out += len(b).to_bytes(4, 'little')
        out += b
    return bytes(out)


def _take_bytes(p, n):
    """Copy a core-allocated buffer and release it, whatever happens next."""
    try:
        return ctypes.string_at(p, n) if n > 0 else b''
    finally:
        _bytes_free(p)


def _take_text(p, n):
    return _take_bytes(p, n).decode('utf-8')


def _decode_strings_at(raw, at):
    count = int.from_bytes(raw[at:at + 4], 'little')
    at += 4
    out = []
    for _ in range(count):
        k = int.from_bytes(raw[at:at + 4], 'little')
        at += 4
        out.append(raw[at:at + k].decode('utf-8'))
        at += k
    return out


def _take_strings(p, n):
    return _decode_strings_at(_take_bytes(p, n), 0)


def _take_string_lists(p, n):
    raw = _take_bytes(p, n)
    count = int.from_bytes(raw[0:4], 'little')
    at, out = 4, []
    for _ in range(count):
        k = int.from_bytes(raw[at:at + 4], 'little')
        at += 4
        out.append(_decode_strings_at(raw, at))
        at += k
    return out


def _take_words(p, n):
    try:
        return list((c_uint64 * n).from_address(p)) if n > 0 else []
    finally:
        _bytes_free(p)


def _take_ints(p, n):
    """A list of Mojo `Int`s: the words read back as signed 64-bit values."""
    return [w - (1 << 64) if w >= (1 << 63) else w for w in _take_words(p, n)]


# ---------------------------------------------------------------------------
# Objects: process-wide values (profiles, libraries) with one owner


class _Object(_Handle):
    """The base of an object type: one core object handle, released by its finalizer (or spent when consumed)."""

    __slots__ = ()

    def __copy__(self):
        raise TypeError(f'a judgment.{type(self).__name__} is movable, not copyable (the facade type is Movable)')

    def __deepcopy__(self, memo):
        return self.__copy__()


def _free_object(free, h):
    if h and not _FORKED:
        free(h)  # a claimed object is released when its call ends


def _init_object(obj, h):
    obj._h = h
    obj._s = None
    obj._fin = weakref.finalize(obj, _free_object, type(obj)._FREE, h)


def _wrap_object(cls, h):
    obj = cls.__new__(cls)
    _init_object(obj, h)
    return obj


# ---------------------------------------------------------------------------
# Records and the value encoding (bindings/generator/values.py)


class _Record:
    """The base of a record: a plain value with the facade's fields."""

    __slots__ = ()
    _FIELDS = ()

    def __repr__(self):
        return f'{type(self).__name__}({", ".join(f"{n}={getattr(self, n)!r}" for n in self._FIELDS)})'


def _make(cls, values):
    obj = cls.__new__(cls)
    for n, v in zip(cls._FIELDS, values):
        setattr(obj, n, v)
    return obj


def _need_record(value, cls, name):
    if not isinstance(value, cls):
        raise TypeError(f'{name}: expected {cls.__name__}, got {type(value).__name__}')
    return value


def _tuple(value, k, name):
    if not isinstance(value, (tuple, list)) or len(value) != k:
        raise TypeError(f'{name}: expected a tuple of {k}, got {value!r}')
    return value


def _dict(value, name):
    if not isinstance(value, dict):
        raise TypeError(f'{name}: expected a dict, got {type(value).__name__}')
    return value


class _Writer:
    """Builds an argument's value buffer, checking each value's type and range."""

    __slots__ = ('buf',)

    def __init__(self):
        self.buf = bytearray()

    def _word(self, v, k):
        self.buf += v.to_bytes(k, 'little')

    def u8(self, v, name):
        self._word(_need_int(v, name, 'uint8'), 1)

    def u32(self, v, name):
        self._word(_need_int(v, name, 'uint32'), 4)

    def u64(self, v, name):
        self._word(_need_int(v, name, 'uint64'), 8)

    def int(self, v, name):
        self._word(_need_int(v, name) & 0xFFFFFFFFFFFFFFFF, 8)

    def bool(self, v, name):
        _need_bool(v, name)
        self.buf.append(1 if v else 0)

    def f64(self, v, name):
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            raise TypeError(f'{name}: expected float, got {type(v).__name__}')
        self.buf += struct.pack('<d', float(v))

    def count(self, k):
        if k >= 1 << 32:
            raise OverflowError('a list, dictionary or string of 2^32 or more items')
        self._word(k, 4)

    def string(self, v, name):
        b = _text(v)
        self.count(len(b))
        self.buf += b

    def raw(self, v, k, name):
        if not isinstance(v, (bytes, bytearray)) or len(v) != k:
            raise TypeError(f'{name}: expected {k} bytes')
        self.buf += v

    def handle(self, v, cls, name):
        self._word(_h(v, cls), 8)


class _Reader:
    """Reads a value buffer the core wrote."""

    __slots__ = ('data', 'at')

    def __init__(self, data):
        self.data = data
        self.at = 0

    def _take(self, k):
        if self.at + k > len(self.data):
            raise JudgmentError(LibErrorKind.FORMAT, None, 'a value from the core that ends early')
        b = self.data[self.at:self.at + k]
        self.at += k
        return b

    def _word(self, k):
        return int.from_bytes(self._take(k), 'little')

    def u8(self):
        return self._word(1)

    def u32(self):
        return self._word(4)

    def u64(self):
        return self._word(8)

    def int(self):
        w = self._word(8)
        return w - (1 << 64) if w >= 1 << 63 else w

    def bool(self):
        return self._word(1) != 0

    def f64(self):
        return struct.unpack('<d', self._take(8))[0]

    def count(self):
        return self._word(4)

    def string(self):
        return self._take(self.count()).decode('utf-8')

    def raw(self, k):
        return bytes(self._take(k))

    def finish(self):
        if self.at != len(self.data):
            raise JudgmentError(LibErrorKind.FORMAT, None, 'a value from the core with trailing bytes')


def _encode(enc, value, name):
    w = _Writer()
    enc(w, value, name)
    return bytes(w.buf)


def _take_value(p, n, scope, dec):
    r = _Reader(_take_bytes(p, n))
    v = dec(r, scope)
    r.finish()
    return v


def _record_text(fn, enc, value):
    """A record's `write_to` text, which the core writes."""
    b = _encode(enc, value, 'value')
    err, p, n = c_int64(0), c_int64(0), c_int64(0)
    st = fn(b, len(b), byref(p), byref(n), byref(err))
    _check(st, err)
    return _take_text(p.value, n.value)


# apn numbers: an int, and a Fraction (an int is accepted for a rational)


def _enc_integer(w, v, name):
    if isinstance(v, bool):
        raise TypeError(f'{name}: expected int, got bool')
    if not isinstance(v, int):
        try:
            v = operator.index(v)
        except TypeError:
            raise TypeError(f'{name}: expected int, got {type(v).__name__}') from None
    mag = abs(v)
    b = mag.to_bytes((mag.bit_length() + 7) // 8, 'little')
    w.buf.append(1 if v < 0 else 0)
    w.count(len(b))
    w.buf += b


def _dec_integer(r):
    sign = r.u8()
    mag = int.from_bytes(r._take(r.count()), 'little')
    return -mag if sign else mag


def _rational(v, name):
    if isinstance(v, bool):
        raise TypeError(f'{name}: expected a rational (int or Fraction), got bool')
    if isinstance(v, int):
        return Fraction(v)
    if isinstance(v, Fraction):
        return v
    raise TypeError(f'{name}: expected a rational (int or Fraction), got {type(v).__name__}')


def _enc_rational(w, v, name):
    q = _rational(v, name)
    _enc_integer(w, q.numerator, name)
    _enc_integer(w, q.denominator, name)


def _dec_rational(r):
    n = _dec_integer(r)
    return Fraction(n, _dec_integer(r))


class ComplexBall(_Record):
    """An exact enclosure of a complex number: the real part lies within `real_rad` of `real_mid`, the imaginary
    part within `imag_rad` of `imag_mid` (all `Fraction`s). The clients' view of apn's `ComplexBall`."""

    __slots__ = ('real_mid', 'real_rad', 'imag_mid', 'imag_rad')
    _FIELDS = __slots__

    def __init__(self, real_mid, real_rad, imag_mid, imag_rad):
        self.real_mid, self.real_rad, self.imag_mid, self.imag_rad = real_mid, real_rad, imag_mid, imag_rad


def _dec_complex_ball(r):
    return ComplexBall(_dec_rational(r), _dec_rational(r), _dec_rational(r), _dec_rational(r))


class PolyTerm(_Record):
    """The kernel's `PolyTerm`: a monomial (a list of (indeterminate, exponent)) and a rational coefficient."""

    __slots__ = ('monomial', 'coefficient')
    _FIELDS = __slots__

    def __init__(self, monomial, coefficient):
        self.monomial = monomial
        self.coefficient = coefficient

    def __eq__(self, other):
        if type(other) is not type(self):
            return NotImplemented
        return [tuple(m) for m in self.monomial] == [tuple(m) for m in other.monomial] and \
            _rational(self.coefficient, 'coefficient') == _rational(other.coefficient, 'coefficient')

    __hash__ = None

    def __str__(self):
        return _record_text(_W_POLY_TERM, _enc_poly_term, self)


class PolyValue(_Record):
    """The kernel's `PolyValue`: a list of `PolyTerm`s."""

    __slots__ = ('terms',)
    _FIELDS = __slots__

    def __init__(self, terms=_DEFAULT):
        self.terms = [] if terms is _DEFAULT else terms

    def __eq__(self, other):
        if type(other) is not type(self):
            return NotImplemented
        return list(self.terms) == list(other.terms)

    __hash__ = None

    def __str__(self):
        return _record_text(_W_POLY_VALUE, _enc_poly_value, self)


def _enc_poly_term(w, v, name):
    v = _need_record(v, PolyTerm, name)
    mono = _list(v.monomial, name + '.monomial')
    w.count(len(mono))
    for m in mono:
        x, e = _tuple(m, 2, name + '.monomial')
        w.int(x, name + '.monomial')
        w.u32(e, name + '.monomial')
    _enc_rational(w, v.coefficient, name + '.coefficient')


def _dec_poly_term(r):
    mono = [(r.int(), r.u32()) for _ in range(r.count())]
    return PolyTerm(mono, _dec_rational(r))


def _enc_poly_value(w, v, name):
    v = _need_record(v, PolyValue, name)
    terms = _list(v.terms, name + '.terms')
    w.count(len(terms))
    for x in terms:
        _enc_poly_term(w, x, name + '.terms')


def _dec_poly_value(r):
    return PolyValue([_dec_poly_term(r) for _ in range(r.count())])


class LiteralValue(_Record):
    """The kernel's `LiteralValue`: an integer (`int`), a rational (`Fraction`) or a polynomial (`PolyValue`)."""

    __slots__ = ('_value',)
    _FIELDS = ()

    def __init__(self, value):
        if isinstance(value, bool) or not isinstance(value, (int, Fraction, PolyValue)):
            raise TypeError(f'LiteralValue takes an int, a Fraction or a PolyValue, not {type(value).__name__}')
        self._value = value

    def is_integer(self):
        return isinstance(self._value, int)

    def is_polynomial(self):
        return isinstance(self._value, PolyValue)

    def integer(self):
        if not self.is_integer():
            raise ValueError('the literal value is not an integer')
        return self._value

    def rational(self):
        """The rational, or the integer as a rational (as the kernel's); `ValueError` for a polynomial."""
        if self.is_polynomial():
            raise ValueError('the literal value is a polynomial, not a rational')
        return Fraction(self._value)

    def polynomial(self):
        if not self.is_polynomial():
            raise ValueError('the literal value is not a polynomial')
        return self._value

    def __eq__(self, other):
        if type(other) is not type(self):
            return NotImplemented
        return type(self._value) is type(other._value) and self._value == other._value

    __hash__ = None

    def __repr__(self):
        return f'LiteralValue({self._value!r})'

    def __str__(self):
        return _record_text(_W_LITERAL_VALUE, _enc_literal_value, self)


def _enc_literal_value(w, v, name):
    v = _need_record(v, LiteralValue, name)
    if v.is_integer():
        w.buf.append(1)
        _enc_integer(w, v._value, name)
    elif v.is_polynomial():
        w.buf.append(3)
        _enc_poly_value(w, v._value, name)
    else:
        w.buf.append(2)
        _enc_rational(w, v._value, name)


def _dec_literal_value(r):
    tag = r.u8()
    if tag == 1:
        return LiteralValue(_dec_integer(r))
    if tag == 2:
        return LiteralValue(_dec_rational(r))
    if tag == 3:
        return LiteralValue(_dec_poly_value(r))
    raise JudgmentError(LibErrorKind.FORMAT, None, f'a literal value from the core with tag {tag}')


_W_POLY_TERM = _fn('jd_poly_term_write', [c_char_p, c_int64, c_void_p, c_void_p, c_void_p])
_W_POLY_VALUE = _fn('jd_poly_value_write', [c_char_p, c_int64, c_void_p, c_void_p, c_void_p])
_W_LITERAL_VALUE = _fn('jd_literal_value_write', [c_char_p, c_int64, c_void_p, c_void_p, c_void_p])


# ---------------------------------------------------------------------------
# Overload dispatch


def _matches(kind, value):
    if kind.startswith('optional:'):
        return value is None or _matches(kind[len('optional:'):], value)
    if kind == 'str':
        return isinstance(value, str)
    if kind == 'int':
        return isinstance(value, int) and not isinstance(value, bool)
    if kind == 'bool':
        return isinstance(value, bool)
    if kind == 'list':
        return isinstance(value, (list, tuple))
    if kind in ('int64', 'beyond_int64'):  # a [python_ranged] pair: Int64 calls the machine overload
        if not isinstance(value, int) or isinstance(value, bool):
            return False
        return (-(1 << 63) <= value < (1 << 63)) == (kind == 'int64')
    if kind == 'rational':
        return isinstance(value, (int, Fraction)) and not isinstance(value, bool)
    if kind == 'float':
        return isinstance(value, (int, float)) and not isinstance(value, bool)
    if kind == 'dict':
        return isinstance(value, dict)
    if kind == 'tuple':
        return isinstance(value, (tuple, list))
    if kind == 'bytes':
        return isinstance(value, (bytes, bytearray))
    if kind == 'Budget':
        return isinstance(value, Budget)
    cls = _CLASSES.get(kind)
    return cls is not None and isinstance(value, cls)


def _try_bind(spec, args, kwargs):
    """The values for one overload's parameters, or None when the call does not fit it."""
    values = [None] * len(spec)
    filled = [False] * len(spec)
    args = list(args)
    i = 0
    for k, (name, kind, has_default, default, kw_only, variadic) in enumerate(spec):
        if variadic:
            values[k] = list(args[i:])
            filled[k] = True
            i = len(args)
            continue
        if kw_only or i >= len(args):
            continue
        values[k] = args[i]
        filled[k] = True
        i += 1
    if i < len(args):
        return None
    names = {s[0]: k for k, s in enumerate(spec)}
    for key, value in kwargs.items():
        k = names.get(key)
        if k is None or filled[k] or spec[k][5]:
            return None
        values[k] = value
        filled[k] = True
    for k, (name, kind, has_default, default, kw_only, variadic) in enumerate(spec):
        if not filled[k]:
            if not has_default:
                return None
            values[k] = [] if default == '_EMPTY' else _default_value(default)
            continue
        if variadic:
            if not all(_matches(kind, v) for v in values[k]):
                return None
        elif not _matches(kind, values[k]):
            return None
    return values


def _default_value(text):
    if text in ('True', 'False', 'None'):
        return {'True': True, 'False': False, 'None': None}[text]
    if text.startswith('"'):
        return text[1:-1]
    return int(text)


def _bind(table, receiver, args, kwargs, operator, name):
    """Call the one overload whose parameters the arguments fit; the generator has excluded ambiguous pairs."""
    for impl, spec in table:
        values = _try_bind(spec, args, kwargs)
        if values is not None:
            return impl(receiver, *values) if receiver is not None else impl(*values)
    if operator:
        return NotImplemented
    kinds = ', '.join(type(a).__name__ for a in args)
    raise TypeError(f'{name}: no overload takes ({kinds}{", " if args and kwargs else ""}'
                    f'{", ".join(f"{k}=" for k in kwargs)})')
