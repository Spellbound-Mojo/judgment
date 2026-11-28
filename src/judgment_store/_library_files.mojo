"""Bounded native file primitives for proof-library directories.

Every name is resolved relative to a directory descriptor the caller pinned,
never followed through a symbolic link (`O_NOFOLLOW`, `AT_SYMLINK_NOFOLLOW`),
and every read and directory listing has an explicit byte and call capacity.
Linux uses the fixed `statx` and `linux_dirent64` layouts; 64-bit MacOS uses its
native `stat` and `dirent` layouts.
"""
from std.collections import Array
from std.ffi import c_int, c_size_t, c_ssize_t, external_call, get_errno
from std.sys import CompilationTarget
from std.sys.info import is_64bit
from ._fd import _Fd
from .errors import StoreError, StoreErrorKind
from ._identity_types import Identity
from termbank import sha256

comptime _MAX_PATH = 4095
"""The longest path, in bytes, a caller may name (Linux `PATH_MAX` less the NUL)."""
comptime _MAX_CALLS = 1024
"""The most `read` or `write` calls for one file; each moves at least one byte."""
comptime _MAX_ENTRIES = 1048576
"""The most entries one directory listing returns."""

comptime _O_WRONLY = 0x1
comptime _O_CREAT = 0x200 if CompilationTarget.is_macos() else 0x40
comptime _O_EXCL = 0x800 if CompilationTarget.is_macos() else 0x80
comptime _O_NONBLOCK = 0x4 if CompilationTarget.is_macos() else 0x800
comptime _O_DIRECTORY = (
    0x100000 if CompilationTarget.is_macos() else (0x10000 if CompilationTarget.is_x86() else 0x4000)
)
comptime _O_NOFOLLOW = (
    0x100 if CompilationTarget.is_macos() else (0x20000 if CompilationTarget.is_x86() else 0x10000)
)
comptime _O_CLOEXEC = 0x1000000 if CompilationTarget.is_macos() else 0x80000
comptime _AT_FDCWD = -2 if CompilationTarget.is_macos() else -100
comptime _AT_SYMLINK_NOFOLLOW = 0x20 if CompilationTarget.is_macos() else 0x100
comptime _AT_EMPTY_PATH = 0x1000
comptime _ENOENT = 2
comptime _EEXIST = 17
comptime _ELOOP: c_int = 62 if CompilationTarget.is_macos() else 40
comptime _ENOTDIR: c_int = 20
comptime _UTIME_NOW = -1 if CompilationTarget.is_macos() else (1 << 30) - 1


def _require_supported() raises StoreError:
    comptime if not ((CompilationTarget.is_linux() and (CompilationTarget.is_x86() or CompilationTarget.has_neon()) and is_64bit())
                     or (CompilationTarget.is_macos() and is_64bit())):
        raise StoreError(StoreErrorKind.VERSION, "proof-library files require Linux x86-64/aarch64 or 64-bit macOS")


def _os_error(operation: String, name: String) -> StoreError:
    var errno = Int(get_errno().value)
    return StoreError(StoreErrorKind.IO, String("library ", operation, " ", name, ": errno ", errno))


def _c_path(path: String) raises StoreError -> List[UInt8]:
    """Return the path's bytes and a NUL, refusing an empty, overlong or NUL-containing path.

    Args:
        path: A caller-supplied path.

    Returns:
        The NUL-terminated bytes.

    Raises:
        StoreError: `FORMAT` for an empty path or an embedded NUL, `LIMIT` for more than 4095 bytes.
    """
    var length = path.byte_length()
    if length == 0: raise StoreError(StoreErrorKind.FORMAT, "empty library path")
    if length > _MAX_PATH: raise StoreError(StoreErrorKind.LIMIT, "library path exceeds 4095 bytes")
    var result = List[UInt8](capacity=length + 1)
    for byte in path.as_bytes():
        if byte == 0: raise StoreError(StoreErrorKind.FORMAT, "NUL in library path")
        result.append(byte)
    result.append(0)
    return result^


def _c_name(name: String) raises StoreError -> List[UInt8]:
    """Return one directory entry's name and a NUL, refusing anything but a plain basename.

    Args:
        name: A basename: nonempty, at most 255 bytes, without `/` or NUL, and not `.` or `..`.

    Returns:
        The NUL-terminated bytes.

    Raises:
        StoreError: `FORMAT` for any other name.
    """
    var bytes = name.as_bytes()
    if len(bytes) == 0 or len(bytes) > 255 or name == "." or name == "..": raise StoreError(StoreErrorKind.FORMAT, "invalid library file name")
    var result = List[UInt8](capacity=len(bytes) + 1)
    for byte in bytes:
        if byte == 0 or byte == 47: raise StoreError(StoreErrorKind.FORMAT, "invalid library file name")
        result.append(byte)
    result.append(0)
    return result^


def _open_root(path: String, create: Bool) raises StoreError -> c_int:
    """Open a library directory, creating it (one level, mode 0755) when asked.

    The path itself may pass through symbolic links: it is the caller's choice
    of library. Everything inside is opened relative to the returned descriptor.

    Args:
        path: The library directory.
        create: Whether to create a missing directory; its parent must exist.

    Returns:
        A descriptor of the directory, which the caller must close.

    Raises:
        StoreError: `MISSING_DEPENDENCY` when the directory is absent and not created; `IO` when it cannot be opened.
    """
    _require_supported()
    var c_path = _c_path(path)
    if create:
        # The standard library declares `mkdir` with another signature.
        if external_call["mkdirat", c_int](c_int(_AT_FDCWD), c_path.unsafe_ptr(), UInt32(0o755)) < 0:
            if get_errno().value != _EEXIST: raise _os_error("mkdir", path)
        else:
            _sync_parent(path)
    var fd = external_call["open", c_int, num_fixed_args=2](c_path.unsafe_ptr(), c_int(_O_DIRECTORY | _O_CLOEXEC))
    if fd < 0:
        if get_errno().value == _ENOENT: raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("no library directory ", path))
        raise _os_error("open directory", path)
    return fd


def _sync_parent(path: String) raises StoreError:
    """Flush the directory that holds a newly created entry, so that the entry survives a crash.

    Args:
        path: The new entry's path; its parent is everything before the last `/`, or `.`.

    Raises:
        StoreError: `IO` when the parent cannot be opened or flushed.
    """
    var bytes = path.as_bytes()
    var split = -1
    for i in range(len(bytes)):
        if bytes[i] == 47: split = i
    var parent = List[UInt8]()
    if split < 0:
        parent.append(46)
    elif split == 0:
        parent.append(47)
    else:
        parent.extend(bytes[:split])
    parent.append(0)
    var fd = external_call["open", c_int, num_fixed_args=2](parent.unsafe_ptr(), c_int(_O_DIRECTORY | _O_CLOEXEC))
    if fd < 0: raise _os_error("open directory", "parent")
    var synced = external_call["fsync", c_int](fd)
    _ = external_call["close", c_int](fd)
    if synced < 0: raise _os_error("fsync", "parent")


def _random_token() raises StoreError -> String:
    """Draw 16 operating-system random bytes as 32 lowercase hexadecimal digits.

    Returns:
        The digits.

    Raises:
        StoreError: `IO` when random-byte generation fails or returns too little data.
    """
    var random = Array[UInt8, 16](fill=0)
    comptime if CompilationTarget.is_macos():
        if external_call["getentropy", c_int](random.unsafe_ptr(), c_size_t(16)) < 0:
            raise _os_error("getentropy", "token")
    else:
        var count = external_call["getrandom", c_ssize_t](random.unsafe_ptr(), c_size_t(16), UInt32(0))
        if count < 0: raise _os_error("getrandom", "token")
        if count != 16: raise StoreError(StoreErrorKind.IO, "library getrandom returned too few bytes")
    var digits = String("0123456789abcdef")
    var result = String()
    for i in range(16):
        var high = Int(random[i] >> 4)
        var low = Int(random[i] & 15)
        result += digits[byte=high:high + 1]
        result += digits[byte=low:low + 1]
    return result^


def _open_subdirectory(directory: c_int, name: String, create: Bool) raises StoreError -> Optional[c_int]:
    """Open a subdirectory without following a symbolic link, optionally creating it.

    Args:
        directory: The pinned parent directory.
        name: The subdirectory's basename.
        create: Whether to create it (mode 0755) when absent.

    Returns:
        A descriptor the caller must close, or None when it is absent and not created.

    Raises:
        StoreError: `FORMAT` when the name is a symbolic link or not a directory; `IO` for other failures.
    """
    var c_name = _c_name(name)
    if create:
        if external_call["mkdirat", c_int](directory, c_name.unsafe_ptr(), UInt32(0o755)) < 0 and get_errno().value != _EEXIST: raise _os_error("mkdir", name)
    var fd = external_call["openat", c_int, num_fixed_args=3](directory, c_name.unsafe_ptr(), c_int(_O_DIRECTORY | _O_NOFOLLOW | _O_CLOEXEC))
    if fd < 0:
        var errno = get_errno().value
        if errno == _ENOENT and not create: return None
        if errno == _ELOOP or errno == _ENOTDIR: raise StoreError(StoreErrorKind.FORMAT, String("library entry ", name, " is not a directory"))
        raise _os_error("open directory", name)
    return fd


def _close(fd: c_int, name: String) raises StoreError:
    """Close a raw descriptor once, never retrying.

    Args:
        fd: The descriptor.
        name: The file's name, for the diagnostic.

    Raises:
        StoreError: `IO` when `close` fails.
    """
    if external_call["close", c_int](fd) < 0: raise _os_error("close", name)


def _sync(fd: c_int, name: String) raises StoreError:
    """Flush a file or directory to stable storage.

    Args:
        fd: The descriptor.
        name: Its name, for the diagnostic.

    Raises:
        StoreError: `IO` when `fsync` fails.
    """
    if external_call["fsync", c_int](fd) < 0: raise _os_error("fsync", name)


@fieldwise_init
struct _Status(ImplicitlyCopyable):
    """What the operating system reports about one entry, without following a link."""

    var regular: Bool
    """Whether it is a regular file (not a link, directory, or device)."""
    var directory: Bool
    """Whether it is a directory."""
    var size: UInt64
    """Its length in bytes."""
    var mtime: Int64
    """Its modification time in seconds since the epoch."""
    var device: UInt64
    """Its native device identifier."""
    var inode: UInt64
    """Its inode number."""


def _read_u16(bytes: ImmPointer[UInt8, _], offset: Int) -> UInt64:
    return UInt64(bytes[unsafe_offset=offset]) | (UInt64(bytes[unsafe_offset=offset + 1]) << 8)


def _read_u32(bytes: ImmPointer[UInt8, _], offset: Int) -> UInt64:
    return (_read_u16(bytes, offset) | (_read_u16(bytes, offset + 2) << 16))


def _read_u64(bytes: ImmPointer[UInt8, _], offset: Int) -> UInt64:
    return _read_u32(bytes, offset) | (_read_u32(bytes, offset + 4) << 32)


def _status(directory: c_int, name: List[UInt8], flags: Int, what: String) raises StoreError -> Optional[_Status]:
    # `name` is NUL-terminated. Failure returns None and leaves errno for the caller.
    comptime if CompilationTarget.is_macos():
        # Darwin arm64: dev i32 @0, mode u16 @4, ino u64 @8,
        # mtime.tv_sec s64 @48, size s64 @96; sizeof(struct stat) = 144.
        var info = Array[UInt8, 144](fill=0)
        var result: c_int
        if flags == _AT_EMPTY_PATH:
            result = external_call["fstat", c_int](directory, info.unsafe_ptr())
        else:
            result = external_call["fstatat", c_int](directory, name.unsafe_ptr(), info.unsafe_ptr(), c_int(flags))
        if result < 0: return None
        var mode = _read_u16(info.unsafe_ptr(), 4) & UInt64(0o170000)
        return _Status(mode == UInt64(0o100000), mode == UInt64(0o040000),
                       _read_u64(info.unsafe_ptr(), 96), Int64(_read_u64(info.unsafe_ptr(), 48)),
                       _read_u32(info.unsafe_ptr(), 0), _read_u64(info.unsafe_ptr(), 8))
    else:
        # Linux statx: mask u32 @0, mode u16 @28, ino @32, size @40,
        # mtime.tv_sec @112, dev_major/minor u32 @136/@140. Requested mask:
        # TYPE|MODE (0x3), MTIME (0x40), INO (0x100), SIZE (0x200).
        var info = Array[UInt64, 32](fill=0)
        if external_call["statx", c_int](directory, name.unsafe_ptr(), c_int(flags), UInt32(0x343), info.unsafe_ptr()) < 0: return None
        if info[0] & UInt64(0x343) != UInt64(0x343): raise StoreError(StoreErrorKind.IO, String("library file ", what, " type, size or time unavailable"))
        var mode = (info[3] >> UInt64(32)) & UInt64(0o170000)
        return _Status(mode == UInt64(0o100000), mode == UInt64(0o040000), info[5], Int64(info[14]), info[17], info[4])


def _status_at(directory: c_int, name: String) raises StoreError -> Optional[_Status]:
    """Report a directory entry's status without following a symbolic link.

    Args:
        directory: The pinned directory.
        name: The entry's basename.

    Returns:
        Its status, or None when it does not exist.

    Raises:
        StoreError: `IO` when the status query fails otherwise, or does not report the type, size and time.
    """
    var c_name = _c_name(name)
    var status = _status(directory, c_name, _AT_SYMLINK_NOFOLLOW, name)
    if not status:
        if get_errno().value == _ENOENT: return None
        raise _os_error("status", name)
    return status


def _status_of(fd: c_int, name: String) raises StoreError -> _Status:
    """Report an open descriptor's status.

    Args:
        fd: The descriptor.
        name: Its name, for the diagnostic.

    Returns:
        Its status.

    Raises:
        StoreError: `IO` when the status query fails.
    """
    var empty: List[UInt8] = [0]
    var status = _status(fd, empty, _AT_EMPTY_PATH, name)
    if not status: raise _os_error("status", name)
    return status.value()


def _open_regular_at(directory: c_int, name: String) raises StoreError -> Optional[c_int]:
    """Open an existing regular file for reading, never through a symbolic link.

    Args:
        directory: The pinned directory.
        name: The file's basename.

    Returns:
        A read-only descriptor the caller must close, or None when the name does not exist.

    Raises:
        StoreError: `FORMAT` for a symbolic link or anything but a regular file; `IO` for other failures.
    """
    var c_name = _c_name(name)
    var fd = external_call["openat", c_int, num_fixed_args=3](directory, c_name.unsafe_ptr(), c_int(_O_NOFOLLOW | _O_NONBLOCK | _O_CLOEXEC))
    if fd < 0:
        var errno = get_errno().value
        if errno == _ENOENT: return None
        if errno == _ELOOP: raise StoreError(StoreErrorKind.FORMAT, String("library file ", name, " is a symbolic link"))
        raise _os_error("open", name)
    try:
        if not _status_of(fd, name).regular: raise StoreError(StoreErrorKind.FORMAT, String("library file ", name, " is not a regular file"))
    except error:
        _ = external_call["close", c_int](fd)
        raise error^
    return fd


def _read_descriptor(fd: c_int, name: String, max_bytes: Int) raises StoreError -> List[UInt8]:
    """Read a whole regular file from offset 0 with `pread`, up to a byte limit.

    The length is taken from the status query and checked against the limit before any
    allocation; a file that shrinks or grows during the read is refused.

    Args:
        fd: An open regular file.
        name: Its name, for the diagnostic.
        max_bytes: The largest admissible length.

    Returns:
        Its bytes.

    Raises:
        StoreError: `LIMIT` when it is longer than `max_bytes` or needs more than 1024 reads; `IO` for a failed or inconsistent read.
    """
    var size = _status_of(fd, name).size
    if max_bytes < 0 or size > UInt64(max_bytes): raise StoreError(StoreErrorKind.LIMIT, String("library file ", name, " exceeds its byte limit"))
    var length = Int(size)
    var data = List[UInt8](unsafe_uninit_length=length)
    var filled = 0
    var calls = 0
    while filled < length:
        if calls == _MAX_CALLS: raise StoreError(StoreErrorKind.LIMIT, String("library file ", name, " read-call capacity"))
        calls += 1
        var count = external_call["pread", c_ssize_t](fd, data.unsafe_ptr().unsafe_offset(filled), c_size_t(length - filled), Int64(filled))
        if count < 0: raise _os_error("read", name)
        if count == 0 or Int(count) > length - filled: raise StoreError(StoreErrorKind.IO, String("library file ", name, " changed during reading"), filled)
        filled += Int(count)
    var extra = Array[UInt8, 1](fill=0)
    var count = external_call["pread", c_ssize_t](fd, extra.unsafe_ptr(), c_size_t(1), Int64(length))
    if count < 0: raise _os_error("read", name)
    if count != 0: raise StoreError(StoreErrorKind.IO, String("library file ", name, " grew during reading"), length)
    return data^


def _read_file_at(directory: c_int, name: String, max_bytes: Int) raises StoreError -> Optional[List[UInt8]]:
    """Read a whole regular file, never through a symbolic link, up to a byte limit.

    Args:
        directory: The pinned directory.
        name: The file's basename.
        max_bytes: The largest admissible length.

    Returns:
        Its bytes, or None when the name does not exist.

    Raises:
        StoreError: `FORMAT` for a link or non-regular file, `LIMIT` for an oversize file, `IO` otherwise.
    """
    var opened = _open_regular_at(directory, name)
    if not opened: return None
    var fd = _Fd(opened.value())
    var data: List[UInt8]
    try:
        data = _read_descriptor(fd.fd, name, max_bytes)
    except error:
        _ = fd^.close()
        raise error^
    if fd^.close() != 0: raise StoreError(StoreErrorKind.IO, String("library close ", name))
    return data^


def _write_all(fd: c_int, data: Span[UInt8, _], name: String) raises StoreError:
    var offset = 0
    var calls = 0
    while offset < len(data):
        if calls == _MAX_CALLS: raise StoreError(StoreErrorKind.LIMIT, String("library file ", name, " write-call capacity"))
        calls += 1
        var count = external_call["write", c_ssize_t](fd, data.unsafe_ptr().unsafe_offset(offset), c_size_t(len(data) - offset))
        if count < 0: raise _os_error("write", name)
        if count == 0 or Int(count) > len(data) - offset: raise StoreError(StoreErrorKind.IO, String("library file ", name, " incomplete write"), offset)
        offset += Int(count)


@fieldwise_init
struct _FileId(Equatable, ImplicitlyCopyable):
    """A file's device and inode, which identify the file a name denotes."""

    var device: UInt64
    """The packed device number."""
    var inode: UInt64
    """The inode number."""

    def __eq__(self, other: Self) -> Bool:
        """Compare device and inode.

        Args:
            other: The other identity.

        Returns:
            Whether both name the same file.
        """
        return self.device == other.device and self.inode == other.inode


def _create_exclusive(directory: c_int, name: String, data: Span[UInt8, _]) raises StoreError -> Optional[_FileId]:
    """Create a new file with `O_CREAT | O_EXCL`, write and flush it and its directory.

    A partially written file is removed before a failure is raised.

    Args:
        directory: The pinned directory.
        name: The file's basename.
        data: Its contents.

    Returns:
        The new file's identity, or None when the name already exists.

    Raises:
        StoreError: `IO` when creation, writing or flushing fails.
    """
    var c_name = _c_name(name)
    var fd = external_call["openat", c_int, num_fixed_args=3](directory, c_name.unsafe_ptr(), c_int(_O_WRONLY | _O_CREAT | _O_EXCL | _O_NOFOLLOW | _O_CLOEXEC), UInt32(0o644))
    if fd < 0:
        if get_errno().value == _EEXIST: return None
        raise _os_error("create", name)
    var file = _Fd(fd)
    var id: _FileId
    try:
        _write_all(file.fd, data, name)
        _sync(file.fd, name)
        var status = _status_of(file.fd, name)
        id = _FileId(status.device, status.inode)
    except error:
        _ = file^.close()
        _ = external_call["unlinkat", c_int](directory, c_name.unsafe_ptr(), c_int(0))
        raise error^
    if file^.close() != 0:
        _ = external_call["unlinkat", c_int](directory, c_name.unsafe_ptr(), c_int(0))
        raise StoreError(StoreErrorKind.IO, String("library close ", name))
    _sync(directory, "directory")
    return id


def _file_id_at(directory: c_int, name: String) raises StoreError -> Optional[_FileId]:
    """Identify the file a name denotes, without following a link.

    Args:
        directory: The pinned directory.
        name: The basename.

    Returns:
        Its device and inode, or None when absent.

    Raises:
        StoreError: `IO` when the status query fails otherwise.
    """
    var status = _status_at(directory, name)
    if not status: return None
    return _FileId(status.value().device, status.value().inode)


def _unlink_at(directory: c_int, name: String) raises StoreError -> Bool:
    """Remove a directory entry that is not a directory; a symbolic link itself is removed.

    Args:
        directory: The pinned directory.
        name: The basename.

    Returns:
        Whether an entry was removed; False when it did not exist.

    Raises:
        StoreError: `IO` when `unlinkat` fails otherwise.
    """
    var c_name = _c_name(name)
    if external_call["unlinkat", c_int](directory, c_name.unsafe_ptr(), c_int(0)) < 0:
        if get_errno().value == _ENOENT: return False
        raise _os_error("unlink", name)
    return True


def _rename_at(directory: c_int, source: String, target: String) raises StoreError:
    """Atomically rename one entry of a directory over another.

    Args:
        directory: The pinned directory.
        source: The existing basename.
        target: The new basename, replaced if present.

    Raises:
        StoreError: `IO` when `renameat` fails.
    """
    var c_source = _c_name(source)
    var c_target = _c_name(target)
    if external_call["renameat", c_int](directory, c_source.unsafe_ptr(), directory, c_target.unsafe_ptr()) < 0: raise _os_error("rename", source)


struct _Staged(ImplicitlyCopyable):
    """How far one atomic write got: whether its temporary exists and whether it was renamed."""

    var temporary: Bool
    """Whether the temporary file exists under its own name."""
    var renamed: Bool
    """Whether it was renamed into place."""

    def __init__(out self):
        """Start with nothing created."""
        self.temporary = False
        self.renamed = False


def _write_temporary(directory: c_int, temporary: String, data: Span[UInt8, _], mut staged: _Staged) raises StoreError:
    """Create the temporary file afresh, write it, flush it and close it.

    A temporary of this name left by a crashed writer is removed first: the
    caller holds the library's `LOCK`, so it cannot be another live writer's.

    Args:
        directory: The pinned target directory.
        temporary: The temporary's basename.
        data: The contents.
        staged: Updated as soon as the temporary exists.

    Raises:
        StoreError: `IO` when any operation fails; the temporary may remain, as `staged` reports.
    """
    _ = _unlink_at(directory, temporary)
    var c_name = _c_name(temporary)
    var fd = external_call["openat", c_int, num_fixed_args=3](directory, c_name.unsafe_ptr(), c_int(_O_WRONLY | _O_CREAT | _O_EXCL | _O_NOFOLLOW | _O_CLOEXEC), UInt32(0o644))
    if fd < 0: raise _os_error("create", temporary)
    staged.temporary = True
    var file = _Fd(fd)
    try:
        _write_all(file.fd, data, temporary)
        _sync(file.fd, temporary)
    except error:
        _ = file^.close()
        raise error^
    if file^.close() != 0: raise StoreError(StoreErrorKind.IO, String("library close ", temporary))


@fieldwise_init
struct _Entry(Copyable, Movable):
    """One directory entry: its name and the `d_type` the kernel reported."""

    var name: String
    """The entry's basename."""
    var type: UInt8
    """`DT_REG` 8, `DT_DIR` 4, `DT_LNK` 10, or `DT_UNKNOWN` 0, among others."""


def _list_directory_macos(directory: c_int, max_entries: Int) raises StoreError -> List[_Entry]:
    var dot: Array[UInt8, 2] = [46, 0]
    var fd = external_call["openat", c_int, num_fixed_args=3](directory, dot.unsafe_ptr(), c_int(_O_DIRECTORY | _O_CLOEXEC))
    if fd < 0: raise _os_error("open directory", ".")
    var owner = _Fd(fd)
    var result = List[_Entry]()
    try:
        if max_entries < 0: raise StoreError(StoreErrorKind.LIMIT, "invalid library directory entry capacity")
        var limit = min(max_entries, _MAX_ENTRIES)
        var seen = 0
        var buffer = List[UInt8](length=32768, fill=0)
        var base = Array[Int64, 1](fill=0)
        var calls = 0
        while True:
            if calls > limit + 3: raise StoreError(StoreErrorKind.LIMIT, "library directory read-call capacity")
            calls += 1
            # Darwin makes getdirentries a link error with 64-bit inodes. Its
            # native 64-bit-inode operation is SYS_getdirentries64 (344).
            var count = external_call["syscall", c_int, num_fixed_args=1](c_int(344), owner.fd,
                buffer.unsafe_ptr(), c_int(len(buffer)), base.unsafe_ptr())
            if count < 0: raise _os_error("getdirentries64", "directory")
            if count == 0: break
            if Int(count) > len(buffer): raise StoreError(StoreErrorKind.IO, "inconsistent directory read")
            var at = 0
            while at < Int(count):
                # Darwin dirent: reclen u16 @16, namlen u16 @18, type u8 @20, name @21.
                if Int(count) - at < 22: raise StoreError(StoreErrorKind.FORMAT, "truncated directory record", at)
                var pointer = buffer.unsafe_ptr()
                var reclen = Int(_read_u16(pointer, at + 16))
                var namelen = Int(_read_u16(pointer, at + 18))
                if reclen < 22 or reclen > Int(count) - at or namelen >= reclen - 21:
                    raise StoreError(StoreErrorKind.FORMAT, "invalid directory record length", at)
                if buffer[at + 21 + namelen] != 0:
                    raise StoreError(StoreErrorKind.FORMAT, "unterminated directory entry name", at)
                var ascii = True
                var bytes = List[UInt8](capacity=namelen)
                for i in range(namelen):
                    var byte = buffer[at + 21 + i]
                    if byte >= 128: ascii = False
                    bytes.append(byte)
                var name = String(unsafe_from_utf8=Span(bytes)) if ascii else String()
                if not ascii or (name != "." and name != ".."):
                    if seen == limit: raise StoreError(StoreErrorKind.LIMIT, "library directory entry capacity")
                    seen += 1
                    if ascii: result.append(_Entry(name^, buffer[at + 20]))
                at += reclen
    except error:
        _ = owner^.close()
        raise error^
    if owner^.close() != 0: raise StoreError(StoreErrorKind.IO, "library close directory")
    return result^


def _getdents64(fd: c_int, buffer: MutPointer[UInt8, _], size: c_size_t) -> c_ssize_t:
    comptime if CompilationTarget.is_macos():
        return -1
    else:
        return external_call["getdents64", c_ssize_t](fd, buffer, size)


def _list_directory(directory: c_int, max_entries: Int) raises StoreError -> List[_Entry]:
    """List a bounded directory snapshot without changing the caller's offset."""
    comptime if CompilationTarget.is_macos():
        return _list_directory_macos(directory, max_entries)
    else:
        return _list_directory_linux(directory, max_entries)


def _list_directory_linux(directory: c_int, max_entries: Int) raises StoreError -> List[_Entry]:
    """List a directory's entries other than `.` and `..`, in the kernel's order.

    Names with a byte outside ASCII cannot be library files and are omitted,
    though they count against the capacity.

    A fresh descriptor of the same directory is read with `getdents64` into a
    fixed 32 KiB buffer, so the caller's descriptor offset is unchanged.

    Args:
        directory: The pinned directory.
        max_entries: The most entries to return.

    Returns:
        The entries; callers sort them when order matters.

    Raises:
        StoreError: `LIMIT` for more than `max_entries` entries; `FORMAT` for a malformed record; `IO` when reading fails.
    """
    var dot: Array[UInt8, 2] = [46, 0]
    var fd = external_call["openat", c_int, num_fixed_args=3](directory, dot.unsafe_ptr(), c_int(_O_DIRECTORY | _O_CLOEXEC))
    if fd < 0: raise _os_error("open directory", ".")
    var owner = _Fd(fd)
    var result = List[_Entry]()
    try:
        if max_entries < 0: raise StoreError(StoreErrorKind.LIMIT, "invalid library directory entry capacity")
        var limit = min(max_entries, _MAX_ENTRIES)
        var seen = 0
        var buffer = List[UInt8](length=32768, fill=0)
        # Each call either returns 0 (the end) or at least one entry, and the
        # entry count (with `.` and `..`) is capped, so the loop ends within
        # limit + 4 calls.
        var calls = 0
        while True:
            if calls > limit + 3: raise StoreError(StoreErrorKind.LIMIT, "library directory read-call capacity")
            calls += 1
            var count = _getdents64(owner.fd, buffer.unsafe_ptr(), c_size_t(len(buffer)))
            if count < 0: raise _os_error("getdents64", "directory")
            if count == 0: break
            if Int(count) > len(buffer): raise StoreError(StoreErrorKind.IO, "inconsistent directory read")
            var at = 0
            while at < Int(count):
                # linux_dirent64: d_ino u64, d_off s64, d_reclen u16 @16, d_type u8 @18, name @19.
                if Int(count) - at < 20: raise StoreError(StoreErrorKind.FORMAT, "truncated directory record", at)
                var reclen = Int(buffer[at + 16]) | (Int(buffer[at + 17]) << 8)
                if reclen < 20 or reclen > Int(count) - at: raise StoreError(StoreErrorKind.FORMAT, "invalid directory record length", at)
                var end = at + 19
                while end < at + reclen and buffer[end] != 0:
                    end += 1
                if end == at + reclen: raise StoreError(StoreErrorKind.FORMAT, "unterminated directory entry name", at)
                var ascii = True
                for i in range(at + 19, end):
                    if buffer[i] >= 128: ascii = False
                var name = String(unsafe_from_utf8=Span(buffer)[at + 19:end]) if ascii else String()
                if not ascii or (name != "." and name != ".."):
                    if seen == limit: raise StoreError(StoreErrorKind.LIMIT, "library directory entry capacity")
                    seen += 1
                    if ascii: result.append(_Entry(name^, buffer[at + 18]))
                at += reclen
    except error:
        _ = owner^.close()
        raise error^
    if owner^.close() != 0: raise StoreError(StoreErrorKind.IO, "library close directory")
    return result^


def _now() raises StoreError -> Int64:
    """Read the real-time clock.

    Returns:
        Seconds since the epoch.

    Raises:
        StoreError: `IO` when `clock_gettime` fails.
    """
    var time = Array[Int64, 2](fill=0)
    if external_call["clock_gettime", c_int](c_int(0), time.unsafe_ptr()) < 0: raise _os_error("clock_gettime", "CLOCK_REALTIME")
    return time[0]


def _process_id() -> Int:
    """Return this process's id.

    Returns:
        The value of `getpid`.
    """
    return Int(external_call["getpid", c_int]())


def _set_mtime_at(directory: c_int, name: String, seconds: Optional[Int64]) raises StoreError:
    """Set an entry's access and modification times, without following a link.

    Args:
        directory: The pinned directory.
        name: The basename.
        seconds: The time in seconds since the epoch, or None for the present (`UTIME_NOW`).

    Raises:
        StoreError: `IO` when `utimensat` fails.
    """
    var c_name = _c_name(name)
    var times = Array[Int64, 4](fill=0)
    if seconds:
        times[0] = seconds.value()
        times[2] = seconds.value()
    else:
        times[1] = Int64(_UTIME_NOW)
        times[3] = Int64(_UTIME_NOW)
    if external_call["utimensat", c_int](directory, c_name.unsafe_ptr(), times.unsafe_ptr(), c_int(_AT_SYMLINK_NOFOLLOW)) < 0: raise _os_error("utimensat", name)


def _file_hash(data: Span[UInt8, _]) -> Identity:
    """Hash a library file's bytes; its name is this hash in lowercase hexadecimal.

    Args:
        data: The file's complete bytes.

    Returns:
        Their plain SHA-256, without a domain prefix.
    """
    return Identity(sha256(data))


def _hex_digit(byte: UInt8) -> Int:
    if byte >= 48 and byte <= 57: return Int(byte) - 48
    if byte >= 97 and byte <= 102: return Int(byte) - 87
    return -1


def _parse_hash(text: Span[UInt8, _]) -> Optional[Identity]:
    """Parse exactly 64 lowercase hexadecimal digits.

    Args:
        text: The digits.

    Returns:
        The 32 bytes they denote, or None for any other text, including uppercase digits.
    """
    if len(text) != 64: return None
    var bytes = Array[UInt8, 32](fill=0)
    for i in range(32):
        var high = _hex_digit(text[2 * i])
        var low = _hex_digit(text[2 * i + 1])
        if high < 0 or low < 0: return None
        bytes[i] = UInt8(high * 16 + low)
    return Identity(bytes^)
