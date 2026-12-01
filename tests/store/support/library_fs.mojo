"""Filesystem and manifest helpers shared by proof-DAG library tests."""
from std.ffi import c_int, external_call
from std.sys.info import CompilationTarget
from std.testing import assert_equal
from judgment_store import Identity, StoreError, sha256
from judgment_store._library_files import _Staged, _list_directory, _open_root, _rename_at, _write_temporary
from judgment_store._manifest import _Manifest, _ManifestPartition, _encode_manifest
from termbank import Budget

comptime _STEPS: UInt64 = 1 << 40


def bytes_of(text: String) -> List[UInt8]:
    var result = List[UInt8]()
    result.extend(text.as_bytes())
    return result^


def hash_of(data: Span[UInt8, _]) -> Identity:
    return Identity(sha256(data))


def remove_tree(path: String) raises:
    var fd = _open_root(path, False)
    var entries = _list_directory(fd, 1 << 20)
    _ = external_call["close", c_int](fd)
    for entry in entries:
        var child = String(path, "/", entry.name)
        if entry.type == 4:
            remove_tree(child)
        else:
            var c = bytes_of(child)
            c.append(0)
            assert_equal(external_call["unlink", c_int](c.unsafe_ptr()), c_int(0))
    var c = bytes_of(path)
    c.append(0)
    assert_equal(external_call["rmdir", c_int](c.unsafe_ptr()), c_int(0))


def write_file(directory: String, name: String, data: Span[UInt8, _]) raises:
    var fd = _open_root(directory, False)
    var staged = _Staged()
    _write_temporary(fd, String(name, ".writing"), data, staged)
    _rename_at(fd, String(name, ".writing"), name)
    _ = external_call["close", c_int](fd)


def names_in(directory: String) raises -> List[String]:
    var fd = _open_root(directory, False)
    var entries = _list_directory(fd, 1 << 20)
    _ = external_call["close", c_int](fd)
    var result = List[String]()
    for e in entries:
        result.append(e.name)
    return result^


def open_fd_count() raises -> Int:
    """Number of currently open file descriptors in this process (Linux `/proc/self/fd`, macOS `/dev/fd`)."""
    comptime if CompilationTarget.is_macos():
        return len(names_in("/dev/fd"))
    return len(names_in("/proc/self/fd"))


def manifest_of(names: List[String], parts: List[List[UInt8]], parent: Optional[Identity]) raises StoreError -> List[UInt8]:
    var partitions = List[_ManifestPartition]()
    for i in range(len(names)):
        partitions.append(_ManifestPartition(names[i], 0, hash_of(parts[i]), len(parts[i]), 0, hash_of(parts[i]), [], 0, 0, 0, 0))
    var budget = Budget(_STEPS)
    return _encode_manifest(_Manifest([], parent, partitions^, [], [], []), budget)
