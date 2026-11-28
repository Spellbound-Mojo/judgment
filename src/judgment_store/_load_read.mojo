"""Kernel-free read and digest step shared by ordinary and speculative loading."""
from std.ffi import c_int
from termbank import Budget
from ._library_files import _file_hash, _read_descriptor
from .container import _charge
from .errors import StoreError, StoreErrorKind
from ._identity_types import Identity


def _read_partition_descriptor(fd: c_int, file: Identity, length: Int,
                               mut budget: Budget) raises StoreError -> List[UInt8]:
    """Read a borrowed descriptor with the sequential charges and errors.

    The snapshot owner validates and retains the descriptor. This helper
    neither closes it nor captures the owner; pread leaves its offset alone.
    """
    _charge(budget, length, 0)
    _charge(budget, length, 0)
    var data: List[UInt8]
    try:
        data = _read_descriptor(fd, String(file, ".jlp"), length)
    except error:
        if error.kind == StoreErrorKind.LIMIT: raise StoreError(StoreErrorKind.DIGEST, "partition is longer than the manifest says")
        raise error^
    if len(data) != length or not (_file_hash(data) == file): raise StoreError(StoreErrorKind.DIGEST, String("partition ", file, " does not hash to its name"))
    return data^
