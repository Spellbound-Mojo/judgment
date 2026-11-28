"""The bounded, checksummed JDGB container envelope.

Section payloads are opaque here. The manifest and partition readers
validate their contents and required sections. No kernel handle is read.
"""
from .errors import _charge
from std.collections import Array
from termbank import Budget, TERMBANK_FORMAT

from .errors import StoreError, StoreErrorKind
from termbank import sha256

comptime _HEADER_SIZE = 61
comptime _DIGEST_SIZE = 32
comptime _MIN_SIZE = _HEADER_SIZE + _DIGEST_SIZE
comptime _CONTAINER_FORMAT: UInt32 = 2
comptime _KERNEL_COMMIT = "75e6f10571889b69f37ab91c16181f80f00a885a"
"""The kernel commit the Store's writers record in a container header."""


struct ContainerLimits(ImplicitlyCopyable):
    """Bound serialized bytes, individual payloads, and the number of sections."""

    var max_bytes: Int
    """Maximum container length including the header and digest; defaults to 64 MiB."""
    var max_section_bytes: Int
    """Maximum payload length of one section; defaults to 64 MiB."""
    var max_sections: Int
    """Maximum number of sections; defaults to nine. A proof-DAG partition (kind 6, ST9.1) needs ten."""

    def __init__(out self, max_bytes: Int = 67108864, max_section_bytes: Int = 67108864, max_sections: Int = 9):
        """Configure limits that the reader and writer validate before use.

        Args:
            max_bytes: Nonnegative limit on the complete serialized length.
            max_section_bytes: Nonnegative limit on each section's payload.
            max_sections: Nonnegative section-count limit; this does not enable unknown tags.
        """
        self.max_bytes = max_bytes
        self.max_section_bytes = max_section_bytes
        self.max_sections = max_sections


def _check_limits(limits: ContainerLimits) raises StoreError:
    if limits.max_bytes < 0 or limits.max_section_bytes < 0 or limits.max_sections < 0: raise StoreError(StoreErrorKind.LIMIT, "container limits must be nonnegative")


def _allowed(kind: UInt8, tag: UInt32) -> Bool:
    # Library manifests (ST7.3) have eight sections; proof-DAG partitions (ST9.1) have ten.
    return (kind == 4 and tag >= 1 and tag <= 8) or (kind == 6 and tag >= 1 and tag <= 10)


def _check_kind(kind: UInt8) raises StoreError:
    if kind != 4 and kind != 6: raise StoreError(StoreErrorKind.FORMAT, "unknown container kind", 56)


def _check_commit(data: Span[UInt8, _]) raises StoreError:
    if len(data) != 40: raise StoreError(StoreErrorKind.FORMAT, "kernel commit must have 40 hexadecimal digits", 12)
    for i in range(40):
        var byte = data[i]
        if not ((byte >= 48 and byte <= 57) or (byte >= 97 and byte <= 102) or (byte >= 65 and byte <= 70)): raise StoreError(StoreErrorKind.FORMAT, "invalid hexadecimal kernel commit", 16 + i)


def _read(data: Span[UInt8, _], at: Int, width: Int, end: Int) raises StoreError -> UInt64:
    # Width is a fixed 4 or 8 at each call site; subtraction precedes addition.
    if at > end or width > end - at: raise StoreError(StoreErrorKind.FORMAT, "truncated integer field", at)
    var value: UInt64 = 0
    for i in range(width):
        value |= UInt64(data[at + i]) << UInt64(8 * i)
    return value


def _append(mut data: List[UInt8], value: UInt64, width: Int):
    for i in range(width):
        data.append(UInt8(value >> UInt64(8 * i)))


struct ContainerWriter(Movable):
    """Write sections in strictly increasing tag order and append their container digest.

    Validation and budget admission precede each mutation. A refused
    section leaves this writer unchanged. Finalization consumes the writer.
    """

    var _data: List[UInt8]
    var _kind: UInt8
    var _count: UInt32
    var _last_tag: UInt32
    var _limits: ContainerLimits

    def __init__(out self, kind: UInt8, kernel_commit: String, mut budget: Budget, limits: ContainerLimits = ContainerLimits()) raises StoreError:
        """Write the version-two header using the current termbank format.

        Args:
            kind: Four for a library manifest or six for a proof-DAG partition.
            kernel_commit: The writer's 40-digit hexadecimal kernel revision, recorded verbatim.
            budget: Charged 61 steps before the header is allocated and written.
            limits: Limits retained for subsequent section additions and finalization.

        Raises:
            StoreError: `FORMAT` for invalid metadata, or `LIMIT` for invalid limits or insufficient resources.
        """
        _check_limits(limits)
        _check_kind(kind)
        _check_commit(kernel_commit.as_bytes())
        if limits.max_bytes < _MIN_SIZE: raise StoreError(StoreErrorKind.LIMIT, "container header and digest exceed byte limit", 0)
        _charge(budget, _HEADER_SIZE, 0)
        self._data = List[UInt8](capacity=_MIN_SIZE)
        self._data.extend(String("JDGB").as_bytes())
        _append(self._data, UInt64(_CONTAINER_FORMAT), 4)
        _append(self._data, UInt64(TERMBANK_FORMAT), 4)
        _append(self._data, 40, 4)
        self._data.extend(kernel_commit.as_bytes())
        self._data.append(kind)
        _append(self._data, 0, 4)
        self._kind = kind
        self._count = 0
        self._last_tag = 0
        self._limits = limits

    def section(mut self, tag: UInt32, data: List[UInt8], mut budget: Budget) raises StoreError:
        """Append a permitted section after validating its order, size, and budget.

        Args:
            tag: A known tag allowed by this kind, greater than every previously added tag.
            data: The opaque payload to copy; the writer retains no reference to this list.
            budget: Charged the 12-byte section header plus its payload before any mutation.

        Raises:
            StoreError: `FORMAT` for an unknown, disallowed, duplicate, or out-of-order tag; `LIMIT` for size, count, or budget exhaustion.
        """
        var at = len(self._data)
        if not _allowed(self._kind, tag) or tag <= self._last_tag: raise StoreError(StoreErrorKind.FORMAT, "invalid or unordered section tag", at)
        if UInt64(self._count) >= UInt64(self._limits.max_sections): raise StoreError(StoreErrorKind.LIMIT, "section count exceeds limit", 57)
        if len(data) > self._limits.max_section_bytes: raise StoreError(StoreErrorKind.LIMIT, "section payload exceeds byte limit", at + 4)
        # The invariant includes space for the final digest. Never sum unchecked lengths.
        var available = self._limits.max_bytes - at - _DIGEST_SIZE
        if available < 12 or len(data) > available - 12: raise StoreError(StoreErrorKind.LIMIT, "container exceeds byte limit", at + 4)
        _charge(budget, 12 + len(data), at)
        _append(self._data, UInt64(tag), 4)
        _append(self._data, UInt64(len(data)), 8)
        self._data.extend(data[:])
        self._count += 1
        self._last_tag = tag

    def finish(var self, mut budget: Budget) raises StoreError -> List[UInt8]:
        """Consume the writer and return the envelope with its SHA-256 digest.

        Args:
            budget: Charged one step per body byte hashed and 32 for the digest before finalization.

        Returns:
            The complete header, sections, and digest as owned bytes.

        Raises:
            StoreError: `LIMIT` when the budget cannot pay for finalization.
        """
        _charge(budget, len(self._data) + _DIGEST_SIZE, len(self._data))
        for i in range(4):
            self._data[57 + i] = UInt8(self._count >> UInt32(8 * i))
        var digest = sha256(self._data[:])
        for i in range(_DIGEST_SIZE):
            self._data.append(digest[i])
        var result = List[UInt8]()
        swap(result, self._data)
        return result^


@fieldwise_init
struct _ContainerIndex(Movable):
    """Validated offsets into one immutable envelope; payloads stay with its owner."""

    var starts: Array[Int, 10]
    var lengths: Array[Int, 10]
    var kind: UInt8
    var count: Int

    def has_section(self, tag: UInt32) -> Bool:
        return _allowed(self.kind, tag) and self.starts[Int(tag) - 1] >= 0

    def section[o: Origin[mut=False]](self, data: Span[UInt8, o], tag: UInt32) raises StoreError -> Span[UInt8, o]:
        if not self.has_section(tag):
            raise StoreError(StoreErrorKind.FORMAT, "requested section is absent")
        var index = Int(tag) - 1
        var start = self.starts[index]
        return data[start:start + self.lengths[index]]


def _container_index(data: Span[UInt8, _], mut budget: Budget, limits: ContainerLimits) raises StoreError -> _ContainerIndex:
    """Validate structure before checksum (SG4), charging one pass over the bounded input.

    Only use the returned offsets with the same unchanged bytes. Public readers
    own a copy; partition reads borrow the caller's buffer for their entire use.
    """
    _check_limits(limits)
    if len(data) > limits.max_bytes: raise StoreError(StoreErrorKind.LIMIT, "container exceeds byte limit", 0)
    if len(data) < _MIN_SIZE: raise StoreError(StoreErrorKind.FORMAT, "truncated container", len(data))
    _charge(budget, len(data), 0)
    var end = len(data) - _DIGEST_SIZE
    if _read(data, 0, 4, end) != 0x4247444a: raise StoreError(StoreErrorKind.FORMAT, "invalid JDGB magic", 0)
    if _read(data, 4, 4, end) != UInt64(_CONTAINER_FORMAT): raise StoreError(StoreErrorKind.FORMAT, "unknown container format", 4)
    if _read(data, 8, 4, end) != UInt64(TERMBANK_FORMAT): raise StoreError(StoreErrorKind.VERSION, "incompatible termbank format", 8)
    if _read(data, 12, 4, end) != 40: raise StoreError(StoreErrorKind.FORMAT, "kernel commit must have 40 hexadecimal digits", 12)
    _check_commit(data[16:56])
    var kind = data[56]
    _check_kind(kind)
    var count = _read(data, 57, 4, end)
    if count > UInt64((end - _HEADER_SIZE) // 12): raise StoreError(StoreErrorKind.FORMAT, "section count exceeds remaining headers", 57)
    if count > UInt64(limits.max_sections): raise StoreError(StoreErrorKind.LIMIT, "section count exceeds limit", 57)
    var starts = Array[Int, 10](fill=-1)
    var lengths = Array[Int, 10](fill=0)
    var at = _HEADER_SIZE
    var last: UInt32 = 0
    for _ in range(Int(count)):
        var tag = UInt32(_read(data, at, 4, end))
        if not _allowed(kind, tag) or tag <= last: raise StoreError(StoreErrorKind.FORMAT, "invalid or unordered section tag", at)
        var length = _read(data, at + 4, 8, end)
        var start = at + 12
        if length > UInt64(end - start): raise StoreError(StoreErrorKind.FORMAT, "section length exceeds remaining bytes", at + 4)
        if length > UInt64(limits.max_section_bytes): raise StoreError(StoreErrorKind.LIMIT, "section payload exceeds byte limit", at + 4)
        var index = Int(tag) - 1
        starts[index] = start
        lengths[index] = Int(length)
        at = start + Int(length)
        last = tag
    if at != end: raise StoreError(StoreErrorKind.FORMAT, "trailing bytes before digest", at)
    var digest = sha256(data[:end])
    for i in range(_DIGEST_SIZE):
        if digest[i] != data[end + i]: raise StoreError(StoreErrorKind.DIGEST, "container checksum mismatch", end)
    return _ContainerIndex(starts^, lengths^, kind, Int(count))


struct ContainerReader(Movable):
    """Own a validated envelope and expose immutable section spans tied to its lifetime.

    Opening checks structure before the digest and copies the bytes only
    after both checks succeed. Payload interpretation belongs to later phases.
    """

    var _data: List[UInt8]
    var _index: _ContainerIndex

    def __init__(out self, data: Span[UInt8, _], mut budget: Budget, limits: ContainerLimits = ContainerLimits()) raises StoreError:
        """Validate an envelope and copy it into private storage, as `open` does.

        Args:
            data: The complete serialized envelope, including its digest.
            budget: Charged once per input byte before validation and again before copying on success.
            limits: Nonnegative byte, payload, and section-count limits.

        Raises:
            StoreError: `FORMAT` with an offset for malformed structure, `VERSION` for an incompatible termbank, `DIGEST` for a bad checksum, or `LIMIT` for exhausted resources.
        """
        var index = _container_index(data, budget, limits)
        _charge(budget, len(data), 0)
        self._data = List[UInt8](capacity=len(data))
        self._data.extend(data)
        self._index = index^

    @staticmethod
    def open(data: Span[UInt8, _], mut budget: Budget, limits: ContainerLimits = ContainerLimits()) raises StoreError -> Self:
        """Check structure and checksum, then return an owned validated container.

        Args:
            data: The complete serialized envelope.
            budget: Charged per byte for validation/hashing and again for the owned copy.
            limits: Maximum serialized length, individual payload size, and section count.

        Returns:
            A reader independent of the source buffer's later changes or lifetime.

        Raises:
            StoreError: `FORMAT`, `VERSION`, `DIGEST`, or `LIMIT` as described by the constructor.
        """
        return Self(data, budget, limits)

    def format_version(self) -> UInt32:
        """Read the validated envelope version.

        Returns:
            Two, the supported envelope version.
        """
        return _CONTAINER_FORMAT

    def kind(self) -> UInt8:
        """Read the envelope kind.

        Returns:
            Four for a library manifest or six for a proof-DAG partition.
        """
        return self._index.kind

    def kernel_commit(self) -> String:
        """Read the informational kernel revision without comparing it to the current kernel.

        Returns:
            The 40 validated hexadecimal digits exactly as recorded.
        """
        # Every byte in this slice has already been proved to be ASCII hexadecimal.
        return String(unsafe_from_utf8=self._data[16:56])

    def section_count(self) -> Int:
        """Read the number of sections.

        Returns:
            The validated section count.
        """
        return self._index.count

    def has_section(self, tag: UInt32) -> Bool:
        """Check whether a permitted section occurs in this envelope.

        Args:
            tag: The section tag to look up.

        Returns:
            True if the tag is present; false for absent, unknown, or disallowed tags.
        """
        return self._index.has_section(tag)

    def section(self, tag: UInt32) raises StoreError -> Span[UInt8, origin_of(self._data[0])]:
        """Borrow a section's immutable payload from this reader's owned bytes.

        Args:
            tag: The section to read.

        Returns:
            A read-only span that cannot outlive the reader, including a valid empty span for an empty payload.

        Raises:
            StoreError: `FORMAT` without a byte offset when the requested section is absent or invalid.
        """
        return self._index.section(self._data[:], tag)
