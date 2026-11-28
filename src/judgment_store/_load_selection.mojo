"""Snapshot-local partition/subject selection for partial Algorithm L-5 loads.

A checked manifest orders dependencies before their users. Marking requested
files and sweeping backwards therefore closes dependencies in one pass; an
increasing scan yields the ordinary manifest execution order. Names never
resolve through another CURRENT read. The absent selection is handled by the
snapshot caller without invoking this resolver, preserving complete-load work.
"""
from std.collections.bitset import BitSet
from termbank import Budget
from ._manifest import _Manifest
from .container import _charge
from .errors import StoreError, StoreErrorKind


comptime _SELECTION_WORD_BITS = 64


def _selection_word_count(size: Int) raises StoreError -> Int:
    if size < 0:
        raise StoreError(StoreErrorKind.FORMAT, "selection size must be nonnegative")
    # Quotient/remainder avoids overflowing size + word_bits - 1.
    return size // _SELECTION_WORD_BITS + Int(size % _SELECTION_WORD_BITS != 0)


struct _SelectionMarks(Movable):
    """Runtime-sized membership in checked, fixed-width stdlib bitsets."""

    var size: Int
    var words: List[BitSet[_SELECTION_WORD_BITS]]
    var count: Int

    def __init__(out self, size: Int) raises StoreError:
        self.size = size
        self.words = List[BitSet[_SELECTION_WORD_BITS]](
            length=_selection_word_count(size), fill=BitSet[_SELECTION_WORD_BITS]())
        self.count = 0

    def _check(self, position: Int) raises StoreError:
        if position < 0 or position >= self.size:
            raise StoreError(StoreErrorKind.FORMAT, "selection position out of range")

    def contains(self, position: Int) raises StoreError -> Bool:
        self._check(position)
        return self.words[position // _SELECTION_WORD_BITS].test(position % _SELECTION_WORD_BITS)

    def include(mut self, position: Int) raises StoreError:
        self._check(position)
        var word = position // _SELECTION_WORD_BITS
        var bit = position % _SELECTION_WORD_BITS
        if not self.words[word].test(bit):
            self.words[word].set(bit)
            # Each checked position contributes once, so count never exceeds size.
            self.count += 1


struct LibrarySelection(Copyable, Movable):
    """Request exact partition names or subjects, including their dependencies.

    An exact partition name selects all of its sub-partitions. A subject
    selects itself and descendants separated by ``/``, including S6 file
    names ``<subject>#<digits>``. Subject paths are nonempty, have no empty
    components, and do not contain ``#``. Duplicate requests are harmless;
    a request with no matching partition refuses with MISSING_DEPENDENCY.

    Passing no selection to a loader means complete loading. Passing an
    empty LibrarySelection means profile only, not the complete library.
    """

    var partitions: List[String]
    """Exact names, each selecting every sub-partition with that name."""
    var subjects: List[String]
    """Subject paths, selecting exact subjects and descendant components."""

    def __init__(out self, var partitions: List[String] = List[String](),
                 var subjects: List[String] = List[String]()):
        """Store a selection; names resolve against the load's pinned manifest.

        Args:
            partitions: Exact partition names.
            subjects: Subject paths to include with their descendants.
        """
        self.partitions = partitions^
        self.subjects = subjects^


def _subject_matches(name: String, subject: String) -> Bool:
    # The caller prepays both byte lengths. Every loop is bounded by name.
    if name == subject:
        return True
    if not name.startswith(subject):
        return False
    var bytes = name.as_bytes()
    var start = subject.byte_length()
    if start == len(bytes):
        return False
    if bytes[start] == UInt8(ord("/")):
        return True
    if bytes[start] != UInt8(ord("#")) or start + 1 == len(bytes):
        return False
    for i in range(start + 1, len(bytes)):
        if bytes[i] < UInt8(ord("0")) or bytes[i] > UInt8(ord("9")):
            return False
    return True


def _resolve_selection(m: _Manifest, selection: LibrarySelection,
                       mut budget: Budget) raises StoreError -> List[Int]:
    """Resolve one checked manifest into unique increasing closure positions.

    Comparisons prepay both string lengths plus one; subject validation
    prepays its length plus one. Mark allocation, reverse sweep and output
    scan each cost one per manifest position, plus one per traversed edge.
    Packed mark storage retains that same per-position precharge.
    These finite scans and strictly earlier dependencies bound all work;
    no recursion or hash-order iteration is used. Invalid subject syntax is
    FORMAT; a missing requested name/subject is MISSING_DEPENDENCY. Failed
    charges retain earlier spent work. The caller retains the same manifest
    and opens precisely these positions before constructing its snapshot.
    """
    var n = len(m.partitions)
    _charge(budget, n, 0)
    var marked = _SelectionMarks(n)
    for name in selection.partitions:
        var found = False
        for i in range(n):
            _charge(budget, name.byte_length() + m.partitions[i].name.byte_length() + 1, 0)
            if m.partitions[i].name == name:
                marked.include(i)
                found = True
        if not found:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("library has no partition ", name))
    for subject in selection.subjects:
        _charge(budget, subject.byte_length() + 1, 0)
        var bytes = subject.as_bytes()
        if not len(bytes) or bytes[0] == UInt8(ord("/")) or bytes[len(bytes) - 1] == UInt8(ord("/")):
            raise StoreError(StoreErrorKind.FORMAT, "subject selection needs a nonempty component path")
        for i in range(len(bytes)):
            if bytes[i] == UInt8(ord("#")) or (i and bytes[i] == UInt8(ord("/")) and bytes[i - 1] == UInt8(ord("/"))):
                raise StoreError(StoreErrorKind.FORMAT, "subject selection needs a nonempty component path without #")
        var found = False
        for i in range(n):
            _charge(budget, subject.byte_length() + m.partitions[i].name.byte_length() + 1, 0)
            if _subject_matches(m.partitions[i].name, subject):
                marked.include(i)
                found = True
        if not found:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("library has no subject ", subject))
    for i in range(n - 1, -1, -1):
        _charge(budget, 1, 0)
        if marked.contains(i):
            for dependency in m.partitions[i].dependencies:
                _charge(budget, 1, 0)
                if dependency < 0 or dependency >= i:
                    raise StoreError(StoreErrorKind.FORMAT, "selection requires earlier manifest dependencies")
                marked.include(dependency)
    var result = List[Int](capacity=marked.count)
    for i in range(n):
        _charge(budget, 1, 0)
        if marked.contains(i):
            result.append(i)
    return result^
