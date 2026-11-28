"""A proof library's manifest: its data, canonical bytes and reader checks.

The manifest is an ST1.3 container of kind 4 with eight sections, the last
two the declaration index and superseded providers (library format 2.2). Decoding
performs reader checks 1 and 2 of ST7.3 before anything else uses the
manifest: the file hash, the container, the section grammar with every
list bounded by the bytes that remain (SG4), strict order of statements and
names, positions in range, dependencies earlier than their dependents, and
the exact load order. Check 3, the profile, needs the kernel and is not
performed here. Nothing here sizes an allocation
from a count alone, and the section-2 counts and reuse counts are carried
for the caller to compare, never trusted.
"""
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_PROVEN
from .container import ContainerLimits, ContainerReader, ContainerWriter, _KERNEL_COMMIT, _charge
from .errors import StoreError, StoreErrorKind
from ._identity_types import Identity, Reference, _identity_less
from ._order import _Precedes, _stable_order, _bytes_less
from .codec import _Utf8, _Varint, _decode_varint, _put_varint, _utf8_sequence
from ._library_files import _file_hash

comptime _MANIFEST_KIND: UInt8 = 4
comptime _LIBRARY_FORMAT: UInt32 = 4
"""Library format 2.2, written as 4 in the header: ST9 proof-DAG partitions (kind 6) whose records carry a row
count, a Merkle root and a detached flag, a declaration index (section 7) and superseded providers (section 8), and
`LOCAL` rows keyed by binding site (ST7.3, ST9.1, ST9.3). Every other version is refused (`VERSION`)."""

comptime PROVEN: UInt8 = 1
"""Statement kind 1: a `Proven` provider, whose evidence is a stored proof."""
comptime AXIOM: UInt8 = 2
"""Statement kind 2: an `Axiom`, an assumption of the library."""
comptime DEFINITIONAL: UInt8 = 3
"""Statement kind 3: a statement of a definitional declaration."""
comptime PROFILE: UInt8 = 4
"""Statement kind 4: a provider declared in the profile."""


struct _ManifestPartition(Copyable, Movable):
    """One entry of section 2: a partition file and what it declares."""

    var name: String
    """The source theory's qualified name, such as `HOL.Fields`."""
    var sub: Int
    """The sub-partition number, from 0."""
    var file: Identity
    """The SHA-256 of the partition file, its name in `parts/`."""
    var length: Int
    """The partition file's length in bytes."""
    var dependencies: List[Int]
    """Strictly increasing positions of earlier partitions."""
    var declarations: Int
    """The declaration count, compared with the load (never used to allocate)."""
    var providers: Int
    """The provider count, compared with the load."""
    var proofs: Int
    """The stored-proof count, compared with the load."""
    var records: Int
    """The count of closed-form entries with record evidence, compared with the load."""
    var rows: Int
    """The partition's row count."""
    var root: Identity
    """The Merkle root of its block digests."""
    var detached: Bool
    """The first partition of a chain written over an imported statement layer (ST9.1): its rows are
    numbered from 0, its section 1 lists only the imports it uses, and it has no dependencies. False otherwise."""

    def __init__(out self, name: String, sub: Int, file: Identity, length: Int, rows: Int, root: Identity,
                 var dependencies: List[Int], declarations: Int, providers: Int, proofs: Int,
                 records: Int):
        """A record of a kind-6 partition with its row count and Merkle root."""
        self.name = name
        self.sub = sub
        self.file = file
        self.length = length
        self.dependencies = dependencies^
        self.declarations = declarations
        self.providers = providers
        self.proofs = proofs
        self.records = records
        self.rows = rows
        self.root = root
        self.detached = False


@fieldwise_init
struct _ManifestStatement(Copyable, Movable):
    """One entry of section 3: a provider and its statement identity."""

    var identity: Identity
    """The statement identity (Definition I-6)."""
    var kind: UInt8
    """`PROVEN`, `AXIOM`, `DEFINITIONAL`, or `PROFILE`."""
    var partition: Optional[Int]
    """The position of the declaring partition; None exactly for the profile."""
    var provider: Reference
    """The provider's declaration identity and part."""
    var reuse: Int
    """The reuse count, compared with the load."""


@fieldwise_init
struct _ManifestName(Copyable, Movable):
    """One entry of section 4: an alias (Definition L-3)."""

    var name: String
    """The alias."""
    var statement: Int
    """Its statement's position in section 3."""
    var type_variables: List[String]
    """The statement's type-variable names in key order."""


@fieldwise_init
struct _ManifestWithdrawn(Copyable, Movable):
    """One entry of section 6: a declaration re-checking withdrew."""

    var declaration: Reference
    """The withdrawn declaration's identity and part."""
    var statement: Optional[Identity]
    """The statement identity it provided, if any."""
    var reason: String
    """The error that withdrew it, empty for a dependent."""
    var cited: Optional[Reference]
    """For a dependent, the withdrawn reference it cited."""


struct _ManifestDecl(Copyable, Movable):
    """One entry of section 7: a library declaration, where its bytes are, what its record cites and
    what its proof cites."""

    var identity: Identity
    """The declaration's identity (its ST1.4 bytes' SHA-256)."""
    var partition: Int
    """The position in section 2 of the partition whose section 2 holds it."""
    var position: Int
    """Its position in that partition's section 2."""
    var kind: UInt8
    """Its declaration kind (the ST1.4 form tag less 32)."""
    var name: List[UInt8]
    """Its ST1.4 name field, a multi-part declaration's part names joined by zero bytes; empty when it has none."""
    var cites: List[Int]
    """The positions in section 7 of the library declarations its ST1.4 record cites, strictly increasing: its
    statement-level dependencies (core and profile declarations are not listed)."""
    var proof_cites: List[Int]
    """Its proof citations (ST9.1), strictly increasing: a position below the section's length is an entry of it,
    the length plus i the profile declaration at position i of section 1's list. Empty unless a `Proven` with a
    stored proof."""

    def __init__(out self, identity: Identity, partition: Int, position: Int, kind: UInt8, var name: List[UInt8],
                 var cites: List[Int], var proof_cites: List[Int] = List[Int]()):
        self.identity = identity
        self.partition = partition
        self.position = position
        self.kind = kind
        self.name = name^
        self.cites = cites^
        self.proof_cites = proof_cites^


@fieldwise_init
struct _ManifestSuperseded(Copyable, Movable):
    """One entry of section 8: a provider a later version replaced, or, when it is still its statement's
    provider, a proof a later version replaced, at the partition of that proof (Rule L1 as amended)."""

    var statement: Identity
    """The statement identity it provided."""
    var provider: Reference
    """The replaced provider's declaration identity and part."""
    var partition: Int
    """The position in section 2 of the partition that declares it."""


struct _Manifest(Copyable, Movable):
    """A decoded manifest: the eight sections of ST7.3."""

    var profile: List[Identity]
    """The identities of the profile's non-core declarations, strictly increasing."""
    var parent: Optional[Identity]
    """The parent manifest's file hash, or None for a first version."""
    var partitions: List[_ManifestPartition]
    """The partitions in load order."""
    var statements: List[_ManifestStatement]
    """Every provider of the library and of the profile, strictly increasing by identity."""
    var names: List[_ManifestName]
    """Every alias, strictly increasing by name in byte order."""
    var withdrawn: List[_ManifestWithdrawn]
    """Every withdrawn declaration, cumulatively, strictly increasing by (identity, part)."""
    var decls: List[_ManifestDecl]
    """Every library declaration, the base's included, strictly increasing by identity."""
    var superseded: List[_ManifestSuperseded]
    """Every provider and proof a version replaced, cumulatively, strictly increasing by (statement,
    provider, part, partition)."""

    def __init__(out self, var profile: List[Identity], parent: Optional[Identity], var partitions: List[_ManifestPartition],
                 var statements: List[_ManifestStatement], var names: List[_ManifestName],
                 var withdrawn: List[_ManifestWithdrawn]):
        self.profile = profile^
        self.parent = parent
        self.partitions = partitions^
        self.statements = statements^
        self.names = names^
        self.withdrawn = withdrawn^
        self.decls = List[_ManifestDecl]()
        self.superseded = List[_ManifestSuperseded]()

    def find_decl(self, id: Identity) -> Optional[Int]:
        """The position of a declaration in section 7 by bisection, or None."""
        var lo = 0
        var hi = len(self.decls)
        while lo < hi:
            var mid = (lo + hi) // 2
            if _identity_less(self.decls[mid].identity, id):
                lo = mid + 1
            elif self.decls[mid].identity == id:
                return mid
            else:
                hi = mid
        return None

    def find_statement(self, id: Identity) -> Optional[Int]:
        """The position of a statement in section 3 by bisection, or None."""
        var lo = 0
        var hi = len(self.statements)
        while lo < hi:
            var mid = (lo + hi) // 2
            if _identity_less(self.statements[mid].identity, id):
                lo = mid + 1
            elif self.statements[mid].identity == id:
                return mid
            else:
                hi = mid
        return None

    def find_name(self, name: String) -> Optional[Int]:
        """The position of an alias in section 4 by bisection (byte order), or None."""
        var target = name.as_bytes()
        var lo = 0
        var hi = len(self.names)
        while lo < hi:
            var mid = (lo + hi) // 2
            var current = self.names[mid].name.as_bytes()
            if _bytes_less(current, target):
                lo = mid + 1
            elif _bytes_less(target, current):
                hi = mid
            else:
                return mid
        return None


def _partition_less(m: _Manifest, a: Int, b: Int) -> Bool:
    # The load order's tie-break: (name, sub-partition number), names in byte order.
    var x = m.partitions[a].name.as_bytes()
    var y = m.partitions[b].name.as_bytes()
    if _bytes_less(x, y): return True
    if _bytes_less(y, x): return False
    return m.partitions[a].sub < m.partitions[b].sub


# --- Encoding ---------------------------------------------------------------

def _put_number(mut out: List[UInt8], value: Int):
    # A minimal varint of a nonnegative value.
    _put_varint(out, UInt64(value))


def _put_name(mut out: List[UInt8], name: String):
    _put_number(out, name.byte_length())
    out.extend(name.as_bytes())


def _put_identity(mut out: List[UInt8], id: Identity):
    for i in range(32):
        out.append(id.bytes[i])


def _encode_sections(m: _Manifest) raises StoreError -> List[List[UInt8]]:
    var header = List[UInt8]()
    for i in range(4):
        header.append(UInt8(_LIBRARY_FORMAT >> UInt32(8 * i)))
    _put_number(header, len(m.profile))
    for id in m.profile:
        _put_identity(header, id)
    if m.parent:
        header.append(1)
        _put_identity(header, m.parent.value())
    else:
        header.append(0)
    var partitions = List[UInt8]()
    _put_number(partitions, len(m.partitions))
    for index in range(len(m.partitions)):
        ref p = m.partitions[index]
        if p.sub < 0 or p.length < 0 or p.declarations < 0 or p.providers < 0 or p.proofs < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest partition field")
        _put_name(partitions, p.name)
        _put_number(partitions, p.sub)
        _put_identity(partitions, p.file)
        _put_number(partitions, p.length)
        if p.rows < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest row count")
        _put_number(partitions, p.rows)
        _put_identity(partitions, p.root)
        partitions.append(UInt8(1) if p.detached else UInt8(0))
        _put_number(partitions, len(p.dependencies))
        for d in p.dependencies:
            if d < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest dependency")
            _put_number(partitions, d)
        _put_number(partitions, p.declarations)
        _put_number(partitions, p.providers)
        _put_number(partitions, p.proofs)
        if p.records < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest record count")
        _put_number(partitions, p.records)
        _put_number(partitions, 0)  # no expanders
    var statements = List[UInt8]()
    _put_number(statements, len(m.statements))
    for s in m.statements:
        if s.reuse < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest reuse count")
        _put_identity(statements, s.identity)
        _put_number(statements, Int(s.kind))
        if s.partition:
            if s.partition.value() < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest partition position")
            statements.append(1)
            _put_number(statements, s.partition.value())
        else:
            statements.append(0)
        _put_identity(statements, s.provider.identity)
        _put_number(statements, Int(s.provider.part))
        _put_number(statements, s.reuse)
    var names = List[UInt8]()
    _put_number(names, len(m.names))
    for n in m.names:
        if n.statement < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest statement position")
        _put_name(names, n.name)
        _put_number(names, n.statement)
        _put_number(names, len(n.type_variables))
        for v in n.type_variables:
            _put_name(names, v)
    var expanders = List[UInt8]()
    _put_number(expanders, 0)
    var withdrawn = List[UInt8]()
    _put_number(withdrawn, len(m.withdrawn))
    for w in m.withdrawn:
        _put_identity(withdrawn, w.declaration.identity)
        _put_number(withdrawn, Int(w.declaration.part))
        if w.statement:
            withdrawn.append(1)
            _put_identity(withdrawn, w.statement.value())
        else:
            withdrawn.append(0)
        _put_name(withdrawn, w.reason)
        if w.cited:
            withdrawn.append(1)
            _put_identity(withdrawn, w.cited.value().identity)
            _put_number(withdrawn, Int(w.cited.value().part))
        else:
            withdrawn.append(0)
    var result = List[List[UInt8]]()
    result.append(header^)
    result.append(partitions^)
    result.append(statements^)
    result.append(names^)
    result.append(expanders^)
    result.append(withdrawn^)
    var decls = List[UInt8]()
    _put_number(decls, len(m.decls))
    for d in m.decls:
        if d.partition < 0 or d.position < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest declaration position")
        _put_identity(decls, d.identity)
        _put_number(decls, d.partition)
        _put_number(decls, d.position)
        _put_number(decls, Int(d.kind))
        _put_number(decls, len(d.name))
        decls.extend(d.name[:])
        _put_number(decls, len(d.cites))
        for c in d.cites:
            if c < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest declaration citation")
            _put_number(decls, c)
        # Proof citations: a count, then the first position and each later one's gap less one (ST7.3).
        _put_number(decls, len(d.proof_cites))
        for j in range(len(d.proof_cites)):
            var gap = d.proof_cites[j] if j == 0 else d.proof_cites[j] - d.proof_cites[j - 1] - 1
            if gap < 0: raise StoreError(StoreErrorKind.FORMAT, "manifest proof citations not strictly increasing")
            _put_number(decls, gap)
    var superseded = List[UInt8]()
    _put_number(superseded, len(m.superseded))
    for x in m.superseded:
        if x.partition < 0: raise StoreError(StoreErrorKind.FORMAT, "negative manifest partition position")
        _put_identity(superseded, x.statement)
        _put_identity(superseded, x.provider.identity)
        _put_number(superseded, Int(x.provider.part))
        _put_number(superseded, x.partition)
    result.append(decls^)
    result.append(superseded^)
    return result^


def _encode_manifest(m: _Manifest, mut budget: Budget) raises StoreError -> List[UInt8]:
    """Write a manifest's canonical bytes, refusing one that a reader would refuse.

    The bytes are decoded again with every check of `_decode_manifest`, so a
    writer can never publish a manifest that fails checks 1 and 2. The same
    manifest always gives the same bytes (SG6).

    Args:
        m: The manifest; its lists must already be in canonical order.
        budget: Charged for the container writer and for the checking decode.

    Returns:
        The container bytes; their SHA-256 is the manifest's file name.

    Raises:
        StoreError: `FORMAT` for a manifest that breaks ST7.3; `LIMIT` for size or budget.
    """
    var sections = _encode_sections(m)
    var writer = ContainerWriter(_MANIFEST_KIND, _KERNEL_COMMIT, budget)
    for i in range(len(sections)):
        writer.section(UInt32(i + 1), sections[i], budget)
    var bytes = writer^.finish(budget)
    _ = _decode_manifest(bytes, budget)
    return bytes^


# --- Decoding ---------------------------------------------------------------

struct _Cursor[origin: Origin](Movable):
    """Read one section, reporting offsets in the whole manifest file."""

    var data: Span[UInt8, Self.origin]
    var at: Int
    var base: Int

    def __init__(out self, data: Span[UInt8, Self.origin], base: Int):
        self.data = data
        self.at = 0
        self.base = base

    def offset(self) -> Int:
        return self.base + self.at

    def remaining(self) -> Int:
        return len(self.data) - self.at

    def need(self, count: Int) raises StoreError:
        if count < 0 or count > self.remaining(): raise StoreError(StoreErrorKind.FORMAT, "truncated manifest field", self.offset())

    def byte(mut self) raises StoreError -> UInt8:
        self.need(1)
        var value = self.data[self.at]
        self.at += 1
        return value

    def flag(mut self) raises StoreError -> Bool:
        var at = self.offset()
        var value = self.byte()
        if value > 1: raise StoreError(StoreErrorKind.FORMAT, "manifest flag must be 0 or 1", at)
        return value == 1

    def varint(mut self) raises StoreError -> Int:
        # Minimal unsigned LEB128 of at most 63 bits: a multi-byte encoding
        # may not end in a zero byte.
        var start = self.offset()
        var v = _decode_varint[63](self.data, self.at, len(self.data))
        if v.status == _Varint.TRUNCATED: raise StoreError(StoreErrorKind.FORMAT, "truncated manifest field", self.base + v.end)
        if v.status == _Varint.NON_MINIMAL: raise StoreError(StoreErrorKind.FORMAT, "non-minimal manifest varint", start)
        if v.status == _Varint.WIDE: raise StoreError(StoreErrorKind.FORMAT, "manifest varint exceeds 63 bits", start)
        self.at = v.end
        return Int(v.value)

    def count(mut self, minimum: Int) raises StoreError -> Int:
        # A list length, refused unless that many items of `minimum` bytes fit (SG4).
        var at = self.offset()
        var value = self.varint()
        if value > self.remaining() // minimum: raise StoreError(StoreErrorKind.FORMAT, "manifest list length exceeds remaining bytes", at)
        return value

    def position(mut self, limit: Int, message: String) raises StoreError -> Int:
        var at = self.offset()
        var value = self.varint()
        if value >= limit: raise StoreError(StoreErrorKind.FORMAT, message, at)
        return value

    def identity(mut self) raises StoreError -> Identity:
        self.need(32)
        var id = Identity(Array[UInt8, 32](fill=0))
        for i in range(32):
            id.bytes[i] = self.data[self.at + i]
        self.at += 32
        return id

    def name(mut self) raises StoreError -> String:
        var length = self.count(1)
        var start = self.at
        var bytes = self.data[start:start + length]
        _check_utf8(bytes, self.base + start)
        self.at += length
        return String(unsafe_from_utf8=bytes)

    def end(self) raises StoreError:
        if self.at != len(self.data): raise StoreError(StoreErrorKind.FORMAT, "trailing manifest section bytes", self.offset())


def _check_utf8(bytes: Span[UInt8, _], base: Int) raises StoreError:
    # Well-formed UTF-8 (Unicode 15, table 3-7): no overlong forms, surrogates, or values above U+10FFFF.
    var i = 0
    while i < len(bytes):
        var u = _utf8_sequence(bytes, i)
        if u.status == _Utf8.LEAD: raise StoreError(StoreErrorKind.FORMAT, "invalid UTF-8 lead byte in manifest name", base + i)
        if u.status == _Utf8.TRUNCATED: raise StoreError(StoreErrorKind.FORMAT, "truncated UTF-8 sequence in manifest name", base + i)
        if u.status == _Utf8.SCALAR: raise StoreError(StoreErrorKind.FORMAT, "invalid UTF-8 scalar in manifest name", base + i)
        if u.status == _Utf8.CONTINUATION: raise StoreError(StoreErrorKind.FORMAT, "invalid UTF-8 continuation in manifest name", base + i + u.length)
        i += u.length


# Minimum encoded sizes, which bound every list by the bytes that remain.
comptime _MIN_PARTITION = 1 + 1 + 32 + 1 + 1 + 3 + 2
comptime _MIN_STATEMENT = 32 + 1 + 1 + 32 + 1 + 1
comptime _MIN_NAME = 1 + 1 + 1
comptime _MIN_DECL = 32 + 1 + 1 + 1 + 1 + 1 + 1
comptime _MIN_SUPERSEDED = 32 + 32 + 1 + 1


def _section_starts(reader: ContainerReader) raises StoreError -> List[Int]:
    # The file offset of each section's payload, from the validated envelope:
    # a 61-byte header, then each section's 12-byte header and payload.
    var starts = List[Int]()
    var at = 61
    for tag in range(1, 9):
        if not reader.has_section(UInt32(tag)): raise StoreError(StoreErrorKind.FORMAT, String("manifest lacks section ", tag))
        starts.append(at + 12)
        at += 12 + len(reader.section(UInt32(tag)))
    return starts^


def _decode_manifest(data: Span[UInt8, _], mut budget: Budget, file_hash: Optional[Identity] = None) raises StoreError -> _Manifest:
    """Decode a manifest with reader checks 1 and 2 of ST7.3.

    Work: the container's validation and copy, one step per byte of each
    section before it is parsed, and $n(\\lceil\\log_2 n\\rceil + 2) + e$ for
    the load-order check of $n$ partitions with $e$ dependencies. Each loop
    consumes at least one input byte per item, and every list length is
    checked against the remaining bytes before it is iterated.

    Args:
        data: The manifest file's bytes.
        budget: Charged before each stage of work.
        file_hash: The file's name, when known; its bytes must hash to it.

    Returns:
        The manifest, every field validated as described.

    Raises:
        StoreError: `DIGEST` for bytes that do not hash to `file_hash`; `FORMAT` with an offset for a malformed container, section, order or position; `VERSION` for another termbank or library format; `LIMIT` for size or budget.
    """
    if file_hash:
        _charge(budget, len(data), 0)
        if not (_file_hash(data) == file_hash.value()): raise StoreError(StoreErrorKind.DIGEST, "manifest bytes do not hash to its name", 0)
    var reader = ContainerReader(data, budget, ContainerLimits())
    if reader.kind() != _MANIFEST_KIND: raise StoreError(StoreErrorKind.FORMAT, "not a library manifest", 56)
    # Section 1: header.
    if not reader.has_section(1): raise StoreError(StoreErrorKind.FORMAT, "manifest lacks section 1")
    var h = _Cursor(reader.section(1), 73)
    _charge(budget, len(h.data), h.offset())
    h.need(4)
    var version: UInt32 = 0
    for i in range(4):
        version |= UInt32(h.data[i]) << UInt32(8 * i)
    if version != _LIBRARY_FORMAT: raise StoreError(StoreErrorKind.VERSION, "unsupported library format version", h.offset())
    var starts = _section_starts(reader)
    h.at = 4
    var profile_count = h.count(32)
    var profile = List[Identity](capacity=profile_count)
    for i in range(profile_count):
        var at = h.offset()
        var id = h.identity()
        if i > 0 and not _identity_less(profile[i - 1], id): raise StoreError(StoreErrorKind.FORMAT, "manifest profile identities not strictly increasing", at)
        profile.append(id)
    var parent: Optional[Identity] = None
    if h.flag(): parent = h.identity()
    h.end()

    # Section 2: partitions.
    var p = _Cursor(reader.section(2), starts[1])
    _charge(budget, len(p.data), p.offset())
    var partition_count = p.count(_MIN_PARTITION)
    var partitions = List[_ManifestPartition](capacity=partition_count)
    var partition_offsets = List[Int](capacity=partition_count)
    var edges = 0
    for i in range(partition_count):
        partition_offsets.append(p.offset())
        var name = p.name()
        var sub = p.varint()
        var file = p.identity()
        var length = p.varint()
        var rows = p.varint()
        var root = p.identity()
        var detached = p.flag()
        var dependency_count = p.count(1)
        if detached and dependency_count != 0: raise StoreError(StoreErrorKind.FORMAT, "a detached partition has no dependencies", p.offset())
        var dependencies = List[Int](capacity=dependency_count)
        for j in range(dependency_count):
            var at = p.offset()
            var d = p.position(i, "manifest dependency is not an earlier partition")
            if j > 0 and d <= dependencies[j - 1]: raise StoreError(StoreErrorKind.FORMAT, "manifest dependencies not strictly increasing", at)
            dependencies.append(d)
        edges += dependency_count
        var declarations = p.varint()
        var providers = p.varint()
        var proofs = p.varint()
        var records = p.varint()
        var expanders_at = p.offset()
        if p.varint() != 0: raise StoreError(StoreErrorKind.FORMAT, "a manifest partition lists expanders, but section 5 is empty", expanders_at)
        var record = _ManifestPartition(name, sub, file, length, rows, root, dependencies^, declarations,
                                        providers, proofs, records)
        record.detached = detached
        partitions.append(record^)
    p.end()

    # Section 3: statements.
    var s = _Cursor(reader.section(3), starts[2])
    _charge(budget, len(s.data), s.offset())
    var statement_count = s.count(_MIN_STATEMENT)
    var statements = List[_ManifestStatement](capacity=statement_count)
    for i in range(statement_count):
        var at = s.offset()
        var id = s.identity()
        if i > 0 and not _identity_less(statements[i - 1].identity, id): raise StoreError(StoreErrorKind.FORMAT, "manifest statements not strictly increasing by identity", at)
        var kind_at = s.offset()
        var kind = s.varint()
        if kind < 1 or kind > 4: raise StoreError(StoreErrorKind.FORMAT, "unknown manifest statement kind", kind_at)
        var flag_at = s.offset()
        var position: Optional[Int] = None
        if s.flag():
            position = s.position(partition_count, "manifest statement partition out of range")
        if (kind == Int(PROFILE)) != (not position): raise StoreError(StoreErrorKind.FORMAT, "manifest statement has a partition exactly unless it is the profile's", flag_at)
        var declaration = s.identity()
        var part_at = s.offset()
        var part = s.varint()
        if UInt64(part) > UInt64(UInt32.MAX): raise StoreError(StoreErrorKind.FORMAT, "manifest reference part exceeds 32 bits", part_at)
        var reuse = s.varint()
        statements.append(_ManifestStatement(id, UInt8(kind), position, Reference(declaration, UInt32(part)), reuse))
    s.end()

    # Section 4: names.
    var n = _Cursor(reader.section(4), starts[3])
    _charge(budget, len(n.data), n.offset())
    var name_count = n.count(_MIN_NAME)
    var names = List[_ManifestName](capacity=name_count)
    for i in range(name_count):
        var at = n.offset()
        var name = n.name()
        if i > 0 and not _bytes_less(names[i - 1].name.as_bytes(), name.as_bytes()): raise StoreError(StoreErrorKind.FORMAT, "manifest names not strictly increasing", at)
        var statement = n.position(statement_count, "manifest name's statement out of range")
        var variable_count = n.count(1)
        var variables = List[String](capacity=variable_count)
        for _ in range(variable_count):
            variables.append(n.name())
        names.append(_ManifestName(name^, statement, variables^))
    n.end()

    # Section 5: expanders.
    var x = _Cursor(reader.section(5), starts[4])
    _charge(budget, len(x.data), x.offset())
    var expanders_at = x.offset()
    if x.varint() != 0: raise StoreError(StoreErrorKind.FORMAT, "manifest section 5 (expanders) is not empty", expanders_at)
    x.end()

    # Section 6: withdrawn declarations.
    var w = _Cursor(reader.section(6), starts[5])
    _charge(budget, len(w.data), w.offset())
    var withdrawn_count = w.count(36)
    var withdrawn = List[_ManifestWithdrawn](capacity=withdrawn_count)
    for i in range(withdrawn_count):
        var at = w.offset()
        var id = w.identity()
        var part = w.varint()
        if UInt64(part) > UInt64(UInt32.MAX): raise StoreError(StoreErrorKind.FORMAT, "manifest reference part exceeds 32 bits", at)
        if i > 0:
            ref last = withdrawn[i - 1].declaration
            if not (_identity_less(last.identity, id) or (last.identity == id and Int(last.part) < part)): raise StoreError(StoreErrorKind.FORMAT, "manifest withdrawn declarations not strictly increasing", at)
        var statement: Optional[Identity] = None
        if w.flag(): statement = w.identity()
        var reason = w.name()
        var cited: Optional[Reference] = None
        if w.flag():
            var cited_id = w.identity()
            var cited_at = w.offset()
            var cited_part = w.varint()
            if UInt64(cited_part) > UInt64(UInt32.MAX): raise StoreError(StoreErrorKind.FORMAT, "manifest reference part exceeds 32 bits", cited_at)
            cited = Reference(cited_id, UInt32(cited_part))
        if (reason.byte_length() == 0) != Bool(cited): raise StoreError(StoreErrorKind.FORMAT, "a withdrawn declaration has a reason exactly unless it is a dependent", at)
        withdrawn.append(_ManifestWithdrawn(Reference(id, UInt32(part)), statement, reason^, cited))
    w.end()

    var m = _Manifest(profile^, parent, partitions^, statements^, names^, withdrawn^)
    _decode_index(reader, starts, m, budget)
    _check_load_order(m, partition_offsets, edges, budget)
    return m^


def _decode_index(reader: ContainerReader, starts: List[Int], mut m: _Manifest, mut budget: Budget) raises StoreError:
    """Sections 7 and 8, with their checks.

    Section 7 is strictly increasing by identity; each entry's partition is
    in range and its position below that partition's declaration count, no
    two entries share a (partition, position), each partition has exactly
    its declaration count of entries, and each citation list is strictly
    increasing, in range and does not cite the entry itself; so is each
    proof-citation list, delta-coded, whose positions run past the section
    into the header's profile list, and only a `Proven` has one. Section 8 is
    strictly increasing by (statement, provider identity, part, partition),
    with its partitions in range (Rule L1 as amended). An entry is
    classified by its provider's kind in section 7: a `Proven` is a
    replaced proof, declared again at a later partition, whose entry's
    partition counts it among its own and whose statement, if section 3
    still lists it, has it as provider; an `Axiom` is a superseded axiom,
    whose statement, if section 3 still lists it, is provided by a `Proven`
    of another identity.
    """
    var partition_count = len(m.partitions)
    var d = _Cursor(reader.section(7), starts[6])
    _charge(budget, len(d.data), d.offset())
    var decl_count = d.count(_MIN_DECL)
    var decls = List[_ManifestDecl](capacity=decl_count)
    var per_partition = List[Int](length=partition_count, fill=0)
    var places = List[Int](capacity=decl_count)
    for i in range(decl_count):
        var at = d.offset()
        var id = d.identity()
        if i > 0 and not _identity_less(decls[i - 1].identity, id): raise StoreError(StoreErrorKind.FORMAT, "manifest declarations not strictly increasing by identity", at)
        var partition = d.position(partition_count, "manifest declaration partition out of range")
        var position_at = d.offset()
        var position = d.position(m.partitions[partition].declarations, "manifest declaration position beyond its partition's declarations")
        var kind_at = d.offset()
        var kind = d.varint()
        if kind > 255: raise StoreError(StoreErrorKind.FORMAT, "manifest declaration kind exceeds 8 bits", kind_at)
        var name_length = d.count(1)
        var name = List[UInt8](capacity=name_length)
        for j in range(name_length):
            name.append(d.data[d.at + j])
        d.at += name_length
        var cite_count = d.count(1)
        var cites = List[Int](capacity=cite_count)
        for j in range(cite_count):
            var cite_at = d.offset()
            var c = d.varint()
            if c >= decl_count or c == i: raise StoreError(StoreErrorKind.FORMAT, "manifest declaration citation out of range or of itself", cite_at)
            if j > 0 and c <= cites[j - 1]: raise StoreError(StoreErrorKind.FORMAT, "manifest declaration citations not strictly increasing", cite_at)
            cites.append(c)
        var proof_count = d.count(1)
        var proof_cites = List[Int](capacity=proof_count)
        var cited_limit = decl_count + len(m.profile)
        for j in range(proof_count):
            var cite_at = d.offset()
            var gap = d.varint()
            if gap >= cited_limit: raise StoreError(StoreErrorKind.FORMAT, "manifest proof citation out of range", cite_at)
            var c = gap if j == 0 else proof_cites[j - 1] + 1 + gap
            if c >= cited_limit or c == i: raise StoreError(StoreErrorKind.FORMAT, "manifest proof citation out of range or of itself", cite_at)
            proof_cites.append(c)
        if proof_count > 0 and UInt8(kind) != DECL_PROVEN: raise StoreError(StoreErrorKind.FORMAT, "manifest proof citations of a declaration that is not a Proven", at)
        per_partition[partition] += 1
        # (partition, position) packed for the uniqueness check below; both are below 2^31 by the bounds above.
        if position >= 1 << 31 or partition >= 1 << 31: raise StoreError(StoreErrorKind.FORMAT, "manifest declaration position exceeds 31 bits", position_at)
        places.append((partition << 31) | position)
        decls.append(_ManifestDecl(id, partition, position, UInt8(kind), name^, cites^, proof_cites^))
    d.end()
    var section7_end = d.offset()
    _charge(budget, len(places) * 32 + 1, d.offset())
    sort(places)
    for i in range(1, len(places)):
        if places[i] == places[i - 1]: raise StoreError(StoreErrorKind.FORMAT, "two manifest declarations share a partition position", d.offset())
    var x = _Cursor(reader.section(8), starts[7])
    _charge(budget, len(x.data), x.offset())
    var superseded_count = x.count(_MIN_SUPERSEDED)
    var superseded = List[_ManifestSuperseded](capacity=superseded_count)
    for i in range(superseded_count):
        var at = x.offset()
        var statement = x.identity()
        var provider = x.identity()
        var part_at = x.offset()
        var part = x.varint()
        if UInt64(part) > UInt64(UInt32.MAX): raise StoreError(StoreErrorKind.FORMAT, "manifest reference part exceeds 32 bits", part_at)
        var partition = x.position(partition_count, "manifest superseded provider's partition out of range")
        if i > 0:
            ref last = superseded[i - 1]
            var later = _identity_less(last.statement, statement) or (last.statement == statement and (
                _identity_less(last.provider.identity, provider) or (last.provider.identity == provider and (
                    Int(last.provider.part) < part or (Int(last.provider.part) == part and last.partition < partition)))))
            if not later: raise StoreError(StoreErrorKind.FORMAT, "manifest superseded providers not strictly increasing", at)
        superseded.append(_ManifestSuperseded(statement, Reference(provider, UInt32(part)), partition))
    x.end()
    m.decls = decls^
    m.superseded = superseded^
    # Rule L1 as amended. An entry is classified by its provider's kind in section 7, which no later version changes.
    # A `Proven` provider is a replaced proof (I4b): the theorem is declared again at a later partition, the entry's
    # partition, the earlier proof's, counts it among its declarations, and a statement section 3 still lists has this
    # provider. An `Axiom` provider is a superseded axiom: a statement section 3 still lists has a `Proven` of another
    # identity as its provider. A later version may withdraw either statement; its entry stays.
    for e in m.superseded:
        var s = _find_statement(m, e.statement)
        var at = m.find_decl(e.provider.identity)
        if not at:
            raise StoreError(StoreErrorKind.FORMAT, "a superseded provider is not in the declaration index", starts[7])
        ref d = m.decls[at.value()]
        if d.kind == DECL_PROVEN:
            if e.partition >= d.partition:
                raise StoreError(StoreErrorKind.FORMAT, "a replaced proof's partition is not before its declaration's", starts[7])
            if s and (m.statements[s.value()].provider != e.provider or m.statements[s.value()].kind != PROVEN):
                raise StoreError(StoreErrorKind.FORMAT, "a replaced proof's statement has another provider", starts[7])
            per_partition[e.partition] += 1
        elif d.kind == DECL_AXIOM:
            if s:
                ref st = m.statements[s.value()]
                if st.provider.identity == e.provider.identity:
                    raise StoreError(StoreErrorKind.FORMAT, "a superseded axiom still provides its statement", starts[7])
                if st.kind != PROVEN:
                    raise StoreError(StoreErrorKind.FORMAT, "a superseded axiom's statement is not provided by a theorem", starts[7])
        else:
            raise StoreError(StoreErrorKind.FORMAT, "a superseded provider is neither an axiom nor a theorem of the declaration index", starts[7])
    for k in range(partition_count):
        if per_partition[k] != m.partitions[k].declarations: raise StoreError(StoreErrorKind.FORMAT, String("manifest declaration index lists ", per_partition[k], " declarations of partition ", k, ", which declares ", m.partitions[k].declarations), section7_end)


def _find_statement(m: _Manifest, id: Identity) -> Optional[Int]:
    """The position of a statement in section 3 (strictly increasing by identity) by bisection, or None."""
    var lo = 0
    var hi = len(m.statements)
    while lo < hi:
        var mid = (lo + hi) // 2
        if _identity_less(m.statements[mid].identity, id):
            lo = mid + 1
        elif m.statements[mid].identity == id:
            return mid
        else:
            hi = mid
    return None


# --- Load order -------------------------------------------------------------

def _heap_push(m: _Manifest, mut heap: List[Int], value: Int):
    heap.append(value)
    var i = len(heap) - 1
    while i > 0:
        var parent = (i - 1) // 2
        if not _partition_less(m, heap[i], heap[parent]): break
        var t = heap[i]
        heap[i] = heap[parent]
        heap[parent] = t
        i = parent


def _heap_pop(m: _Manifest, mut heap: List[Int]) -> Int:
    var top = heap[0]
    var last = heap.pop()
    if len(heap) > 0:
        heap[0] = last
        var i = 0
        while True:
            var left = 2 * i + 1
            if left >= len(heap): break
            var child = left
            if left + 1 < len(heap) and _partition_less(m, heap[left + 1], heap[left]): child = left + 1
            if not _partition_less(m, heap[child], heap[i]): break
            var t = heap[i]
            heap[i] = heap[child]
            heap[child] = t
            i = child
    return top


def _check_load_order(m: _Manifest, offsets: List[Int], edges: Int, mut budget: Budget) raises StoreError:
    """Check that the partitions are exactly in Kahn order with ties broken by (name, sub-partition).

    Every dependency already points earlier, so the list is a topological
    order; it is the specified one exactly when, at each position, it holds
    the least ready partition. The simulation pops each partition once and
    visits each dependency edge once; a binary heap bounds each step by
    $\\lceil\\log_2 n\\rceil$ comparisons.

    Args:
        m: The manifest, with dependencies already checked to point earlier.
        offsets: Each partition entry's file offset, for diagnostics.
        edges: The total number of dependencies.
        budget: Charged before the simulation.

    Raises:
        StoreError: `FORMAT` at a repeated (name, sub-partition) pair, which would make the order ambiguous, or else at the first misplaced partition.
    """
    _check_distinct_partitions(m, offsets, budget)
    var n = len(m.partitions)
    var log = 1
    while (1 << log) < n + 1:
        log += 1
    _charge(budget, n * (log + 2) + edges, offsets[0] if n > 0 else 0)
    # Dependents in compressed rows: first[d] .. first[d + 1] list the partitions that depend on d.
    var first = List[Int](length=n + 1, fill=0)
    for i in range(n):
        for d in m.partitions[i].dependencies:
            first[d + 1] += 1
    for i in range(n):
        first[i + 1] += first[i]
    var fill = first.copy()
    var dependents = List[Int](length=edges, fill=0)
    var waiting = List[Int](length=n, fill=0)
    for i in range(n):
        waiting[i] = len(m.partitions[i].dependencies)
        for d in m.partitions[i].dependencies:
            dependents[fill[d]] = i
            fill[d] += 1
    var heap = List[Int](capacity=n)
    for i in range(n):
        if waiting[i] == 0: _heap_push(m, heap, i)
    for position in range(n):
        # Position's dependencies all precede it and were popped, so the heap is nonempty.
        var next = _heap_pop(m, heap)
        if next != position: raise StoreError(StoreErrorKind.FORMAT, "manifest partitions not in the specified load order", offsets[position])
        for e in range(first[position], first[position + 1]):
            var dependent = dependents[e]
            waiting[dependent] -= 1
            if waiting[dependent] == 0: _heap_push(m, heap, dependent)


struct _ByPartition[o: Origin[mut=False]](_Precedes):
    var m: Pointer[_Manifest, Self.o]

    def __init__(out self, ref[Self.o] m: _Manifest):
        self.m = Pointer(to=m)

    def precedes(self, a: Int, b: Int) -> Bool:
        return _partition_less(self.m[], a, b)


def _check_distinct_partitions(m: _Manifest, offsets: List[Int], mut budget: Budget) raises StoreError:
    # Sort positions by (name, sub), then compare neighbours.
    var n = len(m.partitions)
    var order = _stable_order(_ByPartition(m), n, budget, offsets[0] if n > 0 else 0)
    for i in range(1, n):
        if not _partition_less(m, order[i - 1], order[i]): raise StoreError(StoreErrorKind.FORMAT, "manifest repeats a partition name and sub-partition number", offsets[max(order[i - 1], order[i])])

