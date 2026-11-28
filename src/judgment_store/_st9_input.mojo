"""Validated declaration inputs shared by disk loading and snapshot transcription.

Both adapters lend canonical declaration bytes to the same reconstruction loop.
Only the disk adapter decodes section envelopes and checks stated identities;
snapshot records compute their identities once when their owned bytes are made.
Their constructors only validate or borrow input. Both rebuild through the same
declaration implementation, with all later kernel checks still required.
"""
from std.collections import Array, Dict
from termbank import Budget
from termbank.dag import DagView, DagWriter, SegId, TheoryId
from ._st9_decls import _CoreHeads, _Rebuilt, _rebuild_declaration
from ._identity_types import Identity, _identity_less, identity
from .errors import StoreError, StoreErrorKind


def _get_u32(data: Span[mut=False, UInt8, _], at: Int) raises StoreError -> Int:
    if at < 0 or at > len(data) - 4:
        raise StoreError(StoreErrorKind.FORMAT, "truncated section", at)
    var value = 0
    for i in range(4):
        value |= Int(data[at + i]) << (8 * i)
    return value


def _ordered(imports: List[Identity]) raises StoreError:
    for i in range(1, len(imports)):
        if not _identity_less(imports[i - 1], imports[i]):
            raise StoreError(StoreErrorKind.FORMAT, "section 1's identities are not strictly increasing", 4 + 32 * i)


struct _St9Declaration(Movable):
    # Own the canonical bytes whose digest is id. Construct once; adapters only borrow these records.
    var bytes: List[UInt8]
    var id: Identity

    def __init__(out self, var bytes: List[UInt8]):
        self.id = identity(bytes)
        self.bytes = bytes^


@fieldwise_init
struct _DeclarationView[o: Origin[mut=False]](ImplicitlyCopyable):
    var id: Identity
    var bytes: Span[UInt8, Self.o]


def _declaration_starts(data: Span[mut=False, UInt8, _]) raises StoreError -> List[Int]:
    """Validate the section-2 envelope without reading unselected declaration contents (SG4)."""
    var count = _get_u32(data, 0)
    var starts = List[Int]()
    var at = 4
    for _ in range(count):
        if len(data) - at < 36:
            raise StoreError(StoreErrorKind.FORMAT, "truncated section 2", at)
        var length = _get_u32(data, at + 32)
        if length > len(data) - at - 36:
            raise StoreError(StoreErrorKind.FORMAT, "a declaration's length exceeds section 2", at + 32)
        starts.append(at)
        at += 36 + length
    if at != len(data):
        raise StoreError(StoreErrorKind.FORMAT, "bytes after section 2's declarations", at)
    return starts^


def _section_declaration[o: Origin[mut=False]](data: Span[UInt8, o], starts: List[Int], position: Int
                                               ) raises StoreError -> _DeclarationView[o]:
    # The offsets belong to this immutable section; hash only the requested declaration (SG1).
    if position < 0 or position >= len(starts):
        raise StoreError(StoreErrorKind.FORMAT, "a declaration's position exceeds section 2", 0)
    var at = starts[position]
    var length = _get_u32(data, at + 32)
    var bytes = data[at + 36:at + 36 + length]
    var id = identity(bytes)
    for j in range(32):
        if id.bytes[j] != data[at + j]:
            raise StoreError(StoreErrorKind.IDENTITY, "a declaration's bytes do not have its stated identity", at)
    return _DeclarationView(id, bytes)


trait _St9Input:
    """Immutable source of import identities and canonical declarations for the row loader."""

    def import_count(self) -> Int:
        ...

    def import_identity(self, at: Int) -> Identity:
        ...

    def declaration_count(self) -> Int:
        ...

    def declaration_identity(self, at: Int) -> Identity:
        ...

    def rebuild(self, at: Int, refs: Dict[Identity, UInt32], heads: _CoreHeads, view: DagView,
                mut w: DagWriter, segment: SegId, parent: TheoryId, proof: UInt32,
                mut budget: Budget, local: Dict[Identity, UInt32]) raises StoreError -> _Rebuilt:
        ...


struct _St9SectionInput[o: Origin[mut=False]](_St9Input, Movable):
    var imports: List[Identity]
    var declarations: List[_DeclarationView[Self.o]]

    def __init__(out self, imports: Span[mut=False, UInt8, _], declarations: Span[UInt8, Self.o]) raises StoreError:
        """Decode section envelopes before reconstruction, retaining borrowed declaration slices."""
        var nimports = _get_u32(imports, 0)
        if 32 * nimports != len(imports) - 4:
            raise StoreError(StoreErrorKind.FORMAT, "section 1's count does not match its bytes", 0)
        self.imports = List[Identity](capacity=nimports)
        for i in range(nimports):
            var id = Identity(Array[UInt8, 32](fill=0))
            for j in range(32):
                id.bytes[j] = imports[4 + 32 * i + j]
            self.imports.append(id)
        _ordered(self.imports)
        self.declarations = List[_DeclarationView[Self.o]]()
        var starts = _declaration_starts(declarations)
        for i in range(len(starts)):
            self.declarations.append(_section_declaration(declarations, starts, i))

    def import_count(self) -> Int:
        return len(self.imports)

    def import_identity(self, at: Int) -> Identity:
        return self.imports[at]

    def declaration_count(self) -> Int:
        return len(self.declarations)

    def declaration_identity(self, at: Int) -> Identity:
        return self.declarations[at].id

    def rebuild(self, at: Int, refs: Dict[Identity, UInt32], heads: _CoreHeads, view: DagView,
                mut w: DagWriter, segment: SegId, parent: TheoryId, proof: UInt32,
                mut budget: Budget, local: Dict[Identity, UInt32]) raises StoreError -> _Rebuilt:
        return _rebuild_declaration(self.declarations[at].bytes, refs, heads, view, w, segment, parent, proof, budget, local=local)


struct _St9SnapshotInput[o: Origin[mut=False]](_St9Input, Movable):
    var imports: List[Identity]
    var records: Span[_St9Declaration, Self.o]

    def __init__(out self, var imports: List[Identity], records: Span[_St9Declaration, Self.o]) raises StoreError:
        """Borrow owned canonical records without a bulk section buffer or a second hash pass."""
        _ordered(imports)
        self.imports = imports^
        self.records = records

    def import_count(self) -> Int:
        return len(self.imports)

    def import_identity(self, at: Int) -> Identity:
        return self.imports[at]

    def declaration_count(self) -> Int:
        return len(self.records)

    def declaration_identity(self, at: Int) -> Identity:
        return self.records[at].id

    def rebuild(self, at: Int, refs: Dict[Identity, UInt32], heads: _CoreHeads, view: DagView,
                mut w: DagWriter, segment: SegId, parent: TheoryId, proof: UInt32,
                mut budget: Budget, local: Dict[Identity, UInt32]) raises StoreError -> _Rebuilt:
        return _rebuild_declaration(self.records[at].bytes, refs, heads, view, w, segment, parent, proof, budget, local=local)
