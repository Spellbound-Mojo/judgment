"""Bank snapshots and the theorem import and export records of a `Session` (ws_session.mojo).

A `Snapshot` is a checked bank prefix and its profile; `TheoremSource` writes theorems statement-only into a
session, `TheoremExport` lists a session's theorems for a library, and `TheoremIdentity` names one across both.
"""
from .errors import LibErrorKind
from std.collections import Array, Dict
from std.hash import Hasher
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import DagBank, DagView, DagWriter, DECL_AXIOM, DECL_DEFINITION, DECL_PROVEN, DeclId, NONE, T_DECL
from .errors import _kernel_error, LibError


@fieldwise_init
struct TheoremIdentity(Equatable, Hashable, ImplicitlyCopyable, Writable):
    """A library's 32-byte identity of a declaration, a statement or a version; never evidence."""

    var bytes: Array[UInt8, 32]
    """The digest's bytes."""

    def __init__(out self, *, copy: Self):
        """Copy the identity.

        Args:
            copy: The identity to copy.
        """
        self.bytes = copy.bytes.copy()

    def __eq__(self, other: Self) -> Bool:
        """Compare all bytes.

        Args:
            other: The identity to compare.

        Returns:
            Whether both hold the same bytes.
        """
        for i in range(32):
            if self.bytes[i] != other.bytes[i]:
                return False
        return True

    def __hash__[H: Hasher](self, mut hasher: H):
        """Hash every byte.

        Parameters:
            H: The table's hasher.

        Args:
            hasher: The hash state.
        """
        for i in range(32):
            self.bytes[i].__hash__(hasher)

    def write_to(self, mut writer: Some[Writer]):
        """Write 64 lowercase hexadecimal digits.

        Args:
            writer: The destination.
        """
        var digits = String("0123456789abcdef")
        for i in range(32):
            var high = Int(self.bytes[i] >> 4)
            var low = Int(self.bytes[i] & 15)
            writer.write(digits[byte=high:high + 1], digits[byte=low:low + 1])


struct ImportBase(Movable):
    """What a session's workspace holds when a source declares into it: the source resolves its references from it."""

    var view: DagView
    """The workspace's rows: the core prefix, the profile, and whatever the session added."""
    var profile: Int
    """The profile the session's bank was built over, as the library names profiles."""
    var theory: UInt32
    """The theory the import's segment extends: the session's current one."""
    var imported: Dict[TheoremIdentity, UInt32]
    """The declarations earlier imports declared, by their library identities."""

    def __init__(out self, view: DagView, profile: Int, theory: UInt32, imported: Dict[TheoremIdentity, UInt32]):
        """A base for one import.

        Args:
            view: The workspace's view.
            profile: The profile.
            theory: The theory the segment extends.
            imported: Earlier imports' declarations by identity.
        """
        self.view = view.copy()
        self.profile = profile
        self.theory = theory
        self.imported = imported.copy()


struct ImportedLayer(Movable):
    """What a source declared into a workspace: its untrusted account, which the session decides and checks."""

    var decls: List[UInt32]
    """The declarations written, in commit order."""
    var identities: List[TheoremIdentity]
    """Their library identities, in the same order."""
    var standins: Dict[TheoremIdentity, UInt32]
    """Each library `Proven`'s identity → its `Axiom` stand-in."""
    var providers: Dict[TheoremIdentity, UInt32]
    """Each statement identity whose provider was declared → that declaration."""
    var version: TheoremIdentity
    """The library version read."""
    var source: String
    """The library's name, for provenance."""
    var whole_layer_in_order: Bool
    """The source's claim that the class layer written is the library's whole layer, in its commit order."""
    var segment: Optional[Tuple[UInt32, UInt32]]
    """The import's segment, over `ImportBase.theory`, and its declaration count; none when nothing was written."""

    def __init__(out self, version: TheoremIdentity, var source: String):
        """An empty layer of a version.

        Args:
            version: The version.
            source: The library's name.
        """
        self.decls = List[UInt32]()
        self.identities = List[TheoremIdentity]()
        self.standins = Dict[TheoremIdentity, UInt32]()
        self.providers = Dict[TheoremIdentity, UInt32]()
        self.version = version
        self.source = source^
        self.whole_layer_in_order = False
        self.segment = None

    @staticmethod
    def snapshot(var bank: DagBank, writer: ArcPointer[DagWriter], profile: Int, core_end: UInt64,
                 marker: Optional[ProfileMarker] = None,
                 var aliases: Dict[String, UInt32] = Dict[String, UInt32](),
                 var unresolved: Dict[String, String] = Dict[String, String](),
                 var imports: Dict[Int, TheoremIdentity] = Dict[Int, TheoremIdentity](),
                 version: Optional[TheoremIdentity] = None,
                 var profile_axioms: List[UInt32] = List[UInt32]()) raises LibError -> Snapshot:
        """Build a `Snapshot` over a verified bank (Store implementer interface).

        Args:
            bank: Verified bank transferred to the snapshot.
            writer: Bank writer for subsequent seals.
            profile: Profile id.
            core_end: Sequence number ending the core prefix.
            marker: Optional profile marker.
            aliases: Optional fact alias map.
            unresolved: Optional unresolved alias reasons.
            imports: Optional imported declaration identities.
            version: Optional library version identity.
            profile_axioms: The profile's axioms, strictly increasing, each past the core; sessions over the snapshot
                classify them `PROFILE_AXIOM`.

        Returns:
            Checked `Snapshot`.

        Raises:
            LibError: On invalid bank, writer, marker, or profile axiom.
        """
        return _snapshot(bank^, writer, profile, core_end, marker, aliases^, unresolved^, imports^, version,
                         profile_axioms^)


trait TheoremSource:
    """A library that gives theorems statement-only: the Store's `Library` implements it.

    A source is in the trusted base for what it imports: its statements
    (stand-ins, recorded as `IMPORTED_STATEMENT` with their library, version
    and identity) and, when it claims `whole_layer_in_order`, its class
    layer's coregularity, which the session then does not check pairwise
    and records as trusted (`Fact.trusted_class_layer`, `TheoremExport.trusted_layers`).
    """

    def resolve(self, names: List[String], mut budget: Budget) raises LibError -> List[TheoremIdentity]:
        """Name the statements of theorems, by their export names.

        Args:
            names: Export names.
            budget: Charged.

        Returns:
            Each name's statement identity, in order.

        Raises:
            LibError: For a name the library does not export, exhausted work or a typed source failure.
        """
        ...

    def declare(self, wanted: List[TheoremIdentity], mut w: DagWriter, base: ImportBase, mut budget: Budget) raises LibError -> ImportedLayer:
        """Write the closure of the wanted statements' providers, and the whole class layer, into `w`.

        Declarations go in the library's commit order into one new segment
        over `base.theory`, each parented on the theory just after the one before; a `Proven` as an `Axiom` with the same fields,
        its stand-in. The rows are untrusted: the session decides and checks
        them.

        Args:
            wanted: Statement identities.
            w: The workspace's writer.
            base: What the workspace holds.
            budget: Charged.

        Returns:
            The layer written.

        Raises:
            LibError: For a missing statement, unreadable version, exhausted work or a typed source failure.
        """
        ...


comptime REF_OWN: UInt64 = 0
"""A reference to an earlier row of `TheoremExport.rows`."""


comptime REF_IMPORT: UInt64 = 1
"""A reference to `TheoremExport.imports[i]`, a library declaration (with a part, for a head)."""


comptime REF_PROFILE: UInt64 = 2
"""A reference to the profile's k-th declaration in commit order (with a part, for a head)."""


comptime REF_CORE: UInt64 = 3
"""A reference to a row of the core prefix by its id: in a `NODE` row's head field a head, as a declaration operand a
declaration; for a context, the id `NONE` is the session's base frame, the empty frame rebased onto its theory."""


def export_ref(kind: UInt64, index: UInt32, part: UInt32 = 0) -> UInt64:
    """Tag a reference: `kind << 62 | part << 32 | index`.

    Args:
        kind: `REF_OWN`, `REF_IMPORT`, `REF_PROFILE` or `REF_CORE`.
        index: The row, import or profile position.
        part: A head's part of its declaration; 0 otherwise.

    Returns:
        The reference.
    """
    return (kind << 62) | (UInt64(part & 0x3FFF_FFFF) << 32) | UInt64(index)


def valid_theorem_name(name: String) -> Bool:
    """Whether a name is a theorem name (Definition L-3a of the library theory, docs/content/store/theory/library.md):
    dot-separated components, each in snake_case (`[a-z][a-z0-9_]*`), such as
    `hol_probability.martingale.martingale_convergence`, whose first component is not `judgment`, which canonical
    names `judgment.stmt.<sid>` use. `Session.export` takes a theorem name or a canonical name.

    Args:
        name: The name.

    Returns:
        True for a theorem name.
    """
    var start = True
    for c in name.as_bytes():
        if c == UInt8(ord(".")):
            if start:
                return False
            start = True
            continue
        var lower = c >= UInt8(ord("a")) and c <= UInt8(ord("z"))
        if start and not lower:
            return False
        if not (lower or (c >= UInt8(ord("0")) and c <= UInt8(ord("9"))) or c == UInt8(ord("_"))):
            return False
        start = False
    if start:
        return False
    return not (name == "judgment" or name.startswith("judgment."))


def _export_name(name: String) -> Bool:
    # A theorem name (`valid_theorem_name`), or a canonical name `judgment.stmt.<sid>`, its sid 64 hex digits in either
    # case as `Identity.from_hex` reads them, whose statement the Store checks at publication. The Store's
    # `_check_export_name` applies the same rule; test_ws_session's table of accepted and refused names is the Store's
    # tests' too.
    if name.startswith("judgment.stmt."):
        var sid = name.as_bytes()[14:]
        if len(sid) != 64:
            return False
        for c in sid:
            var digit = c >= UInt8(ord("0")) and c <= UInt8(ord("9"))
            var lower = c >= UInt8(ord("a")) and c <= UInt8(ord("f"))
            if not (digit or lower or (c >= UInt8(ord("A")) and c <= UInt8(ord("F")))):
                return False
        return True
    return valid_theorem_name(name)


@fieldwise_init
struct ExportImport(ImplicitlyCopyable):
    """A library declaration an export cites: its identity (a stand-in's library `Proven`) and the version read."""

    var identity: TheoremIdentity
    """The declaration's library identity."""
    var version: TheoremIdentity
    """The library version it was imported from."""


@fieldwise_init
struct ExportRow(Copyable):
    """One row of an export's closure, in bank-independent fields.

    By table: `POOL` its bytes; `NODE` (head ref, payload, children refs),
    the head ref always a head (`REF_CORE` with a core head's id, or a
    declaration's part by `REF_PROFILE` or `REF_IMPORT`) while elsewhere a
    `REF_CORE` declaration operand is a declaration's id;
    a pooled payload or a local node's local as a ref; `LOCAL` (name ref,
    or (`REF_CORE`, `NONE`) for an unnamed local, type ref); `CONTEXT` (parent ref, entry kind, entry ref), a rebase as
    (`REF_CORE` `NONE`, 0, 0); `HSET` its node refs; `DSET` (tag, ref) pairs;
    `PROOF` (rule, operands), each reference operand of the rule's layout a
    ref; `DECL` the `Proven`'s (name ref, statement ref, proof ref).
    """

    var table: UInt8
    """The row's table."""
    var fields: List[UInt64]
    """Its fields."""


struct TheoremExport(Copyable):
    """A session theorem with its checked proof over its imports, for a library to publish.

    The receiver replays it: each proof row through the construction
    engine from its rule and operands, which recomputes the conclusion,
    hypotheses, dependencies, context, signature and home in the receiver's
    theory, and the library's load (Algorithm L-5) rechecks every row. So
    the value carries no trust, and those fields are not exported.
    """

    var name: String
    """The theorem's name."""
    var profile: Int
    """The profile the session's bank was built over."""
    var imports: List[ExportImport]
    """The library declarations the closure cites."""
    var rows: List[ExportRow]
    """The theorem's closure above the core, the profile and the imports, in an order where each row follows its
    references."""
    var statement: UInt64
    """The statement's ref."""
    var proof: UInt64
    """The ref of the proof row the theorem was declared from."""
    var decl: UInt64
    """The ref of the `Proven` row."""
    var trusted_layers: List[String]
    """Each import of the session whose class layer took the trusted pass, as `library|version`: the theorem's
    sort facts may rest on its coregularity, which the library's producer is trusted for."""

    def __init__(out self, var name: String, profile: Int):
        """An empty export.

        Args:
            name: The name.
            profile: The profile.
        """
        self.name = name^
        self.profile = profile
        self.imports = List[ExportImport]()
        self.rows = List[ExportRow]()
        self.statement = 0
        self.proof = 0
        self.decl = 0
        self.trusted_layers = List[String]()


@fieldwise_init
struct ProfileMarker(ImplicitlyCopyable):
    """The profile a session's snapshot holds above the core, recorded where it was installed or loaded.

    The session checks it against the bank, but its count is the caller's
    word: build it only where the profile itself is installed (or loaded as
    a profile), never from a loaded library, whose declarations may have a
    profile's shape.
    """

    var profile: Int
    """The profile."""
    var declarations: Int
    """Its declarations, which follow the core's in one segment over the root theory."""


struct _SnapshotStore(Movable):
    # A snapshot's storage: the bank and its one writer, shared by every Snapshot over it and every session opened
    # over one. `head` is the bank's latest snapshot, the only prefix a seal extends; `poisoned` records a seal whose
    # rows the bank refused, which no later seal may build on.
    var bank: DagBank
    var writer: ArcPointer[DagWriter]
    var profile: Int
    var core_end: UInt64
    var head: UInt64
    var poisoned: Bool

    def __init__(out self, var bank: DagBank, writer: ArcPointer[DagWriter], profile: Int, core_end: UInt64,
                 head: UInt64):
        self.bank = bank^
        self.writer = writer.copy()
        self.profile = profile
        self.core_end = core_end
        self.head = head
        self.poisoned = False


struct _SnapshotView(Copyable):
    var view: DagView

    def __init__(out self, var view: DagView):
        self.view = view^


struct Snapshot(Copyable):
    """A checked theory a session opens over: a bank's verified prefix and its profile.

    Opaque: only the Store's `Library` and `scalar.build_scalar` make one, and
    a session opened over it never changes it. Copies share the storage; a
    seal (`Session.seal`) makes a new snapshot over a longer prefix of the
    same bank, and the earlier one stays valid over its own prefix. It lists
    its profile axioms: those its maker names and those a sealed session
    declared with `profile_axiom`. A session opened over it classifies each
    `PROFILE_AXIOM` (Definition E-1).
    """

    var _store: ArcPointer[_SnapshotStore]
    var _view: _SnapshotView
    var _marker: Optional[ProfileMarker]
    var _aliases: Dict[String, UInt32]
    var _unresolved: Dict[String, String]
    var _import_identity: Dict[Int, TheoremIdentity]
    var _import_version: Optional[TheoremIdentity]
    var _profile_axioms: List[UInt32]

    def __init__(out self, *, store: ArcPointer[_SnapshotStore], var view: _SnapshotView, marker: Optional[ProfileMarker],
                 var aliases: Dict[String, UInt32] = Dict[String, UInt32](),
                 var unresolved: Dict[String, String] = Dict[String, String](),
                 var import_identity: Dict[Int, TheoremIdentity] = Dict[Int, TheoremIdentity](),
                 import_version: Optional[TheoremIdentity] = None,
                 var profile_axioms: List[UInt32] = List[UInt32]()):
        """Internal; snapshots come from `_snapshot` and `Session.seal`.

        Args:
            store: The storage.
            view: The verified prefix.
            marker: The profile's extent, checked against the prefix.
            aliases: Further names of its facts: a name → the axiom, theorem or definition it names (`import_fact`).
            unresolved: Further names that name no such fact: a name → why `import_fact` refuses it.
            import_identity: Its declarations a library version provides: each → the library's identity of it.
            import_version: That library version.
            profile_axioms: Its profile axioms, strictly increasing: a session over it classifies each
                `PROFILE_AXIOM`.
        """
        self._store = store.copy()
        self._view = view^
        self._marker = marker
        self._aliases = aliases^
        self._unresolved = unresolved^
        self._import_identity = import_identity^
        self._import_version = import_version
        self._profile_axioms = profile_axioms^

    def profile(self) -> Int:
        """The profile the snapshot was built over.

        Returns:
            The profile.
        """
        return self._store[].profile


struct SnapshotRows(Copyable):
    """A sealed snapshot's rows, read-only (Store implementer interface): what `LibraryChange.add_snapshot` reads.

    It holds an immutable `DagView` of exactly the snapshot's verified prefix,
    and the snapshot's profile, core extent and profile axioms. No writer, bank or
    session is reachable from it: a reader can neither add a row nor change
    one, and rows a later seal of the same bank adds lie beyond its view.
    """

    var view: DagView
    """The snapshot's verified prefix: every row below `view.top()` is published, verified and decided."""
    var profile: Int
    """The profile the snapshot's bank was built over, as the library names profiles."""
    var core_end: UInt64
    """The sequence number that ends the core prefix."""
    var profile_end: UInt32
    """The first declaration past the core and the profile: the profile marker's extent, or the core's end without
    one."""
    var profile_axioms: List[UInt32]
    """The snapshot's profile axioms, strictly increasing: a session over it classifies each `PROFILE_AXIOM`."""
    var imports: Bool
    """Whether the snapshot holds declarations of a library version (`Library.snapshot`), which belong to that
    library."""

    def __init__(out self, *, var view: DagView, profile: Int, core_end: UInt64, profile_end: UInt32,
                 var profile_axioms: List[UInt32], imports: Bool):
        """Internal; `snapshot_rows` makes one.

        Args:
            view: The verified prefix.
            profile: The profile.
            core_end: The end of the core prefix.
            profile_end: The first declaration past the core and the profile.
            profile_axioms: The profile axioms.
            imports: Whether the snapshot holds a library version's declarations.
        """
        self.view = view^
        self.profile = profile
        self.core_end = core_end
        self.profile_end = profile_end
        self.profile_axioms = profile_axioms^
        self.imports = imports


def snapshot_rows(snapshot: Snapshot) raises LibError -> SnapshotRows:
    """Read a sealed snapshot's rows (Store implementer interface): its verified prefix as an immutable view.

    Args:
        snapshot: The snapshot.

    Returns:
        Its rows, its profile, its core and profile extent, and its profile axioms.

    Raises:
        LibError: `KERNEL` when the snapshot's profile marker does not match its prefix (unreachable for a snapshot
            `_snapshot` checked).
    """
    ref store = snapshot._store[]
    ref view = snapshot._view.view
    try:
        var budget = Budget(UInt64.MAX)
        var extent = _profile_extent(view, store.core_end, UInt64(view.top()), store.profile, snapshot._marker, budget)
        return SnapshotRows(view=view.copy(), profile=store.profile, core_end=store.core_end, profile_end=extent[0],
                            profile_axioms=snapshot._profile_axioms.copy(),
                            imports=Bool(snapshot._import_version) or len(snapshot._import_identity) > 0)
    except e:
        raise _kernel_error("reading a snapshot's rows: ", e)


def _verified_whole(bank: DagBank) raises LibError -> UInt64:
    # The bank's committed rows, when every one is published, verified and decided by the theory pass, none refused.
    var top = bank.committed()
    if bank.first_refusal() or bank.theory_refusal():
        raise LibError(LibErrorKind.KERNEL, "the bank refused a row")
    if bank.watermark() != top or bank.theory_mark() < top:
        raise LibError(LibErrorKind.KERNEL, "the bank's rows are not all verified and decided")
    return top


def _snapshot(var bank: DagBank, writer: ArcPointer[DagWriter], profile: Int, core_end: UInt64,
              marker: Optional[ProfileMarker] = None, var aliases: Dict[String, UInt32] = Dict[String, UInt32](),
              var unresolved: Dict[String, String] = Dict[String, String](),
              var imports: Dict[Int, TheoremIdentity] = Dict[Int, TheoremIdentity](),
              version: Optional[TheoremIdentity] = None,
              var profile_axioms: List[UInt32] = List[UInt32]()) raises LibError -> Snapshot:
    """A snapshot over a bank whose rows are all checked: the Store's `Library` and `scalar.build_scalar` make one.

    Args:
        bank: The bank, which the snapshot owns from now on.
        writer: The bank's writer, for later seals.
        profile: The profile the bank was built over.
        core_end: The sequence number that ends the core prefix.
        marker: The profile's extent, as its installer recorded it; checked against the bank. Without it there is no
            profile.
        aliases: Further names of the bank's axioms, theorems and definitions, each → that declaration, as a library's
            theorem names (section 4) name its providers. `import_fact` resolves such a name to its declaration before
            any declaration name, so a later declaration of the same name (a sealed session's) does not capture it.
        unresolved: Further names that name no axiom, theorem or definition (a type definition's fact, say), each →
            why: `import_fact` refuses them with that reason.
        imports: The bank's declarations a library version provides, each → its identity in that library: each past
            the core and the profile. A session over the snapshot holds them as imports from that version, so an
            export of a proof citing them cites them by identity (`REF_IMPORT`), and the library's next version takes
            it (`Library.change().add`). Two declarations may share an identity (a replaced proof's theorem and its
            replacement, I4b); the session resolves the identity to the later one.
        version: That library version; required with `imports`.
        profile_axioms: The bank's axioms of its semantic profile, strictly increasing, each past the core: a session
            over the snapshot classifies each `PROFILE_AXIOM` (Definition E-1).

    Returns:
        The snapshot.

    Raises:
        LibError: `KERNEL` for a writer of another bank, rows not all published, verified and decided or one refused,
            a marker that does not match the bank, or a profile axiom that is not an axiom of the bank past its core,
            or out of order.
    """
    try:
        if writer[].view().bank() != bank.bank():
            raise LibError(LibErrorKind.KERNEL, "the writer is another bank's")
        var top = _verified_whole(bank)
        var view = bank.verified_view()
        var budget = Budget(UInt64.MAX)
        var extent = _profile_extent(view, core_end, top, profile, marker, budget)
        var store = ArcPointer(_SnapshotStore(bank^, writer, profile, core_end, top))
        var decls = view.counts_at(top)[T_DECL]
        for item in aliases.items():
            var named = item.value < decls
            if named:
                var k = view.decl_kind(DeclId(item.value))
                named = k == DECL_AXIOM or k == DECL_PROVEN or k == DECL_DEFINITION
            if not named:
                raise LibError(LibErrorKind.KERNEL, String("the alias ", item.key, " names no axiom, theorem or definition of the bank"))
        if len(imports) > 0 and not version:
            raise LibError(LibErrorKind.KERNEL, "imports without the library version they come from")
        for item in imports.items():
            # An import is a declaration past the core and the profile: those are cited by id and position.
            if item.key < Int(extent[0]) or item.key >= Int(decls):
                raise LibError(LibErrorKind.KERNEL, "an import is not a declaration of the bank past its core and profile")
        # A profile axiom is an axiom of the bank past the core; strictly increasing, so each is listed once.
        var after = view.counts_at(core_end)[T_DECL]
        for d in profile_axioms:
            if d < after or d >= decls or view.decl_kind(DeclId(d)) != DECL_AXIOM:
                raise LibError(LibErrorKind.KERNEL, "a profile axiom is not an axiom of the bank past its core, or out of order")
            after = d + 1
        return Snapshot(store=store, view=_SnapshotView(view^), marker=marker, aliases=aliases^, unresolved=unresolved^,
                        import_identity=imports^, import_version=version, profile_axioms=profile_axioms^)
    except e:
        raise _kernel_error("making a snapshot: ", e)


def _profile_extent(view: DagView, core_end: UInt64, prefix: UInt64, profile: Int, marker: Optional[ProfileMarker],
                    mut budget: Budget) raises LibError -> Tuple[UInt32, Bool]:
    # The end of the profile's declarations, and whether nothing but the profile lies beyond the core. The extent is
    # never inferred from the snapshot's shape (a library loaded over the bare core has a profile's shape): it is the
    # marker's, checked against the bank — its declarations one segment over the root theory at positions 1 to n —
    # and without a marker there is no profile.
    if core_end > prefix:
        raise LibError(LibErrorKind.KERNEL, "the core prefix ends beyond the snapshot")
    var first = view.counts_at(core_end)[T_DECL]
    var end = view.counts_at(prefix)[T_DECL]
    if not marker:
        return (first, False)
    var m = marker.value()
    if m.profile != profile:
        raise LibError(LibErrorKind.KERNEL, "the profile marker names another profile")
    if m.declarations < 0 or UInt32(m.declarations) > end - first:
        raise LibError(LibErrorKind.KERNEL, "the profile marker counts more declarations than the snapshot holds")
    budget.charge(UInt64(m.declarations))
    var root = view.core().root
    var segment = UInt32(NONE)
    for k in range(m.declarations):
        var row = view.decl(DeclId(first + UInt32(k)))
        if k == 0:
            segment = row.segment.index
            if view.segment_base(row.segment).index != root:
                raise LibError(LibErrorKind.KERNEL, "the profile marker's declarations do not extend the root theory")
        if row.segment.index != segment or row.position != UInt32(k + 1):
            raise LibError(LibErrorKind.KERNEL, "the profile marker's declarations are not one segment")
    return (first + UInt32(m.declarations), first + UInt32(m.declarations) == end)
