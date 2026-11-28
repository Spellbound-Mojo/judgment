"""The Store's library as a theorem database.

Disk operations have deferred `*_io` actions. The synchronous entry points run the same owned operations through
fp_mojo, preserving mutable budgets and pending changes on domain refusal.

`Library.open` reads a proof-DAG library's version from its manifest alone: no partition file and no proof row.
`theorems` lists what the version provides, `find` looks one statement up by name or by statement identity, and
`dependents` lists the statements whose providers cite it, by record or by proof.

`Library.create` publishes a new library's first version over a profile. `Library.change` starts a pending change over
the opened version: articles and session theorems (`TheoremExport`) to add, theorems whose proofs to replace (I4b)
and statements to withdraw. `LibraryChange.publish` writes them as the next version, atomically, and is
refused (`CONFLICT`) when another version was published since the library was opened; `rebase` moves the pending
change onto the current version, checking it again, so that it can be published there.

Names: a manifest alias (section 4) when the library has one for the statement; otherwise the name its provider's
declaration record carries in the declaration index (section 7); otherwise the statement's canonical
name `judgment.stmt.<sid>`.
"""
from ._st9_import import _St9Layer
from judgment_shell import LibError, LibErrorKind
from ._library_dir import _read_version
from ._library_catalog import _LibraryCatalog, _parse_sid
from std.collections import Array, Dict
from std.builtin.rebind import rebind_var
from std.memory import ArcPointer
from fp.callables import OnceThunk
from fp.data import Result, Ok, Err
from fp.effects.async_runtime import IO
from ._effects import _BudgetResult, _BudgetValue, _run_store_io
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_DEFINITION, DECL_PROVEN, NONE, DagBank, DagLimits, DagWriter, DeclId
from judgment_shell import (
    ImportBase, ImportedLayer, ProfileMarker, Snapshot, SnapshotRows, TheoremExport, TheoremIdentity, TheoremSource,
    snapshot_rows, valid_theorem_name,
)

from ._convert_dag import _ConversionRequest, _convert_into_run
from ._identity_types import Identity, Reference
from ._order import _Precedes, _merge_order, _ByBytes
from ._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE, PROFILE_NONE
from ._library_change import _LIBRARY_NAME, _publish_change, _st9_create
from ._profiles import _profile_name, _st9_profile_of
from ._library_dir import _current
from ._library_snapshot import _SnapshotBank, _publish_snapshot
from ._manifest import (
    AXIOM, DEFINITIONAL, PROFILE, PROVEN, _Manifest,
)
from ._st9_import import _st9_declare_into
from ._st9_library import (
    _FoundationProfile, _NoProfile, _St9Library, _St9ProfileBuilder, _canonical_name, _read_file, _st9_base_aliases,
    _st9_check_loaded, _st9_load_library,
)
from ._st9_bank import _St9Core, _st9_decide_theories
from ._theorem_names import _normalized_name
from .errors import StoreError, StoreErrorKind, _context


def _kind_name(kind: UInt8) -> String:
    if kind == PROVEN:
        return "theorem"
    if kind == AXIOM:
        return "axiom"
    if kind == DEFINITIONAL:
        return "definitional"
    if kind == PROFILE:
        return "profile"
    return String("kind ", Int(kind))


struct _ByValue[o: Origin[mut=False]](_Precedes):
    var xs: Span[Int, Self.o]

    def __init__(out self, ref[Self.o] xs: List[Int]):
        self.xs = Span(xs)

    def precedes(self, a: Int, b: Int) -> Bool:
        return self.xs[a] < self.xs[b]


def normalized_theorem_name(long: String) -> Optional[String]:
    """A source's long name as a theorem name (Definition L-3b), as a library names a theorem converted from it.

    Each `.`-separated component is normalized (`-` to `_`, word boundaries to `_`, lowercase, a prime to `_prime`),
    such as `Judgment_Mathlib.Judgment_Mathlib.scalar_x82_G1` to `judgment_mathlib.judgment_mathlib.scalar_x82_g1`.

    Args:
        long: The long name.

    Returns:
        The theorem name, or None when a component has no normalized form or the result is not a theorem name.
    """
    return _normalized_name(long)


def _profile_library[B: _St9ProfileBuilder](builder: B, mut budget: Budget) raises StoreError -> _St9Library:
    # The core and the library's profile alone, as a load builds them before its partitions (the same builders and
    # theory pass as `snapshot`'s load), every row checked, and nothing the writer did not publish.
    var bank = DagBank(DagLimits(), String())
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var decls = builder.build(bank, w, budget)
    _st9_decide_theories(bank)
    core.add_profile(w[].view(), decls, budget)
    var rows = _st9_check_loaded(bank, 1)
    if UInt64(w[].view().top()) != UInt64(bank.committed()):
        raise StoreError(StoreErrorKind.KERNEL, "the profile's build left rows its writer did not publish")
    return _St9Library(bank^, w, core^, List[UInt32](), List[Identity](), rows, 0, 0)


def _profile_axioms(lib: _St9Library) raises StoreError -> List[UInt32]:
    # The profile's axioms, in commit order: a foundation profile's only axioms are its classical principles, which a
    # session over the snapshot classifies `PROFILE_AXIOM` (Definition E-1). One read per profile declaration, a number
    # the profile fixes.
    var view = lib.writer[].view()
    var out = List[UInt32]()
    for i in range(lib.core.profile_start, lib.core.library_start):
        var d = lib.core.decls[i]
        if view.decl_kind(DeclId(d)) == DECL_AXIOM:
            out.append(d)
    return out^


def _profile_snapshot(var lib: _St9Library, profile: Int) raises StoreError -> Snapshot:
    # The profile's bank as a snapshot with the profile's marker and its axioms, and no declaration of the library's
    # own: no alias and no import identity (a statement-only import adds them, `Session.import_theorems`).
    var marker = Optional[ProfileMarker]()
    if profile != PROFILE_NONE:
        marker = ProfileMarker(profile, len(lib.core.profile()))
    var axioms = _profile_axioms(lib)
    var core_end = lib.core.core_end
    var writer = lib.writer
    return ImportedLayer.snapshot(lib^.take_bank(), writer, profile, core_end, marker, profile_axioms=axioms^)


def _canonical_sid(name: String) -> Optional[Identity]:
    # The statement a canonical name `judgment.stmt.<sid>` names; None for any other name.
    if not name.startswith("judgment.stmt."):
        return None
    return _parse_sid(String(name[byte=14:]))


def _check_export_name(name: String) raises StoreError:
    # A session theorem's name: a theorem name, or a canonical name (checked against its statement at publication).
    # judgment_shell's `Session.export` applies the same rule; test_theorem_library and test_ws_session share one
    # table of accepted and refused names.
    if not _canonical_sid(name):
        _check_theorem_name(name)


def _check_theorem_name(name: String) raises StoreError:
    if not valid_theorem_name(name):
        raise StoreError(StoreErrorKind.LIBRARY, String("theorem name ", name, ": each dot-separated component must be ",
                                                        "snake_case, [a-z][a-z0-9_]*, and the first not ",
                                                        "judgment, such as ",
                                                        "hol_probability.martingale.martingale_convergence"))


def _identity_of(bytes: Array[UInt8, 32]) -> Identity:
    return Identity(bytes.copy())


struct TheoremInfo(Copyable, Movable, Writable):
    """One statement a library version provides, as its manifest records it."""

    var name: String
    """Its alias, else its provider declaration's name, else its canonical name `judgment.stmt.<sid>`."""
    var sid: Identity
    """The statement identity (Definition I-6)."""
    var kind: String
    """`theorem`, `axiom`, `definitional` or `profile`."""
    var partition: Int
    """The sub-partition that declares the provider; -1 for a profile statement."""
    var provider: Reference
    """The provider's declaration identity and part."""
    var citations: List[Identity]
    """The library declarations the provider's record cites (statement-level dependencies, section 7)."""

    def __init__(out self, var name: String, sid: Identity, var kind: String, partition: Int, provider: Reference,
                 var citations: List[Identity]):
        """Make a statement's entry.

        Args:
            name: Its name.
            sid: Its statement identity.
            kind: Its kind.
            partition: Its provider's sub-partition, or -1.
            provider: Its provider's declaration identity and part.
            citations: The declarations its provider's record cites.
        """
        self.name = name^
        self.sid = sid
        self.kind = kind^
        self.partition = partition
        self.provider = provider
        self.citations = citations^

    def write_to[W: Writer](self, mut writer: W):
        """Write the entry as `name kind sid`.

        Parameters:
            W: The writer's type.

        Args:
            writer: The writer.
        """
        writer.write(self.name, " ", self.kind, " ", self.sid)


def _name_into(mut aliases: Dict[String, UInt32], mut unresolved: Dict[String, String], key: String, catalog: _LibraryCatalog,
               target: List[UInt32], why: List[String]):
    # Resolve with exactly the same precedence as Library.find and statement-only imports.
    var i = catalog.position(key)
    if i < 0:
        unresolved[key] = String("names no statement of this library version")
        return
    if target[i] != NONE:
        aliases[key] = target[i]
    else:
        unresolved[key] = why[i]


@fieldwise_init
struct _LibraryAliases(Movable):
    # Named owned fields can be transferred into a snapshot without cloning tuple elements.
    var aliases: Dict[String, UInt32]
    var unresolved: Dict[String, String]


def _library_aliases(catalog: _LibraryCatalog, lib: _St9Library) raises StoreError -> _LibraryAliases:
    # Every name `Library.find` takes for a statement → the loaded declaration that provides it, in `find`'s order: its
    # canonical name `judgment.stmt.<sid>`, then its theorem names (section 4), then its provider's declaration name
    # (section 7); an earlier name is not taken over by a later one. The provider is found by its identity
    # among the version's declarations (a replacement after the declaration it replaces), the core's and the
    # profile's. `import_fact` takes an axiom, a theorem or a definition's equation (part 0); a name of another
    # statement (a type definition's fact, an instance definition's or a specification's) is refused, with the
    # reason, by `import_fact`.
    # The core's lists hold the profile's declarations after the core's (`_St9Core.add_profile`).
    ref m = catalog.manifest
    var by_identity = Dict[Identity, UInt32]()
    for i in range(len(lib.core.decls)):
        by_identity[lib.core.identities[i]] = lib.core.decls[i]
    for i in range(len(lib.decls)):
        by_identity[lib.identities[i]] = lib.decls[i]
    var view = lib.writer[].view()
    var target = List[UInt32]()
    var why = List[String]()
    for st in m.statements:
        var d = by_identity.get(st.provider.identity)
        if not d:
            raise StoreError(StoreErrorKind.FORMAT, String("statement ", st.identity, "'s provider ",
                                                           st.provider.identity, " is not a loaded declaration"))
        var kind = view.decl_kind(DeclId(d.value()))
        if st.provider.part == 0 and (kind == DECL_AXIOM or kind == DECL_PROVEN or kind == DECL_DEFINITION):
            target.append(d.value())
            why.append(String())
        else:
            target.append(NONE)
            why.append(String("names part ", st.provider.part, " of a declaration of kind ", kind,
                              ": import_fact takes an axiom, a theorem or a definition's equation"))
    var aliases = Dict[String, UInt32]()
    var unresolved = Dict[String, String]()
    for i in range(len(m.statements)):
        _name_into(aliases, unresolved, _canonical_name(m.statements[i].identity), catalog, target, why)
    for n in m.names:
        if n.statement < 0 or n.statement >= len(m.statements):
            raise StoreError(StoreErrorKind.FORMAT, String("the name ", n.name, " names no statement of the version"))
        _name_into(aliases, unresolved, n.name, catalog, target, why)
    for at in catalog.snapshot_labels:
        _name_into(aliases, unresolved, catalog.labels[at], catalog, target, why)
    return _LibraryAliases(aliases^, unresolved^)


def _load_checked[B: _St9ProfileBuilder](path: String, version: Identity, builder: B, mut budget: Budget,
                                         workers: Int) raises StoreError -> _St9Library:
    # A version loaded whole into a fresh bank over its profile, every row checked: the load rechecks the partitions,
    # then the rows it wrote after that recheck (comparing the partitions' sections with the loaded declarations) are
    # checked as well, and the writer holds no pending row: the bank holds only published, verified, decided rows.
    var lib = _st9_load_library(path, workers, builder, budget, version=Optional(version))
    _ = _st9_check_loaded(lib.bank, workers)
    if UInt64(lib.writer[].view().top()) != UInt64(lib.bank.committed()):
        raise StoreError(StoreErrorKind.KERNEL, "the load left rows its writer did not publish")
    return lib^


def _library_snapshot(var lib: _St9Library, profile: Int, catalog: _LibraryCatalog, version: Identity) raises StoreError -> Snapshot:
    # A loaded, checked library's bank as a snapshot: its profile, when there is one, is the profile's declarations
    # the load installed after the core (`_St9Core.profile`), which is where a profile marker may be built. The
    # version's own declarations are the snapshot's imports, by their identities, so that a proof citing them is
    # exported for the library's next version. The profile's axioms are its profile axioms.
    var names = _library_aliases(catalog, lib)
    var imports = Dict[Int, TheoremIdentity]()
    for i in range(len(lib.decls)):
        imports[Int(lib.decls[i])] = TheoremIdentity(lib.identities[i].bytes.copy())
    var marker = Optional[ProfileMarker]()
    if profile != PROFILE_NONE:
        marker = ProfileMarker(profile, len(lib.core.profile()))
    var axioms = _profile_axioms(lib)
    var core_end = lib.core.core_end
    var writer = lib.writer
    var aliases = Dict[String, UInt32]()
    var unresolved = Dict[String, String]()
    swap(aliases, names.aliases)
    swap(unresolved, names.unresolved)
    return ImportedLayer.snapshot(lib^.take_bank(), writer, profile, core_end, marker, aliases^, unresolved^, imports^,
                     Optional(TheoremIdentity(version.bytes.copy())), axioms^)


@fieldwise_init
struct LibraryRecheck(Copyable, Movable, Writable):
    """What a whole recheck of a library version verified (`Library.recheck`): the same at any worker count."""

    var version: Identity
    """The version's manifest hash."""
    var rows: UInt64
    """The rows the fresh bank committed and verified: the core's, the profile's and the version's."""
    var declarations: List[Identity]
    """The version's declarations' identities, in load order."""
    var providers: Int
    """The statements the version's declarations provide."""
    var exports: Int
    """The theorems the version proves."""

    def write_to(self, mut writer: Some[Writer]):
        """Write the version, rows, declarations, providers and exports.

        Args:
            writer: The writer to write to.
        """
        writer.write(self.version, " rows=", self.rows, " declarations=", len(self.declarations), " providers=",
                     self.providers, " exports=", self.exports)


struct Library(Copyable, Movable, TheoremSource):
    """A proof-DAG library's version, read from its manifest: its statements, their names and dependencies.

    It is a `TheoremSource`: a session imports its theorems statement-only, from the version it was opened at
    (ST9.8). The library's producer is then in the session's trusted base for the statements imported.
    Copies and pending changes share this version's immutable catalog; later publications do not change it.
    """

    var path: String
    """The library directory."""
    var current: Identity
    """The version's manifest hash."""
    var _catalog: ArcPointer[_LibraryCatalog]
    """Shared immutable manifest, name lookup and dependency indexes for this version."""

    def __init__(out self, var path: String, current: Identity, var manifest: _Manifest):
        """Wrap a decoded manifest; `open` reads and checks one.

        Args:
            path: The library directory.
            current: The manifest's hash.
            manifest: The decoded manifest.
        """
        self.path = path^
        self.current = current
        self._catalog = ArcPointer(_LibraryCatalog(manifest^))

    @staticmethod
    def open(path: String, version: Optional[Identity] = None) raises StoreError -> Library:
        """Open a library's version from its manifest; no partition file is read.

        Args:
            path: The library directory.
            version: A manifest hash, `CURRENT` or an ancestor of it; none for `CURRENT`.

        Returns:
            The library at that version.

        Raises:
            StoreError: `FORMAT` for a missing `CURRENT`, a malformed manifest or one that is not a proof-DAG
                library's (format 2.2); `VERSION` for another library format; `DIGEST` for a manifest whose hash differs; `MISSING_DEPENDENCY` for an absent manifest;
                `LIMIT` for an oversized manifest; `IO`.
        """
        return _run_store_io(Library.open_io(path, version))

    @staticmethod
    def open_io(path: String, version: Optional[Identity] = None) -> IO[Library, StoreError]:
        """Defer opening a manifest until the returned IO runs.

        Args:
            path: The library directory, copied into the action.
            version: A pinned version, or absent to select CURRENT at execution.

        Returns:
            An owned IO with the same result and errors as `open`.
        """
        return IO[Library, StoreError].blocking(_OpenLibrary(path, version, None))

    @staticmethod
    def _open(path: String, version: Optional[Identity] = None) raises StoreError -> Library:
        """Synchronous implementation; called only inside its owned IO action."""
        var budget = Budget(UInt64.MAX)
        var found = _read_version(path, version, budget)
        var current = found.version
        return Library(path, current, found^.take_manifest())

    @staticmethod
    def create(path: String, profile: String) raises StoreError -> Library:
        """Publish a new library's first version, over a profile and with no theorem of its own.

        Its theorems come with later versions: `change().add_article` and
        `change().add`.

        Args:
            path: The library directory; created (one level) if absent.
            profile: `none` (the logic core alone), `classical` or `isabelle`.

        Returns:
            The library at its first version.

        Raises:
            StoreError: `LIBRARY` for an unknown profile; `CONFLICT` when the directory already holds a library;
                `LOCKED`, `IO`.
        """
        return _run_store_io(Library.create_io(path, profile))

    @staticmethod
    def create_io(path: String, profile: String) -> IO[Library, StoreError]:
        """Defer creating and publishing an empty library.

        Args:
            path: The destination directory.
            profile: `none`, `classical` or `isabelle`.

        Returns:
            An owned IO with the same result and errors as `create`.
        """
        return IO[Library, StoreError].blocking(_OpenLibrary(path, None, Optional(profile)))

    @staticmethod
    def _create(path: String, profile: String) raises StoreError -> Library:
        """Synchronous implementation; called only inside its owned IO action."""
        var p: Int
        if profile == "none":
            p = PROFILE_NONE
        elif profile == "classical":
            p = PROFILE_CLASSICAL
        elif profile == "isabelle":
            p = PROFILE_ISABELLE
        else:
            raise StoreError(StoreErrorKind.LIBRARY, String("unknown profile ", profile, ": none, classical or isabelle"))
        var v = _st9_create(path, p)
        return Library._open(path, Optional(v))

    def version(self) -> Identity:
        """The version this library was opened at.

        Returns:
            Its manifest hash.
        """
        return self.current

    def is_current(self) raises StoreError -> Bool:
        """Whether the library's `CURRENT` still names this version.

        Returns:
            False when a later version was published since `open`.

        Raises:
            StoreError: `FORMAT` or `IO` from reading `CURRENT`.
        """
        return _run_store_io(self.is_current_io())

    def is_current_io(self) -> IO[Bool, StoreError]:
        """Defer comparing the pinned version with CURRENT.

        Returns:
            An IO producing the comparison, or the read's StoreError.
        """
        return IO[Bool, StoreError].blocking(_IsCurrent(self.path, self.current))

    def _name(self, i: Int) -> String:
        return self._catalog[].name(i)

    def _info(self, i: Int) -> TheoremInfo:
        ref st = self._catalog[].manifest.statements[i]
        var name = self._name(i)
        var citations = List[Identity]()
        var at = self._catalog[].providers[i]
        if at >= 0:
            for c in self._catalog[].manifest.decls[at].cites:
                citations.append(self._catalog[].manifest.decls[c].identity)
        var partition = st.partition.value() if st.partition else -1
        return TheoremInfo(name^, st.identity, _kind_name(st.kind), partition, st.provider, citations^)

    def theorems(self, under: String = "") -> List[TheoremInfo]:
        """The statements the version provides, in the manifest's order (section 3: by statement identity).

        Args:
            under: A category, a dotted name such as `hol_probability.martingale`: only the theorems whose names lie
                below it. Empty for every statement.

        Returns:
            One entry per statement.
        """
        var out = List[TheoremInfo]()
        var prefix = under + "."
        for i in range(len(self._catalog[].manifest.statements)):
            if under.byte_length() == 0 or self._name(i).startswith(prefix):
                out.append(self._info(i))
        return out^

    def categories(self, under: String = "") -> List[String]:
        """The catalogue: the categories directly below a category, from the theorems' dotted names.

        A theorem `a.b.c` lies in category `a.b`, which lies in `a`. So
        `categories()` gives `a` and `categories(under="a")` gives `b`; the
        last component, the theorem's own, is not a category.

        Args:
            under: A category, or empty for the top level.

        Returns:
            The distinct next components, in byte order.
        """
        var out = List[String]()
        var seen = Dict[String, Bool]()
        var prefix = under + "." if under.byte_length() > 0 else String()
        for i in range(len(self._catalog[].manifest.statements)):
            # Names only: no entry is built for a catalogue listing.
            var name = self._name(i)
            if not name.startswith(prefix):
                continue
            var rest = String(name[byte=prefix.byte_length():])
            var dot = rest.find(".")
            if dot <= 0:
                continue
            var c = String(rest[byte=0:dot])
            if c not in seen:
                seen[c] = True
                out.append(c^)
        # The listing reads a manifest already decoded under a budget; it has none of its own.
        var sorted = List[String](capacity=len(out))
        for k in _merge_order(_ByBytes(out), len(out)):
            sorted.append(out[k])
        return sorted^

    def _position(self, key: String) -> Int:
        return self._catalog[].position(key)

    def find(self, key: String) -> Optional[TheoremInfo]:
        """Look a statement up by its statement identity (64 hexadecimal digits) or by name.

        A canonical name `judgment.stmt.<sid>` names its statement; another name is matched against the aliases
        first, then against the providers' declaration names.

        Args:
            key: A statement identity or a name.

        Returns:
            The statement's entry, or None when the version provides no such statement.
        """
        var i = self._position(key)
        if i < 0:
            return None
        return self._info(i)

    def dependents(self, key: String) raises StoreError -> List[TheoremInfo]:
        """The statements whose providers cite a statement's provider directly, by their records or by their current
        proofs (section 7, Definition L-4).

        A record citation is statement-level: a statement that mentions the provider's constant or cites its
        declaration. A proof citation is a use of the provider in the provider's current proof; a replaced proof's
        rows do not count (I4b).

        Args:
            key: A statement identity or a name, as for `find`.

        Returns:
            The dependents' entries, in the manifest's order.

        Raises:
            StoreError: `MISSING_DEPENDENCY` when the version provides no such statement.
        """
        var i = self._position(key)
        if i < 0:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("the library provides no statement ", key))
        var at = self._catalog[].providers[i]
        var out = List[TheoremInfo]()
        if at < 0:
            return out^
        var stmt_indices = List[Int]()
        for dep in self._catalog[]._cited_by[at]:
            for j in self._catalog[]._decl_statements[dep]:
                stmt_indices.append(j)
        # As `categories`: the manifest was decoded under a budget, and this listing has none of its own.
        for k in _merge_order(_ByValue(stmt_indices), len(stmt_indices)):
            out.append(self._info(stmt_indices[k]))
        return out^

    def snapshot(self, mut budget: Budget, workers: Int = 1) raises StoreError -> Snapshot:
        """This version loaded in full and rechecked, as a snapshot a session opens over (`Session.open`).

        A fresh bank gets the logic core and the library's profile, as the writer's bank did, then every partition of
        the version, each row checked (Algorithm L-5 for format 2.2); the snapshot owns that bank. The profile's extent
        is the one installed here. No file of the library is written. Unlike a statement-only import (`declare`), the
        snapshot holds the library's proofs, and its theorems are the session's own declarations: `import_fact` takes a
        theorem's library name (section 4), which names its declaration before any declaration name does, or its
        declaration's name. They are also the session's imports from this version, by identity: a theorem proved from
        them is exported citing them (`Session.export`) and added to a later version (`change().add`), as one
        proved over a statement-only import is. The profile's axioms, the classical principles, are the snapshot's
        profile axioms: a session over it classifies them `PROFILE_AXIOM`.

        Args:
            budget: Charged for the load.
            workers: Parallel check workers.

        Returns:
            The snapshot.

        Raises:
            StoreError: The load's kind: `FORMAT`, `DIGEST`, `IO` for a version or partition that is missing or
                malformed, `LIBRARY` for a row the recheck refuses, `LIMIT`; `KERNEL` for a bank the snapshot
                refuses.
        """
        return _run_store_io(self._read_io[Snapshot, 0](budget, workers)).take(budget)

    def snapshot_io(self, steps: UInt64 = UInt64.MAX, workers: Int = 1) -> IO[Snapshot, StoreError]:
        """Defer `snapshot` with an owned work allowance and pinned manifest.

        Args:
            steps: Maximum work steps for this action.
            workers: Parallel check workers.

        Returns:
            An IO with `snapshot`'s result and typed errors. The action retains no caller budget or mutable session.
        """
        return self._read_io[Snapshot, 0](Budget(steps), workers).map(_BudgetValue[Snapshot]())

    def _snapshot(self, mut budget: Budget, workers: Int = 1) raises StoreError -> Snapshot:
        """Synchronous implementation; called only inside its owned IO action."""
        var profile = _st9_profile_of(self._catalog[].manifest.profile)
        try:
            return _library_snapshot(self._load(profile, budget, workers), profile, self._catalog[], self.current)
        except e:
            raise _context(e, "loading the library as a snapshot: ")

    def profile_snapshot(self, mut budget: Budget) raises StoreError -> Snapshot:
        """The library's profile alone, sealed as a snapshot a session opens over (`Session.open`).

        A fresh bank gets the logic core and the profile this version's manifest names (`none`, `classical` or
        `isabelle`), built by the same builders as `snapshot`'s load, its theories decided and every row checked; no
        partition is read. The snapshot holds no declaration of the library's own, so a session over it imports the
        library's theorems statement-only (`Session.import_theorems`), and their statement identities line up
        with this library's. The profile's axioms, the classical principles, are the snapshot's profile axioms: a
        session over it classifies them `PROFILE_AXIOM`. No file of the library is written.

        The work is charged to `budget` (G3): building the profile, in proportion to its declarations, which are fixed
        by the profile. On a failure nothing of the library or of the caller changes (G9); the fresh bank is dropped.

        Args:
            budget: Charged for building the profile.

        Returns:
            The snapshot, with the profile's marker.

        Raises:
            StoreError: `LIMIT` when the budget runs out; `LIBRARY` for an unknown profile or a profile row
                the check refuses; `KERNEL` for a bank the snapshot refuses. The captured manifest identifies
                the profile: this operation does not reread the library path.
        """
        return _run_store_io(self._read_io[Snapshot, 1](budget, 1)).take(budget)

    def profile_snapshot_io(self, steps: UInt64 = UInt64.MAX) -> IO[Snapshot, StoreError]:
        """Defer `profile_snapshot` with an owned work allowance and pinned manifest.

        Args:
            steps: Maximum work steps for this action.

        Returns:
            An IO with `profile_snapshot`'s result and typed errors. The action retains no caller budget or mutable session.
        """
        return self._read_io[Snapshot, 1](Budget(steps), 1).map(_BudgetValue[Snapshot]())

    def _profile_snapshot(self, mut budget: Budget) raises StoreError -> Snapshot:
        """Synchronous implementation; called only inside its owned IO action."""
        var profile = _st9_profile_of(self._catalog[].manifest.profile)
        try:
            if profile == PROFILE_NONE:
                return _profile_snapshot(_profile_library(_NoProfile(), budget), profile)
            return _profile_snapshot(_profile_library(_FoundationProfile(profile), budget), profile)
        except e:
            raise _context(e, "building the library's profile as a snapshot: ")

    def recheck(self, mut budget: Budget, workers: Int = 1) raises StoreError -> LibraryRecheck:
        """Recheck this version whole (Algorithm L-5 for format 2.2): load it into a fresh bank and check every row.

        The fresh bank gets the logic core and the library's profile, then every partition, as `snapshot` loads it;
        every row is checked, the theory pass decides every theory, and the load compares each partition's sections
        with what it loaded. The report does not depend on `workers`: a version gives the same report at any count.
        No file of the library is written.

        Args:
            budget: Charged for the load.
            workers: Parallel check workers.

        Returns:
            What the recheck verified.

        Raises:
            StoreError: The load's kind: `FORMAT`, `DIGEST`, `IO` for a version or partition that is missing or
                malformed, `LIBRARY` for a row the recheck refuses, `LIMIT`; `KERNEL` otherwise.
        """
        return _run_store_io(self._read_io[LibraryRecheck, 2](budget, workers)).take(budget)

    def recheck_io(self, steps: UInt64 = UInt64.MAX, workers: Int = 1) -> IO[LibraryRecheck, StoreError]:
        """Defer `recheck` with an owned work allowance and pinned manifest.

        Args:
            steps: Maximum work steps for this action.
            workers: Parallel check workers.

        Returns:
            An IO with `recheck`'s result and typed errors. The action retains no caller budget or mutable session.
        """
        return self._read_io[LibraryRecheck, 2](Budget(steps), workers).map(_BudgetValue[LibraryRecheck]())

    def _recheck(self, mut budget: Budget, workers: Int = 1) raises StoreError -> LibraryRecheck:
        """Synchronous implementation; called only inside its owned IO action."""
        var profile = _st9_profile_of(self._catalog[].manifest.profile)
        try:
            var lib = self._load(profile, budget, workers)
            var rows = UInt64(lib.bank.watermark())
            var providers = lib.providers
            var exports = lib.exports
            return LibraryRecheck(self.current, rows, lib^.take_identities(), providers, exports)
        except e:
            raise _context(e, "rechecking the library: ")

    def _read_io[T: Movable & Deinitable, operation: Int](self, budget: Budget, workers: Int) -> IO[_BudgetResult[T], StoreError]:
        return IO[_BudgetResult[T], StoreError].blocking(
            _ReadLibrary[T, operation](self.copy(), budget, workers))

    def _load(self, profile: Int, mut budget: Budget, workers: Int) raises StoreError -> _St9Library:
        # The version loaded whole over its profile, every row checked (`_load_checked`).
        if profile == PROFILE_NONE:
            return _load_checked(self.path, self.current, _NoProfile(), budget, workers)
        return _load_checked(self.path, self.current, _FoundationProfile(profile), budget, workers)

    def change(self) -> LibraryChange:
        """Start a pending change sharing this version's catalog: nothing is written until `LibraryChange.publish`.

        Returns:
            An empty change whose base is `version()`.
        """
        return LibraryChange(self.copy())

    def resolve(self, names: List[String], mut budget: Budget) raises LibError -> List[TheoremIdentity]:
        """Name the statements of theorems, for a session's import: each name as `find` takes it.

        Args:
            names: Theorem names, canonical names or statement identities.
            budget: Charged.

        Returns:
            Each name's statement identity, in order.

        Raises:
            LibError: NO_MATCH for an unavailable name; LIMIT for exhausted work.
        """
        var out = List[TheoremIdentity]()
        for name in names:
            try:
                budget.charge(1)
            except error:
                var cause = LibError(error)
                cause.kind = LibErrorKind.LIMIT
                raise cause^

            var at = self._position(name)
            if at < 0:
                raise LibError(LibErrorKind.NO_MATCH, String("the library provides no statement ", name))
            out.append(TheoremIdentity(self._catalog[].manifest.statements[at].identity.bytes.copy()))
        return out^

    def declare(self, wanted: List[TheoremIdentity], mut w: DagWriter, base: ImportBase,
                mut budget: Budget) raises LibError -> ImportedLayer:
        """Declare the wanted statements' providers' closure and the class layer into a session's workspace.

        The declarations come from this version's partitions (section 2 only), each one's bytes checked against
        the identity the index lists; a `Proven` is declared as its `Axiom` stand-in. Declarations an earlier
        import of the session holds are not declared again.

        Args:
            wanted: Statement identities, from `resolve`.
            w: The workspace's writer.
            base: What the workspace holds.
            budget: Charged.

        Returns:
            The layer written; the session decides and checks it.

        Raises:
            LibError: LIMIT for exhausted work; KERNEL for a refused statement-only import, retaining the
                Store category and optional byte offset in its diagnostic.
        """
        var ids = List[Identity]()
        for t in wanted:
            ids.append(Identity(t.bytes.copy()))
        var imported = Dict[Identity, UInt32]()
        for item in base.imported.items():
            imported[Identity(item.key.bytes.copy())] = item.value
        var got: _St9Layer
        try:
            got = _st9_declare_into(self.path, self.current, ids, w, base.theory, imported, budget)
        except error:
            raise LibError(LibErrorKind.LIMIT if error.kind == StoreErrorKind.LIMIT else LibErrorKind.KERNEL,
                           String(error))
        var layer = ImportedLayer(TheoremIdentity(got.version.bytes.copy()), self.path.copy())
        for d in got.decls:
            layer.decls.append(d)
        for id in got.identities:
            layer.identities.append(TheoremIdentity(id.bytes.copy()))
        for item in got.standins.items():
            layer.standins[TheoremIdentity(item.key.bytes.copy())] = item.value
        for item in got.providers.items():
            layer.providers[TheoremIdentity(item.key.bytes.copy())] = item.value
        layer.segment = got.segment
        layer.whole_layer_in_order = got.whole_layer_in_order
        return layer^


struct LibraryChange(Movable):
    """A pending change to a library: articles and session theorems to add, proofs to replace, statements to
    withdraw.

    `publish` writes it as the version after its base, atomically: `CURRENT`
    changes only once the whole version is installed. A change holds either
    articles or exports, not both; withdrawals go with either. A change that
    adds a snapshot (`add_snapshot`) holds nothing else.
    """

    var library: Library
    """The base version, as opened."""
    var articles: List[String]
    """Each article to add, in order."""
    var sources: List[String]
    """Each article's axiom provenance, `PROVER|RELEASE|SESSION|THEORY` (`convert_dag --source`), or empty."""
    var exports: List[TheoremExport]
    """Each session theorem to add, in order."""
    var withdrawals: List[Identity]
    """The statements to withdraw."""
    var replaces: List[Identity]
    """The theorems whose proofs `replace` replaces, by statement identity."""
    var replaced_by: List[Int]
    """For each of `replaces`, the position in `exports` of the export that replaces its proof."""
    var published: Optional[Identity]
    """The version `publish` wrote; None while pending."""
    var snapshot: Optional[ArcPointer[_SnapshotBank]]
    """The snapshot `add_snapshot` transcribed and checked, ready to write; None when the change adds none."""
    var snapshot_rows: Optional[SnapshotRows]
    """That snapshot's rows, read again by `rebase`."""
    var snapshot_source: String
    """That snapshot's axiom provenance."""

    def __init__(out self, var library: Library):
        """An empty change over a version; `Library.change` makes one.

        Args:
            library: The base version.
        """
        self.library = library^
        self.articles = List[String]()
        self.sources = List[String]()
        self.exports = List[TheoremExport]()
        self.withdrawals = List[Identity]()
        self.replaces = List[Identity]()
        self.replaced_by = List[Int]()
        self.published = None
        self.snapshot = None
        self.snapshot_rows = None
        self.snapshot_source = String()

    def base(self) -> Identity:
        """The version the change extends.

        Returns:
            Its manifest hash.
        """
        return self.library.version()

    def _pending(self) raises StoreError:
        if self.published:
            raise StoreError(StoreErrorKind.LIBRARY, String("the change was published as ", self.published.value()))
        if self.snapshot:
            raise StoreError(StoreErrorKind.CONFLICT, "the change adds a snapshot, and a change that adds one holds "
                                                      + "nothing else")

    def _take(mut self) -> LibraryChange:
        # A synchronous adapter owns the operation until join, then restores the
        # returned state before exposing either success or a domain failure.
        # These adapters use delay with a fresh, uncanceled current-thread host:
        # no blocking-pool submission can discard the owned pending state.
        var owned = self.library.change()
        swap(self, owned)
        return owned^

    def _not_published(self) raises StoreError:
        if self.published:
            raise StoreError(StoreErrorKind.LIBRARY, String("the change was published as ", self.published.value()))

    def add_snapshot(mut self, snapshot: Snapshot, source: String, mut budget: Budget) raises StoreError:
        """Add every declaration of a sealed snapshot past the core and the library's profile, in commit order.

        The snapshot's rows are read through `judgment_shell.snapshot_rows`
        (an immutable view of its verified prefix) and transcribed now into a
        fresh bank over the base: each declaration rebuilt from its ST1.4
        bytes and every other row committed by its key, as a load commits a
        partition. The theory pass and the row checks then run over every
        row, so nothing of the snapshot is trusted; every later load
        (`snapshot`, `recheck`) checks every row again. `publish` writes the
        declarations as the version after the base; the same snapshot gives
        the same version. As in any library, each axiom and theorem is written
        under its statement's canonical name, and its own name becomes an
        alias: as it is when it is a theorem name (`valid_theorem_name`),
        else normalized (`normalized_theorem_name`), so that `find` and
        `Session.import_fact` over `snapshot` take it. Other declarations
        keep their names.

        Each own axiom's section-4 provenance is its dependency class in the
        snapshot (`PROFILE_AXIOM` for an axiom the snapshot's maker declared
        with `profile_axiom`, `UNCLASSIFIED` otherwise) and `source`. A label
        is not evidence, so a load does not restore the class: in a session
        over `snapshot`, the snapshot's axioms past the library's profile,
        Scalar's G1–G7 among them, are ordinary library axioms, not
        `PROFILE_AXIOM` (Definition E-1). Their statements, and every
        theorem's axioms, are unchanged; only the label differs.

        The work is charged to `budget` (G3). On any refusal the change, the
        library's files and `CURRENT` are unchanged, and so is `budget` (G9).

        Args:
            snapshot: A sealed snapshot over the library's profile (`none` for one built over the logic core, such
                as `scalar.build_scalar`'s), holding no library version's declarations.
            source: The provenance of its axioms past the profile; required when it has any.
            budget: Charged for the transcription and its checks.

        Raises:
            StoreError: `LIBRARY` once published, for a snapshot over another profile, one holding a library
                version's declarations (`Library.snapshot`), one with nothing past the profile, a base version that
                has declarations of its own, an axiom without `source`, or a row or declaration the encoding refuses;
                `CONFLICT` when the change already holds anything; `KERNEL` when the kernel refuses a row; `LIMIT`
                when `budget` runs out.
        """
        var result = _run_store_io(IO[LibraryChangeResult, StoreError].delay(
            self._take()._snapshot_job(snapshot, source, budget.remaining)))
        swap(self, result.change)
        budget.remaining = result.remaining
        _ = result.result.copy().raise_on_err()

    def add_snapshot_io(deinit self, snapshot: Snapshot, source: String,
                        steps: UInt64 = UInt64.MAX) -> IO[LibraryChangeResult, StoreError]:
        """Defer transcription, retaining the change and remaining allowance on failure.

        Args:
            snapshot: Its immutable row view is captured now; no mutable snapshot writer enters the IO.
            source: The axiom provenance.
            steps: Maximum work steps for transcription and checking.

        Returns:
            An IO returning the pending change, remaining steps, and its base version or StoreError.
        """
        return IO[LibraryChangeResult, StoreError].blocking(
            self^._snapshot_job(snapshot, source, steps))

    def _snapshot_job(deinit self, snapshot: Snapshot, source: String, steps: UInt64) -> _ChangeOperation[2]:
        # Only the immutable pinned rows cross the worker boundary, never the
        # snapshot's shared writer or its mutable seal bookkeeping.
        var rows: Optional[SnapshotRows] = None
        var error: Optional[StoreError] = None
        try:
            rows = Optional(snapshot_rows(snapshot))
        except e:
            error = Optional(StoreError(StoreErrorKind.KERNEL, String(e)))
        return _ChangeOperation[2](self^, rows^, source, Budget(steps), error^)

    def _add_snapshot_rows(mut self, var rows: SnapshotRows, source: String, mut budget: Budget) raises StoreError:
        """Implementation inside the owned change action."""
        self._not_published()
        if self.snapshot or len(self.articles) > 0 or len(self.exports) > 0 or len(self.withdrawals) > 0:
            raise StoreError(StoreErrorKind.CONFLICT, "a change that adds a snapshot holds nothing else")
        var built = self._transcribe(rows, source, budget)
        self.snapshot = Optional(ArcPointer(built^))
        self.snapshot_rows = Optional(rows^)
        self.snapshot_source = source

    def _transcribe(self, rows: SnapshotRows, source: String, mut budget: Budget) raises StoreError -> _SnapshotBank:
        # The checks of `add_snapshot`, then the transcription under a copy of the budget, charged only on success.
        var path = self.library.path
        var version = self.library.version()
        var profile = _st9_profile_of(self.library._catalog[].manifest.profile)
        if rows.profile != profile:
            raise StoreError(StoreErrorKind.LIBRARY, String("the snapshot was built over the ", _profile_name(rows.profile),
                                                            " profile; the library is over the ",
                                                            _profile_name(profile), " one"))
        if rows.imports:
            raise StoreError(StoreErrorKind.LIBRARY, "the snapshot holds a library version's declarations; add its "
                                                     + "session's theorems with `add`")
        if len(self.library._catalog[].manifest.decls) > 0:
            raise StoreError(StoreErrorKind.LIBRARY, "a snapshot is added to a version with no declarations of its own")
        var work = Budget(budget.remaining)
        var built: _SnapshotBank
        try:
            built = _SnapshotBank(rows, path, version, profile, source, work)
        except e:
            raise _context(e, "adding the snapshot: ")
        if len(built.provenance) > 0 and source.byte_length() == 0:
            raise StoreError(StoreErrorKind.LIBRARY, "the snapshot has axioms: give their source")
        budget.remaining = work.remaining
        return built^

    def add_article(mut self, path: String, source: String = "") raises StoreError:
        """Add an OpenTheory article: its declarations are converted over the base as `convert_dag --base` does.

        Args:
            path: The article file.
            source: Its axioms' provenance, `PROVER|RELEASE|SESSION|THEORY`; empty for none (an axiom without one
                is refused at publication).

        Raises:
            StoreError: `LIBRARY` once published, or when the change holds exports.
        """
        self._pending()
        if len(self.exports) > 0:
            raise StoreError(StoreErrorKind.LIBRARY, "a change adds articles or session theorems, not both")
        self.articles.append(path)
        self.sources.append(source)

    def _check_imports(self, export: TheoremExport) raises StoreError:
        for imp in export.imports:
            var id = _identity_of(imp.identity.bytes)
            if not self.library._catalog[].manifest.find_decl(id):
                raise StoreError(StoreErrorKind.MISSING_DEPENDENCY,
                                 String(export.name, " cites declaration ", id, ", which the base version does not hold;",
                                        " for a theorem imported from an article, add the article to the library first"))
            for w in self.library._catalog[].manifest.withdrawn:
                if w.declaration.identity == id:
                    raise StoreError(StoreErrorKind.MISSING_DEPENDENCY,
                                     String(export.name, " cites declaration ", id, ", which the base withdrew"))

    def _check_name(self, name: String, replacing: Optional[Identity] = None) raises StoreError:
        # An export's name, which becomes an alias: refused when the version already names another statement so
        # without an alias, by a provider's declaration name; `find` would then take the alias first. A name an
        # alias already binds is checked against its statement by the writer.
        if self.library._catalog[].manifest.find_name(name):
            return
        var at = self.library._position(name)
        if at >= 0 and replacing and self.library._catalog[].manifest.statements[at].identity == replacing.value():
            return  # the replaced theorem's own name
        if at >= 0:
            raise StoreError(StoreErrorKind.CONFLICT, String("the name ", name, " already names statement ",
                                                             self.library._catalog[].manifest.statements[at].identity,
                                                             " (a declaration's name) in this version"))

    def add(mut self, var export: TheoremExport) raises StoreError:
        """Add a session theorem (`Session.export`): its rows are replayed and checked at publication.

        Its name becomes an alias of its statement (section 4), so `find`
        takes it once the change is published. A name that already names
        another statement in the version refuses the publication with
        `CONFLICT`; the same name for the same statement is kept once. A
        name is dot-separated snake_case (`valid_theorem_name`); a canonical
        name `judgment.stmt.<sid>` is taken too, and adds no alias.

        A statement that the version, the profile or an earlier export of
        the change already provides is not declared again (Rule L1): the
        export's proof is checked but not kept as the statement's proof, and
        its name aliases the existing provider's statement. When that
        provider is an axiom, the name's dependencies are the axiom's.

        Args:
            export: The theorem with its proof over its imports.

        Raises:
            StoreError: `LIBRARY` once published, or when the change holds articles; `MISSING_DEPENDENCY` when it
                cites a declaration the base does not hold (by the declaration index); `LIBRARY` for
                a name that is not a theorem name.
        """
        self._pending()
        if len(self.articles) > 0:
            raise StoreError(StoreErrorKind.LIBRARY, "a change adds articles or session theorems, not both")
        _check_export_name(export.name)
        self._check_imports(export)
        self.exports.append(export^)

    def replace(mut self, name: String, var export: TheoremExport) raises StoreError:
        """Replace a theorem's proof by a session theorem's (I4b, Rule L1 as amended).

        The theorem keeps its statement, its declaration identity and its
        name; its new proof is replayed and checked at publication. The old
        proof's rows stay in their partition, but no longer count as
        citations, so a lemma only the old proof used can then be withdrawn.

        Args:
            name: The theorem: a statement identity or a name, as for `Library.find`.
            export: Its new proof, concluding the same statement.

        Raises:
            StoreError: `MISSING_DEPENDENCY` for no such statement, or a proof citing a declaration the base does
                not hold; `LIBRARY` once published, when the change holds articles, for a statement that is not a
                theorem or that the change already replaces or withdraws, or for a name that is not a theorem
                name. At publication, `LIBRARY` when the export
                proves another statement, or when its proof cites the theorem or a declaration that depends on it
                (Definition L-4).
        """
        self._pending()
        if len(self.articles) > 0:
            raise StoreError(StoreErrorKind.LIBRARY, "a change adds articles or session theorems, not both")
        var info = self.library.find(name)
        if not info:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("the library provides no statement ", name))
        if info.value().kind != "theorem":
            raise StoreError(StoreErrorKind.LIBRARY, String("replace ", name, ": only a theorem's proof is replaced, not ",
                                                            info.value().kind, "'s"))
        _check_export_name(export.name)
        var sid = info.value().sid
        if sid in self.replaces or sid in self.withdrawals:
            raise StoreError(StoreErrorKind.LIBRARY, String("replace ", name, ": the change already replaces or withdraws it"))
        self._check_imports(export)
        self.replaced_by.append(len(self.exports))
        self.exports.append(export^)
        self.replaces.append(sid)

    def _check_withdraw(self, sid: Identity, key: String) raises StoreError:
        var info = self.library.find(String(sid))
        if not info:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("the library provides no statement ", key))
        if info.value().kind == "profile":
            raise StoreError(StoreErrorKind.LIBRARY, String(key, " is the profile's: it is not withdrawn"))
        var citing = List[String]()
        for d in self.library.dependents(String(sid)):
            if d.sid not in self.withdrawals:
                citing.append(d.name)
        if len(citing) > 0:
            var names = String()
            for i in range(len(citing)):
                names += String(", " if i > 0 else "", citing[i])
            raise StoreError(StoreErrorKind.LIBRARY, String(key, " is cited by ", names, ": withdraw them first"))

    def withdraw(mut self, key: String) raises StoreError:
        """Withdraw a statement (Rule L1).

        Refused (`LIBRARY`) while any declaration of the version cites the
        statement's provider, by its record or by its current proof
        (section 7, Definition L-4; `Library.dependents`). A section-3 reuse
        count can be positive for a statement that can be withdrawn, since it
        also counts the rows of replaced proofs.

        Args:
            key: A statement identity or a name, as for `Library.find`.

        Raises:
            StoreError: `MISSING_DEPENDENCY` for no such statement; `LIBRARY` once published, for a profile
                statement, or while a declaration not withdrawn by this change cites it.
        """
        self._pending()
        var info = self.library.find(key)
        if not info:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("the library provides no statement ", key))
        var sid = info.value().sid
        if sid in self.withdrawals:
            return
        if sid in self.replaces:
            raise StoreError(StoreErrorKind.LIBRARY, String("withdraw ", key, ": the change replaces its proof"))
        self._check_withdraw(sid, key)
        self.withdrawals.append(sid)

    def publish(mut self) raises StoreError -> Identity:
        """Write the change as the version after its base and make it `CURRENT`, atomically.

        A change that adds a snapshot writes its transcribed, checked declarations as one detached addition.

        Returns:
            The new version's manifest hash.

        Raises:
            StoreError: `CONFLICT` when the base is no longer `CURRENT` (`rebase`, then publish again) or a
                session theorem's name names another statement or is a provider's declaration name, before
                anything is written; `LIBRARY` for a session theorem over another profile than the library's;
                `KERNEL`
                when an article is refused; `REPLAY` when a session theorem does not replay or a row of it is
                refused; `LIBRARY` for an empty change or once published; what the writer raises. On failure the
                base stays `CURRENT`.
        """
        var result = _run_store_io(IO[LibraryChangeResult, StoreError].delay(
            _ChangeOperation[0](self._take(), None, String(), Budget(UInt64.MAX), None)))
        swap(self, result.change)
        return result.result.copy().raise_on_err()

    def publish_io(deinit self) -> IO[LibraryChangeResult, StoreError]:
        """Defer publication, transferring ownership of this pending change.

        Returns:
            An IO returning the change and its publication result, including on conflict or refusal.
            Inspect `result` before reusing `change`. Canceling an unopened action drops its pending change;
            running blocking publication cannot be interrupted midway or rolled back by cancellation.
        """
        return IO[LibraryChangeResult, StoreError].blocking(
            _ChangeOperation[0](self^, None, String(), Budget(UInt64.MAX), None))

    def _publish(mut self) raises StoreError -> Identity:
        """Implementation inside the owned change action."""
        self._not_published()
        if self.snapshot:
            var current = _publish_snapshot(self.library.path, self.snapshot.value()[],
                                            _st9_base_aliases(self.library._catalog[].manifest))
            self.published = Optional(current)
            return current
        if len(self.articles) == 0 and len(self.exports) == 0 and len(self.withdrawals) == 0:
            raise StoreError(StoreErrorKind.LIBRARY, "an empty change")
        var path = self.library.path
        var version = self.library.version()
        var profile = _st9_profile_of(self.library._catalog[].manifest.profile)
        for i in range(len(self.exports)):
            ref x = self.exports[i]
            if x.profile != profile:
                raise StoreError(StoreErrorKind.LIBRARY, String(x.name, " was proved over the ", _profile_name(x.profile),
                                                                " profile; the library is over the ",
                                                                _profile_name(profile), " one"))
            if not _canonical_sid(x.name):
                var replacing = Optional[Identity](None)
                for k in range(len(self.replaced_by)):
                    if self.replaced_by[k] == i:
                        replacing = Optional(self.replaces[k])
                self._check_name(x.name, replacing)
        var current: Identity
        if len(self.articles) > 0:
            var request = _ConversionRequest()
            request.out = path
            request.base = path
            request.base_version = Optional(version)
            request.profile = profile
            request.name = (self.library._catalog[].manifest.partitions[0].name if len(self.library._catalog[].manifest.partitions) > 0
                            else String(_LIBRARY_NAME))
            request.sources = self.sources.copy()
            request.withdraw = self.withdrawals.copy()
            request.articles = self.articles.copy()
            current = _convert_into_run(request^)
        else:
            var pairs = List[Tuple[Int, Identity]]()
            for k in range(len(self.replaces)):
                pairs.append((self.replaced_by[k], self.replaces[k]))
            current = _publish_change(path, version, profile, self.exports, pairs, self.withdrawals,
                                      _st9_base_aliases(self.library._catalog[].manifest))
        self.published = Optional(current)
        return current

    def rebase(mut self) raises StoreError:
        """Move the pending change onto the library's `CURRENT` version, checking it again there.

        After a `CONFLICT`, the change's articles, theorems and withdrawals
        are the same; its base becomes the current version, and each
        withdrawal and each theorem's imports are checked against it. A
        snapshot is transcribed and checked again over the new base, which
        must have no declarations of its own.

        Raises:
            StoreError: `LIBRARY` once published; what `Library.open`, `withdraw` and `add` raise against the new
                base. On failure the change keeps its old base.
        """
        var result = _run_store_io(IO[LibraryChangeResult, StoreError].delay(
            _ChangeOperation[1](self._take(), None, String(), Budget(UInt64.MAX), None)))
        swap(self, result.change)
        _ = result.result.copy().raise_on_err()

    def rebase_io(deinit self) -> IO[LibraryChangeResult, StoreError]:
        """Defer rebasing while retaining the pending change on domain failure.

        Returns:
            An IO returning the updated change and its base version, or the unchanged change and a StoreError.
        """
        return IO[LibraryChangeResult, StoreError].blocking(
            _ChangeOperation[1](self^, None, String(), Budget(UInt64.MAX), None))

    def _rebase(mut self) raises StoreError:
        """Implementation inside the owned change action."""
        self._not_published()
        var library = Library._open(self.library.path)
        var moved = library.change()
        if self.snapshot:
            # The snapshot is transcribed again over the new base, which must still have no declarations.
            var unbounded = Budget(UInt64.MAX)
            var built = moved._transcribe(self.snapshot_rows.value(), self.snapshot_source, unbounded)
            self.snapshot = Optional(ArcPointer(built^))
            self.library = library^
            return
        for sid in self.withdrawals:
            moved._check_withdraw(sid, String(sid))
            moved.withdrawals.append(sid)
        for sid in self.replaces:
            var info = moved.library.find(String(sid))
            if not info or info.value().kind != "theorem":
                raise StoreError(StoreErrorKind.LIBRARY, String("replace ", sid, ": not a theorem of the current version"))
        for i in range(len(self.exports)):
            moved._check_imports(self.exports[i])
        self.library = library^


@fieldwise_init
struct _OpenLibrary(OnceThunk):
    var path: String
    var version: Optional[Identity]
    var profile: Optional[String]
    comptime Out = Library
    comptime Error = StoreError

    def call_once(deinit self) raises StoreError -> Library:
        if self.profile:
            return Library._create(self.path, self.profile.value())
        return Library._open(self.path, self.version)


@fieldwise_init
struct _IsCurrent(OnceThunk):
    var path: String
    var version: Identity
    comptime Out = Bool
    comptime Error = StoreError

    def call_once(deinit self) raises StoreError -> Bool:
        var current = _current(self.path)
        return Bool(current) and current.value() == self.version


@fieldwise_init
struct _ReadLibrary[T: Movable & Deinitable, operation: Int](OnceThunk):
    var library: Library
    var budget: Budget
    var workers: Int
    comptime Out = _BudgetResult[Self.T]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var library = self.library^
        var budget = self.budget
        try:
            var value: Self.T
            comptime if Self.operation == 0:
                comptime assert Self.T == Snapshot
                value = rebind_var[Self.T](library._snapshot(budget, self.workers))
            elif Self.operation == 1:
                comptime assert Self.T == Snapshot
                value = rebind_var[Self.T](library._profile_snapshot(budget))
            else:
                comptime assert Self.T == LibraryRecheck
                value = rebind_var[Self.T](library._recheck(budget, self.workers))
            return Self.Out(Ok(value^), budget.remaining)
        except e:
            return Self.Out(Err(e^), budget.remaining)


@fieldwise_init
struct LibraryChangeResult(Movable):
    """A completed change operation, retaining its pending state even after a domain failure.

    On a returned value `completed`, use `completed.result.copy().raise_on_err()`
    to obtain the version or raise the original StoreError while retaining `completed.change`.
    The synchronous adapters restore `change` and the work allowance before raising.
    """
    var change: LibraryChange
    """The pending or published change, available for inspection or retry after a conflict."""
    var result: Result[Identity, StoreError]
    """The published version, rebased version, or snapshot's base; otherwise the exact refusal."""
    var remaining: UInt64
    """The operation's unspent work allowance."""

    def into_change(deinit self) -> LibraryChange:
        """Recover ownership of the pending or published change.

        Inspect `result` and `remaining` first; this discards the operation's
        result without raising it. The returned change can enter another IO action.

        Returns:
            The change retained by the completed operation, without copying it.
        """
        return self.change^


@fieldwise_init
struct _ChangeOperation[operation: Int](OnceThunk):
    var change: LibraryChange
    var snapshot: Optional[SnapshotRows]
    var source: String
    var budget: Budget
    var preparation_error: Optional[StoreError]
    comptime Out = LibraryChangeResult
    comptime Error = Never

    def call_once(deinit self) -> LibraryChangeResult:
        var change = self.change^
        var budget = self.budget
        var result: Result[Identity, StoreError]
        try:
            if self.preparation_error:
                raise self.preparation_error.value().copy()
            comptime if Self.operation == 0:
                result = Ok(change._publish())
            elif Self.operation == 1:
                change._rebase()
                result = Ok(change.library.version())
            else:
                change._add_snapshot_rows(self.snapshot.take(), self.source, budget)
                result = Ok(change.library.version())
        except e:
            result = Err(e^)
        return LibraryChangeResult(change^, result^, budget.remaining)
