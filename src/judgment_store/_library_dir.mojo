"""A proof library's directory: publication, snapshots, collection and unlocking.

Partition bytes are opaque here; the manifest is decoded with reader checks
1 and 2 of ST7.3 before anything is written or opened. Every file is named
by the SHA-256 of its bytes and is immutable once renamed into place; only
`CURRENT` is replaced, atomically. Writers and the collector hold `LOCK`,
created with `O_CREAT | O_EXCL`; readers take no lock and read `CURRENT`
once. Names inside the library are never followed through a symbolic link.
"""
from ._load_read import _read_partition_descriptor
from ._load_selection import LibrarySelection, _resolve_selection
from std.collections import Dict
from std.ffi import c_int, external_call
from termbank import Budget
from .container import _charge
from .errors import StoreError, StoreErrorKind
from ._identity_types import Identity
from ._library_files import _FileId, _Staged, _Status, _close, _create_exclusive, _file_hash, _file_id_at
from ._library_files import _list_directory, _now, _open_regular_at, _open_root, _open_subdirectory, _parse_hash
from ._library_files import _process_id, _random_token, _read_descriptor, _read_file_at, _rename_at, _set_mtime_at, _status_at
from ._library_files import _status_of, _sync, _unlink_at, _write_temporary
from ._manifest import _Manifest, _ManifestPartition, _decode_manifest

comptime _MAX_FILE_BYTES = 67108864
"""The largest manifest or partition file, 64 MiB: the container's default limit."""
comptime _GRACE_SECONDS: Int64 = 3600
"""The collector's grace period: one hour."""
comptime _MAX_DIRECTORY_ENTRIES = 1048576
"""The most entries the collector lists in one directory."""


struct _Faults(Movable):
    """Test-only fault injection for publication: fail, or crash, at one numbered site.

    Publication passes numbered sites in a fixed order: after creating
    `LOCK`; after reading the base; for each file written, after its
    temporary is flushed, after its rename, and after its directory is
    flushed; before the second read of `CURRENT`; after it; after
    `CURRENT.tmp` is flushed; after its rename; and after the library
    directory is flushed. A failure at a site runs the normal cleanup; a
    crash leaves every file as a killed process would (descriptors are still
    closed). An interference replaces `CURRENT` at its site, as a writer that
    ignored the lock would; a steal replaces `LOCK`, as `unlock` followed by
    a second writer would.
    """

    var at: Int
    """The site to fail at, from 1, or 0 for none."""
    var crash: Bool
    """Whether the failure skips cleanup, as a crash would."""
    var hits: Int
    """The sites passed so far."""
    var interfere_at: Int
    """The site at which `CURRENT` is replaced, or 0 for none."""
    var interfere_with: Optional[Identity]
    """The manifest hash written to `CURRENT` there."""
    var steal_at: Int
    """The site at which `LOCK` is removed and recreated with other contents, as `unlock` and a second writer would, or 0."""
    var kind: StoreErrorKind
    """The injected error kind; ordinary publication supplies no fault."""

    def __init__(out self, at: Int = 0, crash: Bool = False, interfere_at: Int = 0, interfere_with: Optional[Identity] = None, steal_at: Int = 0, kind: StoreErrorKind = StoreErrorKind.IO):
        """Configure one fault, one interference, a stolen lock, any combination, or none.

        Args:
            at: The site to fail at, or 0.
            crash: Whether that failure skips cleanup.
            interfere_at: The site at which to replace `CURRENT`, or 0.
            interfere_with: The hash to write there.
            steal_at: The site at which `LOCK` is replaced, or 0.
            kind: Error kind to inject at the configured failure site.
        """
        self.at = at
        self.crash = crash
        self.hits = 0
        self.interfere_at = interfere_at
        self.interfere_with = interfere_with
        self.steal_at = steal_at
        self.kind = kind

    def hit(mut self, root: c_int) raises StoreError:
        """Pass the next site, failing or interfering if it is the configured one.

        Args:
            root: The library directory.

        Raises:
            StoreError: `IO` "injected fault" at the configured site.
        """
        self.hits += 1
        if self.hits == self.interfere_at and self.interfere_with:
            var staged = _Staged()
            _write_temporary(root, "CURRENT.tmp", _current_bytes(self.interfere_with.value()), staged)
            _rename_at(root, "CURRENT.tmp", "CURRENT")
        if self.hits == self.steal_at:
            _ = _unlink_at(root, "LOCK")
            var other = List[UInt8]()
            other.extend(String("pid 0\nstart 0\ntoken another writer\n").as_bytes())
            _ = _create_exclusive(root, "LOCK", other)
        if self.hits == self.at: raise StoreError(self.kind, String("injected fault at publication site ", self.at))


struct _PublicationOutcome(Movable):
    """Observe successful CURRENT replacement even if later cleanup refuses."""
    var replaced: Bool

    def __init__(out self):
        self.replaced = False


@fieldwise_init
struct _Published(ImplicitlyCopyable):
    """What a publication did."""

    var manifest: Identity
    """The new `CURRENT`: the manifest's file hash."""
    var written: Int
    """Files written by this call, the manifest included."""
    var reused: Int
    """Given files whose names already existed, so were not written again."""
    var sites: Int
    """The fault-injection sites passed."""


def _current_bytes(id: Identity) -> List[UInt8]:
    var text = String(id, "\n")
    var bytes = List[UInt8](capacity=65)
    bytes.extend(text.as_bytes())
    return bytes^


def _read_current(root: c_int) raises StoreError -> Optional[Identity]:
    """Read `CURRENT`: exactly 64 lowercase hexadecimal digits and one newline.

    Args:
        root: The library directory.

    Returns:
        The current manifest's hash, or None when there is no `CURRENT`.

    Raises:
        StoreError: `FORMAT` for a link, a non-regular file or any other content; `IO` when reading fails.
    """
    var opened = _open_regular_at(root, "CURRENT")
    if not opened: return None
    var fd = opened.value()
    var data: List[UInt8]
    try:
        if _status_of(fd, "CURRENT").size != 65: raise StoreError(StoreErrorKind.FORMAT, "CURRENT must have exactly 65 bytes")
        data = _read_descriptor(fd, "CURRENT", 65)
    except error:
        _ = external_call["close", c_int](fd)
        raise error^
    _close(fd, "CURRENT")
    if data[64] != 10: raise StoreError(StoreErrorKind.FORMAT, "CURRENT must end in one newline", 64)
    var parsed = _parse_hash(Span(data)[:64])
    if not parsed: raise StoreError(StoreErrorKind.FORMAT, "CURRENT must hold 64 lowercase hexadecimal digits", 0)
    return parsed


def _same(a: Optional[Identity], b: Optional[Identity]) -> Bool:
    if not a or not b: return not a and not b
    return a.value() == b.value()


struct _Directories(Movable):
    """The descriptors one operation holds; -1 when closed."""

    var root: c_int
    var manifests: c_int
    var parts: c_int

    def __init__(out self):
        self.root = -1
        self.manifests = -1
        self.parts = -1

    def close_all(mut self):
        # Each close is attempted once; a descriptor is released even when close reports an error.
        if self.parts >= 0: _ = external_call["close", c_int](self.parts)
        if self.manifests >= 0: _ = external_call["close", c_int](self.manifests)
        if self.root >= 0: _ = external_call["close", c_int](self.root)
        self.parts = -1
        self.manifests = -1
        self.root = -1


struct _Holding(Movable):
    """What a writer or collector must undo on failure: its `LOCK` and its current temporary."""

    var lock: Optional[_FileId]
    """The `LOCK` this operation created, while it still holds it."""
    var lock_text: List[UInt8]
    """Its contents, which include a random token: inode numbers are reused at once."""
    var temporary_directory: c_int
    """The directory of the temporary that exists, or -1."""
    var temporary: String
    """Its basename."""

    def __init__(out self):
        self.lock = None
        self.lock_text = List[UInt8]()
        self.temporary_directory = -1
        self.temporary = String()

    def release(mut self, root: c_int):
        # Remove the temporary, then LOCK if it is still this operation's. Best effort:
        # the primary error is the one reported.
        if self.temporary_directory >= 0:
            try:
                _ = _unlink_at(self.temporary_directory, self.temporary)
            except:
                pass
            self.temporary_directory = -1
        if self.lock:
            try:
                _unlock_if_ours(root, self)
            except:
                pass
            self.lock = None


def _is_ours(root: c_int, holding: _Holding) raises StoreError -> Bool:
    # LOCK is still the file this operation created: the same device and inode
    # and the same contents, whose random token tells a successor's LOCK apart
    # even when the file system reuses the inode number.
    if not holding.lock: return False
    var current = _file_id_at(root, "LOCK")
    if not current or not (current.value() == holding.lock.value()): return False
    var text = _read_file_at(root, "LOCK", 4096)
    if not text: return False
    var bytes = text.value().copy()
    if len(bytes) != len(holding.lock_text): return False
    for i in range(len(bytes)):
        if bytes[i] != holding.lock_text[i]: return False
    return True


def _unlock_if_ours(root: c_int, holding: _Holding) raises StoreError:
    # Remove LOCK only when it is still this operation's: after an explicit
    # unlock another writer's LOCK may stand in its place. The check and the
    # removal are not atomic; ST7.2 makes unlocking a live holder unsafe.
    if _is_ours(root, holding):
        if _unlink_at(root, "LOCK"): _sync(root, "library directory")


def _take_lock(root: c_int, mut holding: _Holding) raises StoreError:
    var text = String("pid ", _process_id(), "\nstart ", _now(), "\ntoken ", _random_token(), "\n")
    var bytes = List[UInt8]()
    bytes.extend(text.as_bytes())
    var id = _create_exclusive(root, "LOCK", bytes)
    if not id: raise StoreError(StoreErrorKind.LOCKED, "the library is locked by another writer or collector")
    holding.lock = id
    holding.lock_text = bytes^


def _hold_lock(root: c_int, holding: _Holding) raises StoreError:
    if not _is_ours(root, holding): raise StoreError(StoreErrorKind.CONFLICT, "this writer's LOCK was removed")


def _same_bytes(directory: c_int, name: String, data: Span[UInt8, _], mut budget: Budget) raises StoreError:
    # SG2: an existing file of the right name is compared byte for byte.
    _charge(budget, len(data), 0)
    var existing: Optional[List[UInt8]]
    try:
        existing = _read_file_at(directory, name, len(data) + 1)
    except error:
        if error.kind == StoreErrorKind.LIMIT: raise StoreError(StoreErrorKind.DIGEST, String("existing library file ", name, " does not hash to its name"))
        raise error^
    if not existing: raise StoreError(StoreErrorKind.IO, String("library file ", name, " vanished during publication"))
    var bytes = existing.value().copy()
    if len(bytes) != len(data): raise StoreError(StoreErrorKind.DIGEST, String("existing library file ", name, " does not hash to its name"))
    for i in range(len(data)):
        if bytes[i] != data[i]: raise StoreError(StoreErrorKind.DIGEST, String("existing library file ", name, " does not hash to its name"), i)


def _install(directory: c_int, root: c_int, id: Identity, suffix: String, data: Span[UInt8, _], mut holding: _Holding, mut faults: _Faults, mut budget: Budget) raises StoreError -> Bool:
    """Install one immutable file by temporary, flush, rename and directory flush (ST7.2 step 3).

    Returns:
        True when the file was written; False when its name existed already,
        in which case its bytes are compared and its modification time is set
        to the present, so the collector's grace period runs from this use.
    """
    var target = String(id, suffix)
    var status = _status_at(directory, target)
    if status:
        if not status.value().regular: raise StoreError(StoreErrorKind.FORMAT, String("library file ", target, " is not a regular file"))
        _same_bytes(directory, target, data, budget)
        _set_mtime_at(directory, target, None)
        return False
    _charge(budget, len(data), 0)
    var temporary = String(".", id, ".tmp")
    holding.temporary_directory = directory
    holding.temporary = temporary
    var staged = _Staged()
    try:
        _write_temporary(directory, temporary, data, staged)
    except error:
        if not staged.temporary: holding.temporary_directory = -1
        raise error^
    faults.hit(root)
    _rename_at(directory, temporary, target)
    holding.temporary_directory = -1
    faults.hit(root)
    _sync(directory, "directory")
    faults.hit(root)
    return True


def _begin_publication(path: String, base: Optional[Identity], mut dirs: _Directories,
                       mut holding: _Holding, mut faults: _Faults) raises StoreError:
    """ST7.2 steps 1–2, shared by buffered and streaming writers."""
    # Step 1: LOCK.
    dirs.root = _open_root(path, True)
    _take_lock(dirs.root, holding)
    faults.hit(dirs.root)
    # Step 2: the base.
    var current = _read_current(dirs.root)
    if not _same(current, base): raise StoreError(StoreErrorKind.CONFLICT, "CURRENT differs from the base version")
    faults.hit(dirs.root)
    # Step 3: partitions, then the manifest. Subdirectories are created on first use.
    var parts_opened = _open_subdirectory(dirs.root, "parts", True)
    dirs.parts = parts_opened.value()
    var manifests_opened = _open_subdirectory(dirs.root, "manifests", True)
    dirs.manifests = manifests_opened.value()
    _sync(dirs.root, "library directory")


def _require_partition(directory: c_int, p: _ManifestPartition, mut budget: Budget) raises StoreError:
    """An inherited partition must still have its named bytes (SG2)."""
    # A partition of an earlier version, not given again: it must be present.
    var name = String(p.file, ".jlp")
    var status = _status_at(directory, name)
    if not status: raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("partition ", p.file, " is neither given nor present"))
    if not status.value().regular or status.value().size != UInt64(p.length): raise StoreError(StoreErrorKind.DIGEST, String("partition ", p.file, " present with other content"))
    _charge(budget, p.length, 0)
    var present = _read_file_at(directory, name, p.length)
    if not present or not (_file_hash(present.value()) == p.file): raise StoreError(StoreErrorKind.DIGEST, String("partition ", p.file, " present with other content"))


def _finish_publication(manifest: List[UInt8], manifest_id: Identity, base: Optional[Identity],
                        mut budget: Budget, mut dirs: _Directories, mut holding: _Holding,
                        mut faults: _Faults, mut outcome: _PublicationOutcome,
                        var written: Int, var reused: Int) raises StoreError -> _Published:
    """Install the validated manifest and commit CURRENT once (ST7.2 steps 3–6)."""
    if _install(dirs.manifests, dirs.root, manifest_id, ".jlm", manifest, holding, faults, budget): written += 1
    else: reused += 1
    # Step 4: CURRENT is still the base and LOCK still ours.
    faults.hit(dirs.root)
    var again = _read_current(dirs.root)
    if not _same(again, base): raise StoreError(StoreErrorKind.CONFLICT, "CURRENT changed during publication")
    _hold_lock(dirs.root, holding)
    faults.hit(dirs.root)
    # Step 5: replace CURRENT.
    holding.temporary_directory = dirs.root
    holding.temporary = String("CURRENT.tmp")
    var staged = _Staged()
    try:
        _write_temporary(dirs.root, "CURRENT.tmp", _current_bytes(manifest_id), staged)
    except error:
        if not staged.temporary: holding.temporary_directory = -1
        raise error^
    faults.hit(dirs.root)
    _rename_at(dirs.root, "CURRENT.tmp", "CURRENT")
    outcome.replaced = True
    holding.temporary_directory = -1
    # The new version is current. A later failure says so, since a retry from
    # the same base would only meet CONFLICT.
    try:
        faults.hit(dirs.root)
        # The collector's grace period for the base runs from now, when it stopped
        # being current, not from step 3.
        _set_mtime_at(dirs.manifests, String(manifest_id, ".jlm"), None)
        _sync(dirs.root, "library directory")
        faults.hit(dirs.root)
        # Step 6: LOCK.
        _unlock_if_ours(dirs.root, holding)
        holding.lock = None
    except error:
        raise StoreError(error.kind, String("version ", manifest_id, " is current, but ", error.message), error.offset)
    return _Published(manifest_id, written, reused, faults.hits)


def _publish_steps(path: String, partitions: List[List[UInt8]], manifest: List[UInt8], base: Optional[Identity], mut budget: Budget, mut dirs: _Directories, mut holding: _Holding, mut faults: _Faults, mut outcome: _PublicationOutcome) raises StoreError -> _Published:
    # Before touching the library: the manifest passes checks 1 and 2, names
    # every given partition, and records `base` as its parent.
    var m = _decode_manifest(manifest, budget)
    if not _same(m.parent, base): raise StoreError(StoreErrorKind.FORMAT, "the manifest's parent differs from the base version")
    var hashes = List[Identity](capacity=len(partitions))
    var given = Dict[Identity, Int]()
    for i in range(len(partitions)):
        _charge(budget, len(partitions[i]), 0)
        var id = _file_hash(partitions[i])
        # Two sub-partitions of a chain can have the same bytes (ST9.1): one file, named at both positions.
        var first = given.get(id)
        if first:
            if partitions[first.value()] != partitions[i]: raise StoreError(StoreErrorKind.DIGEST, "two given partitions have one file hash and other content")
            continue
        given[id] = i
        hashes.append(id)
    var named = Dict[Identity, Bool]()
    for p in m.partitions:
        named[p.file] = True
        var index = given.get(p.file)
        if index and len(partitions[index.value()]) != p.length: raise StoreError(StoreErrorKind.FORMAT, "a partition's length differs from the manifest's")
    for id in hashes:
        if id not in named: raise StoreError(StoreErrorKind.FORMAT, "a given partition is not named by the manifest")
    var manifest_id = _file_hash(manifest)

    _begin_publication(path, base, dirs, holding, faults)
    var written = 0
    var reused = 0
    for p in m.partitions:
        var index = given.get(p.file)
        if index:
            if _install(dirs.parts, dirs.root, p.file, ".jlp", partitions[index.value()], holding, faults, budget): written += 1
            else: reused += 1
        else:
            _require_partition(dirs.parts, p, budget)
    return _finish_publication(manifest, manifest_id, base, budget, dirs, holding, faults, outcome, written, reused)


struct _Publication(Movable):
    """A publication whose partitions are given one at a time (ST7.2, as `_publish`), so that a writer holds one
    partition's bytes at a time.

    `begin` takes `LOCK` and checks that `CURRENT` is the base (steps 1 and
    2); `install` writes one partition as step 3 does; `finish` checks the
    manifest as `_publish` does before step 1 (checks 1 and 2, its parent,
    every installed partition named with its length, every other named one
    present with its bytes), installs it, and runs steps 4 to 6. `abort`
    releases `LOCK` and the temporary after a failure. `CURRENT` changes only
    in `finish`: a failure before leaves the base current, and partitions
    already installed are unreferenced files the collector removes.
    """

    var dirs: _Directories
    var holding: _Holding
    var faults: _Faults
    var outcome: _PublicationOutcome
    var base: Optional[Identity]
    var given: Dict[Identity, Int]
    """Each partition installed, by file hash, with its length."""
    var written: Int
    var reused: Int

    def __init__(out self, path: String, base: Optional[Identity], var faults: _Faults = _Faults()) raises StoreError:
        """Steps 1 and 2: take `LOCK` and check that `CURRENT` is `base`; open the subdirectories.

        Args:
            path: The library directory, created (one level) if absent.
            base: The version the publication extends, which must be `CURRENT`.
            faults: Optional test-only injection at the shared publication sites.

        Raises:
            StoreError: `LOCKED`, `CONFLICT`, or `IO`; `LOCK` is released on failure.
        """
        self.dirs = _Directories()
        self.holding = _Holding()
        self.faults = faults^
        self.outcome = _PublicationOutcome()
        self.base = base
        self.given = Dict[Identity, Int]()
        self.written = 0
        self.reused = 0
        try:
            _begin_publication(path, base, self.dirs, self.holding, self.faults)
        except error:
            self.abort()
            raise error^

    def install(mut self, data: Span[UInt8, _], mut budget: Budget) raises StoreError -> Identity:
        """Step 3 for one partition: write it under its file hash (or compare an existing file); returns the hash.

        Raises:
            StoreError: What `_install` raises. A partition given again, the same bytes as an earlier one of the
                chain (ST9.1), is compared with the installed file and counted as reused.
        """
        _charge(budget, len(data), 0)
        var id = _file_hash(data)
        if _install(self.dirs.parts, self.dirs.root, id, ".jlp", data, self.holding, self.faults, budget): self.written += 1
        else: self.reused += 1
        self.given[id] = len(data)
        return id

    def finish(mut self, manifest: List[UInt8], mut budget: Budget) raises StoreError -> _Published:
        """Check the manifest, install it, and make it `CURRENT` (steps 3 to 6); `LOCK` is released.

        Raises:
            StoreError: As `_publish`; on a failure before `CURRENT` is replaced the base stays current.
        """
        var m = _decode_manifest(manifest, budget)
        if not _same(m.parent, self.base): raise StoreError(StoreErrorKind.FORMAT, "the manifest's parent differs from the base version")
        var named = Dict[Identity, Bool]()
        for p in m.partitions:
            named[p.file] = True
            var length = self.given.get(p.file)
            if length:
                if length.value() != p.length: raise StoreError(StoreErrorKind.FORMAT, "a partition's length differs from the manifest's")
                continue
            _require_partition(self.dirs.parts, p, budget)
        for item in self.given.items():
            if item.key not in named: raise StoreError(StoreErrorKind.FORMAT, "a given partition is not named by the manifest")
        var manifest_id = _file_hash(manifest)
        var result = _finish_publication(manifest, manifest_id, self.base, budget, self.dirs, self.holding,
                                         self.faults, self.outcome, self.written, self.reused)
        self.dirs.close_all()
        return result

    def abort(mut self):
        """After a failure: remove the temporary and `LOCK` if still this publication's, and close the directories."""
        if not self.faults.crash or self.faults.hits != self.faults.at:
            self.holding.release(self.dirs.root)
        self.dirs.close_all()


def _publish_observed(path: String, partitions: List[List[UInt8]], manifest: List[UInt8], base: Optional[Identity], mut budget: Budget, mut faults: _Faults, mut outcome: _PublicationOutcome) raises StoreError -> _Published:
    """Publish with test-only fault injection; `_publish` without faults is the operation.

    Args:
        path: The library directory, created (one level) if absent.
        partitions: The new partition files' bytes, in any order.
        manifest: The new manifest's bytes.
        base: The version the manifest extends, which must be `CURRENT` and the manifest's parent.
        budget: Charged for the manifest's checks, hashing and comparing.
        faults: The fault to inject; see `_Faults`.
        outcome: Set immediately after this invocation replaces CURRENT.

    Returns:
        The new version and what was written.

    Raises:
        StoreError: As `_publish`; an injected fault is `IO`.
    """
    outcome.replaced = False
    var dirs = _Directories()
    var holding = _Holding()
    var result: _Published
    try:
        result = _publish_steps(path, partitions, manifest, base, budget, dirs, holding, faults, outcome)
    except error:
        if not faults.crash or faults.hits != faults.at: holding.release(dirs.root)
        dirs.close_all()
        raise error^
    dirs.close_all()
    return result


def _publish_faults(path: String, partitions: List[List[UInt8]], manifest: List[UInt8], base: Optional[Identity], mut budget: Budget, mut faults: _Faults) raises StoreError -> _Published:
    """Preserve the existing fault entry while observing no result on refusal."""
    var outcome = _PublicationOutcome()
    return _publish_observed(path, partitions, manifest, base, budget, faults, outcome)


def _publish(path: String, partitions: List[List[UInt8]], manifest: List[UInt8], base: Optional[Identity], mut budget: Budget) raises StoreError -> _Published:
    """Publish a new version of a library by the steps of ST7.2.

    1. Create `LOCK` with `O_CREAT | O_EXCL`, holding the writer's process id
       and start time; if it exists, refuse (`LOCKED`).
    2. Read `CURRENT`; refuse (`CONFLICT`) unless it is `base`.
    3. Write each given partition and then the manifest to `.<hash>.tmp` in
       its directory, flush it, rename it to `<hash>.jlp` or `<hash>.jlm`,
       and flush the directory. A name that exists already is not written
       again: its bytes are compared with the given ones and its modification
       time is set to the present.
    4. Read `CURRENT` again and refuse (`CONFLICT`) if it changed or if
       `LOCK` is no longer this writer's (same inode and contents, which hold
       a random token).
    5. Write `CURRENT.tmp`, flush it, rename it over `CURRENT`, set the
       manifest's modification time to the present, flush the library
       directory.
    6. Remove `LOCK` and flush the library directory.

    Before step 1 the manifest passes ST7.3 checks 1 and 2, its parent is
    `base`, and it names every given partition with its length; a partition
    it names that is not given must already be present in `parts/`. A
    failure before the rename of step 5 removes this writer's temporary and
    `LOCK` and leaves `CURRENT` unchanged; files renamed into place earlier
    are unreferenced. A failure after that rename leaves the new version
    current, and its message names that version. A lock that is not this
    writer's is not removed.

    Args:
        path: The library directory, created (one level) if absent.
        partitions: The new partition files' bytes, in any order.
        manifest: The new manifest's bytes.
        base: The version the manifest extends: the expected `CURRENT`, or None for a new library.
        budget: Charged for the manifest's checks, hashing and comparing.

    Returns:
        The new version and what was written.

    Raises:
        StoreError: `LOCKED` for another holder of `LOCK`; `CONFLICT` for a changed `CURRENT` or a removed `LOCK`; `FORMAT` for a malformed manifest or `CURRENT`, or inconsistent arguments; `DIGEST` for an existing file with other content; `MISSING_DEPENDENCY` for a named partition that is absent; `IO` or `LIMIT` otherwise.
    """
    var faults = _Faults()
    return _publish_faults(path, partitions, manifest, base, budget, faults)


struct _Snapshot(Movable):
    """One version of a library: its checked manifest and open descriptors of the partitions to load.

    The descriptors keep the files readable even if a collector later
    removes their names. `close` or the destructor closes them.
    """

    var manifest_hash: Identity
    """The version: the manifest's file hash read from `CURRENT`."""
    var manifest: _Manifest
    """The manifest, after checks 1 and 2."""
    var fds: List[c_int]
    """One descriptor per partition position, or -1 for one not selected."""
    var positions: Optional[List[Int]]
    """None for a complete snapshot; otherwise its increasing selected positions."""

    def __init__(out self, manifest_hash: Identity, var manifest: _Manifest, var fds: List[c_int],
                 var positions: Optional[List[Int]] = None):
        """Take ownership of a checked manifest and its partitions' descriptors.

        Args:
            manifest_hash: The version.
            manifest: The checked manifest.
            fds: The descriptors, -1 where not selected.
            positions: Ordered selected manifest positions, or None for all.
        """
        self.manifest_hash = manifest_hash
        self.manifest = manifest^
        self.fds = fds^
        self.positions = positions^

    def read_partition(self, position: Int, mut budget: Budget) raises StoreError -> List[UInt8]:
        """Read an opened partition's bytes and check that they hash to its name.

        Args:
            position: The partition's position in the manifest.
            budget: Charged twice its length, for reading and hashing.

        Returns:
            Its bytes, exactly the manifest's length.

        Raises:
            StoreError: `FORMAT` for a position not opened; `DIGEST` for other content; `IO` when reading fails.
        """
        if position < 0 or position >= len(self.fds) or self.fds[position] < 0: raise StoreError(StoreErrorKind.FORMAT, "partition not opened in this snapshot")
        ref p = self.manifest.partitions[position]
        return _read_partition_descriptor(self.fds[position], p.file, p.length, budget)

    def close(mut self):
        """Close every open descriptor once; the destructor does so too."""
        for i in range(len(self.fds)):
            if self.fds[i] >= 0: _ = external_call["close", c_int](self.fds[i])
            self.fds[i] = -1

    def __deinit__(deinit self):
        """Close every descriptor still open."""
        for fd in self.fds:
            if fd >= 0: _ = external_call["close", c_int](fd)


@fieldwise_init
struct _LibraryVersion(Movable):
    """One selected manifest, already hash-checked and decoded."""
    var version: Identity
    var manifest: _Manifest

    def take_manifest(deinit self) -> _Manifest:
        return self.manifest^


def _read_version_at(mut dirs: _Directories, version: Optional[Identity], mut budget: Budget,
                     missing: StoreErrorKind = StoreErrorKind.FORMAT) raises StoreError -> _LibraryVersion:
    """Pin CURRENT once and validate each visited manifest once, including the selected ancestor (ST7.2–3)."""
    var current = _read_current(dirs.root)
    if not current:
        raise StoreError(missing, "the library has no CURRENT")
    var opened = _open_subdirectory(dirs.root, "manifests", False)
    if not opened:
        raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, "the library has no manifests directory")
    dirs.manifests = opened.value()
    var at = current.value()
    while True:
        var bytes = _read_file_at(dirs.manifests, String(at, ".jlm"), _MAX_FILE_BYTES)
        if not bytes:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("manifest ", at, " is absent"))
        var manifest = _decode_manifest(bytes.value(), budget, at)
        if not version or at == version.value():
            return _LibraryVersion(at, manifest^)
        if not manifest.parent:
            raise StoreError(StoreErrorKind.FORMAT, String("version ", version.value(), " is not CURRENT or an ancestor of it"))
        at = manifest.parent.value()


def _read_version(path: String, version: Optional[Identity], mut budget: Budget) raises StoreError -> _LibraryVersion:
    """Read a current or ancestral manifest through bounded, descriptor-relative file operations."""
    var dirs = _Directories()
    try:
        dirs.root = _open_root(path, False)
        var result = _read_version_at(dirs, version, budget)
        dirs.close_all()
        return result^
    except error:
        dirs.close_all()
        raise error^


def _open_snapshot(path: String, mut budget: Budget, positions: Optional[List[Int]] = None,
                   selection: Optional[LibrarySelection] = None) raises StoreError -> _Snapshot:
    """Open the current version of a library as a reader.

    `CURRENT` is read once; from then on only immutable files are opened.
    The manifest is read, checked against its name and decoded with checks 1
    and 2 of ST7.3, and the selected partitions are opened at once and
    checked to be regular files of the listed length; their hashes are
    checked when they are read.

    Args:
        path: The library directory.
        budget: Charged for the manifest's checks.
        positions: The partitions to open, or None for all.
        selection: Names/subjects resolved against this same manifest; mutually
            exclusive with positions. An empty selection opens no part files.

    Returns:
        The snapshot, which owns the opened descriptors.

    Raises:
        StoreError: `MISSING_DEPENDENCY` for an absent library, `CURRENT`, manifest or partition; `FORMAT` for a malformed `CURRENT` or manifest, a link, or a position out of range; `DIGEST` for content that does not hash to its name; `IO` or `LIMIT` otherwise.
    """
    if positions is not None and selection is not None:
        raise StoreError(StoreErrorKind.FORMAT, "snapshot accepts positions or selection, not both")
    def choose(m: _Manifest, mut allowance: Budget) raises StoreError {imm positions, imm selection} -> Optional[List[Int]]:
        var n = len(m.partitions)
        var ordered = Optional[List[Int]]()
        if selection:
            # The resolver already returns unique increasing positions.
            ordered = _resolve_selection(m, selection.value(), allowance)
        elif positions:
            # Legacy explicit positions still validate before normalization.
            var selected = List[Bool](length=n, fill=False)
            for i in positions.value():
                if i < 0 or i >= n: raise StoreError(StoreErrorKind.FORMAT, "partition position out of range")
                selected[i] = True
            ordered = List[Int]()
            for i in range(n):
                if selected[i]:
                    ordered.value().append(i)
        return ordered^
    return _open_selected_snapshot(path, budget, choose)


def _open_selected_snapshot[Select: def(_Manifest, mut Budget) raises StoreError -> Optional[List[Int]]](
        path: String, mut budget: Budget, select: Select, version: Optional[Identity] = None,
        missing: StoreErrorKind = StoreErrorKind.MISSING_DEPENDENCY) raises StoreError -> _Snapshot:
    """Select and pin partitions while retaining the root that supplied the checked version.

    The selector returns increasing unique positions, or None for every partition.
    No partition content is read until all selected files have been pinned.
    """
    var dirs = _Directories()
    var fds = List[c_int]()
    try:
        dirs.root = _open_root(path, False)
        var selected = _read_version_at(dirs, version, budget, missing)
        var id = selected.version
        var m = selected^.take_manifest()
        var n = len(m.partitions)
        var ordered = select(m, budget)
        if ordered:
            var previous = -1
            for at in ordered.value():
                if at <= previous or at >= n:
                    raise StoreError(StoreErrorKind.FORMAT, "snapshot positions must be increasing and in range")
                previous = at
        fds = List[c_int](length=n, fill=-1)
        var open_count = n if ordered is None else len(ordered.value())
        if open_count > 0:
            var parts = _open_subdirectory(dirs.root, "parts", False)
            if not parts: raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, "the library has no parts directory")
            dirs.parts = parts.value()
            for at in range(open_count):
                var i = at if ordered is None else ordered.value()[at]
                if m.partitions[i].length > _MAX_FILE_BYTES:
                    raise StoreError(StoreErrorKind.LIMIT, "partition exceeds the container byte limit")
                var name = String(m.partitions[i].file, ".jlp")
                var opened = _open_regular_at(dirs.parts, name)
                if not opened: raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("partition ", name, " is absent"))
                fds[i] = opened.value()
                if _status_of(fds[i], name).size != UInt64(m.partitions[i].length): raise StoreError(StoreErrorKind.DIGEST, String("partition ", name, " has another length than the manifest says"))
        dirs.close_all()
        return _Snapshot(id, m^, fds^, ordered^)
    except error:
        for fd in fds:
            if fd >= 0: _ = external_call["close", c_int](fd)
        dirs.close_all()
        raise error^


@fieldwise_init
struct _Collected(ImplicitlyCopyable):
    """What a collection kept and removed."""

    var manifests_kept: Int
    """Manifests kept by the parent chain."""
    var partitions_kept: Int
    """Distinct partitions those manifests name."""
    var removed: Int
    """Manifest and partition files removed."""
    var temporaries: Int
    """Stale temporary files removed."""


def _is_named(name: String, suffix: String) -> Bool:
    # `<64 lowercase hex digits><suffix>`.
    var bytes = name.as_bytes()
    if len(bytes) != 64 + suffix.byte_length() or not name.endswith(suffix): return False
    return Bool(_parse_hash(bytes[:64]))


def _is_temporary(name: String) -> Bool:
    # `.<64 lowercase hex digits>.tmp`.
    var bytes = name.as_bytes()
    if len(bytes) != 69 or bytes[0] != 46 or not name.endswith(".tmp"): return False
    return Bool(_parse_hash(bytes[1:65]))


def _sweep(directory: c_int, suffix: String, kept: Dict[Identity, Bool], now: Int64, mut result: _Collected, mut budget: Budget) raises StoreError:
    var entries = _list_directory(directory, _MAX_DIRECTORY_ENTRIES)
    _charge(budget, len(entries), 0)
    var removed = False
    for entry in entries:
        if _is_temporary(entry.name):
            var temporary = _status_at(directory, entry.name)
            if not temporary or temporary.value().directory: continue
            if _unlink_at(directory, entry.name):
                result.temporaries += 1
                removed = True
            continue
        if not _is_named(entry.name, suffix): continue
        var id = _parse_hash(entry.name.as_bytes()[:64]).value()
        if id in kept: continue
        var status = _status_at(directory, entry.name)
        if not status or status.value().directory: continue
        if status.value().mtime > now - _GRACE_SECONDS: continue
        if _unlink_at(directory, entry.name):
            result.removed += 1
            removed = True
    if removed: _sync(directory, "directory")


def _collect_steps(path: String, keep: Int, mut budget: Budget, mut dirs: _Directories, mut holding: _Holding) raises StoreError -> _Collected:
    dirs.root = _open_root(path, False)
    _take_lock(dirs.root, holding)
    var now = _now()
    var result = _Collected(0, 0, 0, 0)
    var manifests = _open_subdirectory(dirs.root, "manifests", False)
    if manifests: dirs.manifests = manifests.value()
    var parts = _open_subdirectory(dirs.root, "parts", False)
    if parts: dirs.parts = parts.value()
    var kept_manifests = Dict[Identity, Bool]()
    var kept_parts = Dict[Identity, Bool]()
    var next = _read_current(dirs.root)
    if next and dirs.manifests < 0: raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, "the library has no manifests directory")
    # Walk the parent chain. The current manifest and its first `keep`
    # ancestors are kept; so is any further ancestor whose successor became
    # current within the grace period (a writer sets the successor's mtime
    # just after renaming CURRENT), since a reader may still be opening it. Each step keeps a distinct
    # manifest file, so the walk ends within the directory's entry count.
    var depth = 0
    while next:
        var id = next.value()
        if id in kept_manifests: break
        var name = String(id, ".jlm")
        var bytes = _read_file_at(dirs.manifests, name, _MAX_FILE_BYTES)
        if not bytes:
            if depth == 0: raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("current manifest ", id, " is absent"))
            break
        var m = _decode_manifest(bytes.value(), budget, id)
        kept_manifests[id] = True
        for p in m.partitions:
            kept_parts[p.file] = True
        if depth >= keep:
            var status = _status_at(dirs.manifests, name)
            if not status or status.value().mtime <= now - _GRACE_SECONDS: break
        next = m.parent
        depth += 1
    result.manifests_kept = len(kept_manifests)
    result.partitions_kept = len(kept_parts)
    if dirs.manifests >= 0: _sweep(dirs.manifests, ".jlm", kept_manifests, now, result, budget)
    if dirs.parts >= 0: _sweep(dirs.parts, ".jlp", kept_parts, now, result, budget)
    if _unlink_at(dirs.root, "CURRENT.tmp"): result.temporaries += 1
    _unlock_if_ours(dirs.root, holding)
    holding.lock = None
    return result


def _collect(path: String, keep: Int, mut budget: Budget) raises StoreError -> _Collected:
    """Remove files no recent version needs (ST7.2), holding `LOCK` as a writer does.

    Keeps the current manifest, its first `keep` ancestors by parent link,
    every further ancestor that was current within the last hour (its
    successor became current then, which a writer records as that manifest's
    modification time), and every partition a kept
    manifest names. Removes other `<hash>.jlm` and `<hash>.jlp` files whose
    modification time is more than one hour old, and every temporary file
    (`.<hash>.tmp`, `CURRENT.tmp`): under `LOCK` no writer is active, so they
    are stale. Other names are left alone.

    Args:
        path: The library directory.
        keep: The number of ancestors to keep, at least 0.
        budget: Charged for decoding the kept manifests and listing.

    Returns:
        What was kept and removed.

    Raises:
        StoreError: `LOCKED` when `LOCK` exists; `LIMIT` for a negative `keep`; `FORMAT`, `DIGEST` or `MISSING_DEPENDENCY` for a malformed or absent current manifest or a malformed ancestor, in which case nothing is removed; `IO` otherwise.
    """
    if keep < 0: raise StoreError(StoreErrorKind.LIMIT, "the number of ancestors to keep must be nonnegative")
    var dirs = _Directories()
    var holding = _Holding()
    var result: _Collected
    try:
        result = _collect_steps(path, keep, budget, dirs, holding)
    except error:
        holding.release(dirs.root)
        dirs.close_all()
        raise error^
    dirs.close_all()
    return result


def _unlock(path: String) raises StoreError -> Bool:
    """Remove a library's `LOCK` unconditionally: the explicit recovery after a crashed writer.

    It does not check whether the holder is alive, and removing a live
    writer's or collector's lock is unsafe: a second writer can then start,
    and although the first refuses at step 4 when it notices the change,
    the two can still both rename `CURRENT` in the window after that check.
    Use it only when the holder is known to have stopped.

    Args:
        path: The library directory.

    Returns:
        Whether a `LOCK` was removed.

    Raises:
        StoreError: `MISSING_DEPENDENCY` for an absent library; `IO` when removal fails.
    """
    var root = _open_root(path, False)
    var removed: Bool
    try:
        removed = _unlink_at(root, "LOCK")
    except error:
        _ = external_call["close", c_int](root)
        raise error^
    _close(root, "library directory")
    return removed


def _current(path: String) raises StoreError -> Optional[Identity]:
    """Read a library's `CURRENT`, the file hash of its current manifest.

    Args:
        path: The library directory.

    Returns:
        The current version, or None for a library that has none yet.

    Raises:
        StoreError: `MISSING_DEPENDENCY` for an absent directory; `FORMAT` for a malformed `CURRENT`; `IO` when reading fails.
    """
    var root = _open_root(path, False)
    var current: Optional[Identity]
    try:
        current = _read_current(root)
    except error:
        _ = external_call["close", c_int](root)
        raise error^
    _close(root, "library directory")
    return current
