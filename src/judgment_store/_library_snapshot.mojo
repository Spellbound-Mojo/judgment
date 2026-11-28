"""The write side of `LibraryChange.add_snapshot`: a sealed snapshot's declarations, past the core and the library's
profile, transcribed into a fresh bank over an empty base version, checked there, and published (ST7.4).

The snapshot's rows are read through `judgment_shell.snapshot_rows`, an
immutable view of its verified prefix; nothing of the session's bank is
written. Each declaration is carried by its ST1.4 bytes and rebuilt as a load
rebuilds it (`_rebuild_declaration`), and every other row is committed by its
key through the same `_st9_load_input` loop as a disk partition, into a bank that has
only the core, the profile and the base's (empty) statement layer. The theory
pass and the row checks then run over the whole bank before the writer reads
it, so a row the kernel refuses stops the change. Nothing is trusted: every
later load rechecks every row again (Algorithm L-5). In-memory records borrow the
canonical declaration bytes directly; no section envelope is encoded and decoded
just to hand those bytes to the reconstruction loop.
"""
from std.collections import Array, Dict, Set
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_PROVEN, DagBank, DagWriter, DeclId, ProofId, T_DECL
from judgment_core import Scratch, ScratchLimits, check_theory
from judgment_shell import DependencyClass, SnapshotRows, valid_theorem_name

from ._check_dag import _check_all
from ._construction_dag import _DagConstruction
from ._identity_types import Identity, identity
from ._profiles import _profiled
from ._order import _sorted_identities
from ._st9_bank import _St9Core
from ._st9_codec import _Digest, _St9Export
from ._st9_decls import _DeclIds, _dag_declaration_bytes, _key_scratch
from ._st9_import import _St9Imported, _st9_import_all
from ._st9_library import _St9Alias, _St9Base, _proof_of, _st9_adopt, _st9_write_publish_library
from ._st9_input import _St9Declaration, _St9SnapshotInput
from ._st9_loader import _St9LoadChain, _st9_core_refs, _st9_load_input
from ._theorem_names import _normalized_name
from ._st9_writer import _LayoutOperands, _St9Selection, _st9_rows_from_bank
from .errors import StoreError, StoreErrorKind


struct _SnapshotBank(Movable):
    """A snapshot's declarations committed into a fresh bank over a base version, every row checked, ready for the
    writer: the bank, the engine that has adopted the declarations, and their provenance and aliases."""

    var bank: DagBank
    var w: ArcPointer[DagWriter]
    var core: _St9Core
    var engine: _DagConstruction
    var imported: _St9Imported
    var decls: List[UInt32]
    """The snapshot's own declarations in this bank, in commit order."""
    var provenance: Dict[UInt32, Tuple[String, String]]
    """Each own axiom's section-4 record: its class in the snapshot and the caller's source."""
    var aliases: List[_St9Alias]
    """A library name for each `Axiom` and `Proven`: its declaration name when that is a theorem name (Definition
    L-3a), else that name normalized (Definition L-3b), else none."""

    def __init__(out self, rows: SnapshotRows, path: String, version: Identity, profile: Int, source: String,
                 mut budget: Budget) raises StoreError:
        """Transcribe and check, preserving the refusal's typed kind (see the module docstring).

        Raises:
            StoreError: `LIBRARY` when the snapshot's profile declarations are not the library's profile's, or for
                a row or declaration the writer's encoding refuses; `KERNEL` when the kernel refuses a row; `LIMIT`.
        """
        var view = rows.view.copy()
        self.bank = DagBank()
        self.w = ArcPointer(self.bank.writer())
        self.core = _St9Core(self.bank, self.w[])
        self.engine = _profiled(self.bank, self.w, self.core, profile, budget)
        self.imported = _st9_import_all(path, Optional(version), self.bank, self.w, self.core, budget)
        if self.imported.segment:
            raise StoreError(StoreErrorKind.LIBRARY, "a snapshot is added to a version with no declarations of its own")
        self.decls = List[UInt32]()
        self.provenance = Dict[UInt32, Tuple[String, String]]()
        self.aliases = List[_St9Alias]()

        # The snapshot's core and profile, by identity: they are this bank's, imported through REF rows.
        var snap = _st9_core_refs(view)
        var ids = _DeclIds()
        var keys = _key_scratch()
        var prefix_decls = List[UInt32]()
        var prefix_ids = List[Identity]()
        for item in snap.refs.items():
            ids.set(item.value, item.key)
            prefix_decls.append(item.value)
            prefix_ids.append(item.key)
        var first = view.counts_at(rows.core_end)[T_DECL]
        var count = view.counts_at(view.top())[T_DECL]
        if Int(first) != len(prefix_decls):
            raise StoreError(StoreErrorKind.LIBRARY, "the snapshot's core is not the logic core")
        for d in range(Int(first), Int(rows.profile_end)):
            var id = identity(_dag_declaration_bytes(view, DeclId(UInt32(d)), ids, keys, budget))
            if not self.core.refs.get(id):
                raise StoreError(StoreErrorKind.LIBRARY, "the snapshot's profile is not the library's")
            ids.set(UInt32(d), id)
            prefix_decls.append(UInt32(d))
            prefix_ids.append(id)
        if len(prefix_ids) != len(self.core.decls):
            raise StoreError(StoreErrorKind.LIBRARY, "the snapshot's profile is not the library's")
        if count <= rows.profile_end:
            raise StoreError(StoreErrorKind.LIBRARY, "the snapshot has no declaration past the core and the profile")

        # The partition's selection: the prefix imported, every later declaration own, each `Proven`'s proof
        # exported so that its rows are carried with it.
        var sel = _St9Selection(Int(count), snap.base[0])
        var sorted = _sorted_identities(prefix_ids, budget)
        var position = Dict[Identity, Int]()
        for i in range(len(sorted)):
            position[sorted[i]] = i
        for i in range(len(prefix_decls)):
            sel.import_declaration(DeclId(prefix_decls[i]), position[prefix_ids[i]])
        var own = List[UInt32]()
        var proven_at = List[Int]()
        for d in range(Int(rows.profile_end), Int(count)):
            sel.own_declaration(DeclId(UInt32(d)), len(own))
            if view.decl_kind(DeclId(UInt32(d))) == DECL_PROVEN:
                sel.export(ProofId(_proof_of(view, UInt32(d))))
                proven_at.append(len(own))
            own.append(UInt32(d))
        var transcribed = _st9_rows_from_bank(view, sel, _LayoutOperands(), budget, require_verified=True)
        var declarations = List[_St9Declaration]()
        for d in own:
            var record = _St9Declaration(_dag_declaration_bytes(view, DeclId(d), ids, keys, budget))
            ids.set(d, record.id)
            declarations.append(record^)
        var exports = List[_St9Export]()
        for k in range(len(proven_at)):
            exports.append(_St9Export(String("snapshot.", k), _Digest(fill=0), proven_at[k], sel.proof_rows[k]))
        var input = _St9SnapshotInput(sorted^, declarations)
        var chain = _St9LoadChain()
        var loaded = _st9_load_input(transcribed, input, exports, self.core.refs, self.core.prefix,
                                     self.bank, self.w[], chain, budget)
        if len(loaded.decls) != len(own):
            raise StoreError(StoreErrorKind.LIBRARY, "the transcription did not declare every snapshot declaration")
        self.decls = loaded^.take_declarations()
        _ = self.w[].publish()

        # The engine continues after the declarations, which it adopts as a loaded library's, for the writer.
        var row = self.w[].view().decl(DeclId(self.decls[0]))
        self.engine.engine.resume(row.segment.index, UInt32(len(self.decls)), budget)
        self.engine.engine.close_segment()
        _st9_adopt(self.engine.engine, self.decls, budget)
        _ = self.w[].publish()

        # Every row checked here, before the writer reads any (the load checks them all again).
        var check = self.bank.check_view()
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(check, check.theory_mark(), check.top(), Budget(UInt64.MAX), ts)
        if tv.stop:
            raise StoreError(StoreErrorKind.KERNEL, String("the theory pass refused a snapshot row: ", tv.stop.value()))
        _ = self.bank.submit(tv^.take())
        var report = _check_all(self.bank, 4)
        if len(report.refused) > 0 or report.watermark != self.bank.committed():
            raise StoreError(StoreErrorKind.KERNEL, String("the kernel refused ", len(report.refused), " snapshot rows"))

        # Section 4's provenance for each own axiom, and an alias for each theorem whose name is a theorem name.
        var profile_axioms = Set[UInt32]()
        for d in rows.profile_axioms:
            profile_axioms.add(d)
        var bank_view = self.w[].view()
        var name = List[UInt8]()
        for i in range(len(own)):
            var kind = view.decl_kind(DeclId(own[i]))
            if kind == DECL_AXIOM:
                var cls = DependencyClass.PROFILE_AXIOM if own[i] in profile_axioms else DependencyClass.UNCLASSIFIED
                self.provenance[self.decls[i]] = (String(cls), source)
            if kind == DECL_AXIOM or kind == DECL_PROVEN:
                # A library writes the provider under its statement's canonical name; its own name is kept as an
                # alias: as it is when it is a theorem name, else normalized (Definition L-3b).
                name.clear()
                bank_view.append_bytes(bank_view.decl(DeclId(self.decls[i])).name, name)
                var text = String(unsafe_from_utf8=name)
                var alias = Optional(text) if valid_theorem_name(text) else _normalized_name(text)
                if alias:
                    self.aliases.append(_St9Alias(alias.value(), self.decls[i], Identity(Array[UInt8, 32](fill=0)),
                                                  List[String]()))


def _publish_snapshot(path: String, mut sb: _SnapshotBank, var aliases: List[_St9Alias]) raises StoreError -> Identity:
    """Write the transcribed snapshot as the version after its base, a detached addition (ST7.2, ST9.1); returns the
    new `CURRENT`. `aliases` are the base's, kept, before the snapshot's own.

    Raises:
        StoreError: `CONFLICT` unless the base is still `CURRENT`, or for a name bound to two statements; what the
            writer raises.
    """
    for a in sb.aliases:
        aliases.append(a.copy())
    ref imp = sb.imported
    var base = _St9Base(imp.current, imp.manifest.copy(), [], [], imported=True)
    var budget = Budget(UInt64.MAX)
    var name = imp.manifest[].partitions[0].name if len(imp.manifest[].partitions) > 0 else String("library")
    var result = _st9_write_publish_library(path, sb.bank, sb.w, sb.engine.engine, sb.core, name, sb.provenance,
                                            budget, base=Optional(base^), aliases=aliases)
    return result[1]

