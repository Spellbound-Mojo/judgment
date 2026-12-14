"""Sessions over a proof-DAG bank: a snapshot, a workspace and the construction engine.

A `Session` lies over a verified prefix of a `termbank.dag` bank, its snapshot, through one workspace (TD1.12).
Each operation builds its rows into the workspace with the construction
engine (`Constructor`, KC1.8), has the kernel decide and check them, and only then hands out a handle. An operation
that fails truncates the workspace and the engine to the marks it took first, so nothing of it remains (G9); one that
exhausts the allowance is truncated the same way and raises `LIMIT`. What the allowance pays for is the authoring
specification's (library/spec/authoring.md, "Branches, transactions, and failure guarantees").

A handle names its session, the workspace's generation when it was made, and its row. It is valid while the row lies
below the workspace's verified watermark and no truncation since its generation went below the row (G6). A session
snapshot records the workspace's and the engine's marks and the session's tables; returning to it truncates to those
marks, so handles to the dropped rows are stale. A fork's workspace is a child of its parent's; merging the fork
commits it into the parent's (TD1.12(6)) and closes the fork (library/spec/authoring.md, "Forks").

Theorems enter from a `TheoremSource` statement-only, as the Store's library import does (ST9.8): the source writes
the wanted declarations' closure and the whole class layer into the workspace, a `Proven` as an `Axiom` stand-in, and
the session decides and checks those rows. The imported statements are trusted, not rechecked. Each stand-in's
provenance, kept in the session's own table and classified `IMPORTED_STATEMENT` with the source
`library|version|identity`, names the library version and identity it stands for; `TheoremExport.imports` carries the
same (identity, version) pairs. Nothing here depends on the Store, which implements the trait.

A snapshot's axioms and theorems are found by name (`import_fact`) and have no authored statement until one is
needed: `cite`, `use` and `format` author it then from the stored statement, as an operation of its own, checked to
rebuild the stored node. A rollback that drops those rows drops the entry with them; the fact stays valid and is
authored again when next used.

An axiom declared with `profile_axiom` is an axiom of a semantic profile: the session records its provenance as
`PROFILE_AXIOM` in the same table, so rollbacks, forks and merges keep or drop the class with the declaration.

A `Snapshot` is a checked bank prefix and its profile: opaque, made only by the Store's `Library` and
`scalar.build_scalar` (`_snapshot`), shared by the sessions opened over it, and never changed by them. It lists its
profile axioms; a session opened over it records each as `PROFILE_AXIOM`. A seal commits a session's work into the
snapshot's bank, where the theory pass and the row checks run again as for any base rows, and returns the snapshot
over the longer prefix, its profile axioms the earlier snapshot's and the session's own. Its refusals before any
change (`SHAPE`, a wrong marker, `LIMIT` for the allowance, charged whole first) leave the session open (G9); past them
the session is closed whatever happens, its handles stale (G6). A bank that cannot hold the rows rolls back; only a
disagreement after the commit, the bank's checks refusing what the session's passed, poisons the bank, and no later
seal builds on it.
"""
from .errors import _classified_error
from .errors import _is_limit
from judgment_core import ErrorKind
from std.collections import Dict
from std.memory import ArcPointer
from std.os import stat
from termbank import BankErrorKind, Budget
from termbank.dag import (
    CtxId, DagBank, DagView, DagWriter, DECL_AXIOM, DECL_CLASS, DECL_CONSTANT, DECL_DEFINITION,
    DECL_INSTANCE_DEFINITION, DECL_OVERLOADED_CONSTANT, DECL_PROVEN, DECL_SPECIFICATION, DECL_TYPE_CONSTRUCTOR,
    DECL_TYPE_DEFINITION, DeclId, HeadId, LocalId, NodeId, NONE, PoolId, ProofId, ProofRow, SegId, T_DECL, T_NODE,
    T_POOL, T_PROOF, TheoryId, Translation,
)
from termbank.dag import (
    DEP_HYP, DEP_LOCAL, K_CONSTANT, RULE_ABS_THM, RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_APP_THM,
    RULE_ASSUME, RULE_AXIOM, RULE_CONVERT, RULE_DEDUCT_ANTISYM, RULE_DEFINE_CONST, RULE_DEFINE_CONST_LIST,
    RULE_DEFINE_INSTANCE, RULE_DEFINE_TYPE_OP, RULE_EQ_ABSTRACT, RULE_EQ_APPLY, RULE_EQ_MP, RULE_EQ_REFL, RULE_EQ_SUBST,
    RULE_EQ_SYM, RULE_EQ_TRANS, RULE_EXPORT, RULE_FALSE_ELIM, RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_HYPOTHESIS,
    RULE_IMP_ELIM, RULE_IMP_INTRO, RULE_ND_LIFT, RULE_ND_OF_CLASS, RULE_OR_ELIM, RULE_OR_LEFT, RULE_OR_RIGHT,
    RULE_PROVE_HYP, RULE_REFL, RULE_SYM, RULE_TRANS, RULE_TRANSPORT, RULE_TRUTH, RULE_USE,
)
from judgment_core import (
    check_dag_chunk, check_theory, Chunk, core_prefix, DagCheckView, law_code, LiteralImpl, LiteralLaw, LiteralOp,
    LiteralValue, rows_verdict, Scratch, ScratchLimits, UNKNOWN, WorkspaceSlot,
)
from ._authored_format import format_syntax
from ._dag_arithmetic import Arithmetic, dag_arithmetic
from ._dag_authoring_builders import AxiomBuilder, dag_axiom, dag_definition, DefinitionBuilder
from ._dag_class_accessors import dag_class_parameters
from ._dag_constants import Constant, ConstantBuilder, dag_constant
from ._dag_declaration_accessors import dag_specification_symbols
from ._dag_proof import dag_lemma, dag_proof, dag_theorem, _DagProof
from ._dag_transformation import Transformation
from .errors import _kernel_error, LibError, LibErrorKind
from .dependency_class import DependencyClass
from ._ws_snapshots import (
    _export_name, export_ref, ExportRow, ImportBase, _profile_extent, ProfileMarker, REF_OWN, Snapshot, _snapshot,
    _SnapshotView, TheoremExport, TheoremIdentity, TheoremSource,
)
from ._ws_state import (
    _operation,
    _add_claim, _alive, _begin, _claim_size, _claims_size, _DagClaim, _DagState, _DagTypeSyntax,
    _decide_and_check_state, _declare_theorem, _fact_key, _failed, _failure, _imported, _keep_least, _literal_encoding,
    _literal_unit, _mark, _Marks, _OP_AND, _OP_APPLY, _OP_EQ, _OP_FORALL, _OP_IMP, _OP_LAMBDA, _OP_OR, _pool_string,
    _Provenance, _registered, _rollback, _Scope, _start, _TheoremOrigin, _truncate, _undone,
)
from ._ws_rows import (
    _arrow_node, _atom_row, _authored_has_free_local, _base_context, _binary_syntax, _core_constant, _decl_kind,
    _declaration_header, _has_local, _local_type, _node_type, _overloaded_shape, _pool, _predicate_domain, _record,
    _record_in, _refuse_reserved, _reserved, _same, _settle, TypeExpr, _variant, _variant_e, _variant_r,
)
from ._ws_terms import (
    _argument_scope, _attach_definition_args, _build_expr, _canon_replace_positions, _citation_parameters,
    _collect_definition_args, _first_tvars, _infix, _membership_row, _node_usable_at_frame, _substitute,
    _substitute_all, _substitute_types, _type_substitution, _TypeSubst,
)
from ._ws_replay import (
    _Author, _author_term, _author_type, _canonical_node, _conclusion, _decl_params, _definition_equation,
    _ensure_authored, _entry_frame, _hyp_rows, _inst_row, _place_claim, _scope_step, _scope_theory, _snapshot_decl,
    _statement_row,
)
from ._ws_details import _context_signature
from ._ws_export import _check_base, _commit_to_bank, _Exporter, _literal_kind_named, _open_slot, _own_profile_axioms
from ._ws_transactions import (
    _address, _charge_transition, _fork_copy_cost, _fork_state, _merge_fork,
    _open_scope, _publish_closed_witness, _restore, _snapshot_live, _SnapshotData, TheorySnapshot,
    Transaction, _whole_law, _with_definition_history,
)
from ._ws_handles import (
    _pending_step,
    _author_instance, _checked_header, Class, ClassBuilder, _constant_at, _constructor_named, Declaration, Definition,
    Expr, Fact, _finish, Frame, _FRAME_ASSUME, _FRAME_BASE, _FRAME_FIX, _import_constructor_label,
    InstanceDefinitionBuilder, _own, _rebase_default_frame, _run_expr, _snapshot_fact_at, _sources, Specification, Step,
    Subset, SubsetBuilder, _type_var, TypeConstructor,
)


def _name_heap_charge(mut st: _DagState, var count: Int) raises LibError:
    # Prepay a full heap path so charges depend on counts, never dictionary order.
    while count > 0:
        st.fmt_charge(3)
        count //= 2


def _name_sift(mut names: List[String], end: Int):
    # Restore a maximum heap after replacing its root. Each prepaid step descends
    # a level; `end` excludes the already sorted suffix (G2/G3).
    var at = 0
    while at < end // 2:
        var child = at * 2 + 1
        if child + 1 < end and names[child] < names[child + 1]:
            child += 1
        if not names[at] < names[child]:
            break
        names.swap_elements(at, child)
        at = child


def _keep_name(mut names: List[String], name: String, limit: Int):
    if len(names) == limit:
        if name < names[0]:
            names[0] = name.copy()
            _name_sift(names, len(names))
        return
    names.append(name.copy())
    var at = len(names) - 1
    # Each prepaid step ascends a heap level.
    while at > 0:
        var parent = (at - 1) // 2
        if not names[parent] < names[at]:
            break
        names.swap_elements(parent, at)
        at = parent


struct Session(Movable):
    """A session over a bank snapshot and a workspace; private, wrapped by `Session`."""

    var _state: ArcPointer[_DagState]

    @staticmethod
    def _over(bank: DagBank, view: DagView, profile: Int, core_end: UInt64,
              marker: Optional[ProfileMarker] = None, work: UInt64 = 1000000) raises LibError -> Self:
        """Open a session over the verified prefix of `view`.

        Args:
            bank: The bank; the session's workspace keeps its storage alive.
            view: A view of the bank: its verified rows are the snapshot.
            profile: The profile the bank was built over.
            core_end: The sequence number that ends the core prefix: rows below it are the same in every bank.
            marker: The profile's extent, as whoever installed or loaded it recorded it; checked against the bank.
                Without it there is no profile: an import never takes the trusted class-layer pass, and an export
                cites no declaration by profile position.
            work: The session's allowance for its operations, adopting the snapshot's declarations beyond the core
                included; reading the core is bounded apart.

        Returns:
            The session.

        Raises:
            LibError: `LIMIT` when the session allowance cannot cover the marker or snapshot declarations.
                `KERNEL` when the bank refuses the workspace, the engine cannot start, the marker does not
                match the bank, or the snapshot's declarations beyond the core are not segments each extending the
                theory before it.
        """
        var ws: ArcPointer[WorkspaceSlot]
        try:
            ws = ArcPointer(WorkspaceSlot(bank.workspace(view)))
        except e:
            raise _kernel_error("opening a workspace over the bank: ", e)
        return Self(_state=_open_slot(ws^, profile, core_end, marker, work, None))

    def __init__(out self, work: UInt64 = 1000000) raises LibError:
        """Create an independent session over the core prefix without adding mathematical axioms.

        Args:
            work: Initial work allowance for authoring operations.

        Raises:
            LibError: On kernel or budget failure.
        """
        var bank: DagBank
        var writer: ArcPointer[DagWriter]
        var top: UInt64
        try:
            bank = DagBank()
            writer = ArcPointer(bank.writer())
            var b = Budget(UInt64.MAX)
            _ = core_prefix(writer[], b)
            var dv = writer[].view()
            top = dv.top()
            var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
            var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
            _ = bank.submit(tv^.take())
            var cv = bank.check_view()
            var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
            var verdict = check_dag_chunk(DagCheckView(cv), Chunk(0, top), Budget(UInt64.MAX), s)
            _ = bank.submit(rows_verdict(cv, verdict))
        except e:
            raise _kernel_error("opening an empty session: ", e)
        var snap = _snapshot(bank^, writer, 0, top, None)
        self = Self.open(snap, work=work)

    @staticmethod
    def open(snapshot: Snapshot, work: UInt64 = 1000000) raises LibError -> Self:
        """Open a session over a checked snapshot.

        The session records the snapshot's profile axioms as `PROFILE_AXIOM` and a library version's declarations
        as its imports from that version.

        Args:
            snapshot: A sealed snapshot from `build_scalar` or `Library`.
            work: Initial work allowance.

        Returns:
            A live session.

        Raises:
            LibError: On snapshot or budget errors.
        """
        ref store = snapshot._store[]
        var session = Self._over(store.bank, snapshot._view.view, store.profile, store.core_end, snapshot._marker, work)
        ref st = session._state[]
        st.source = Optional(snapshot.copy())
        # The snapshot's profile axioms keep their class (Definition E-1). Each is a declaration past the core, whose
        # adoption the constructor charged, so this is bounded by what was paid.
        for d in snapshot._profile_axioms:
            st.tables.provenance[Int(d)] = _Provenance(DependencyClass.PROFILE_AXIOM, String(), String())
        # A library version's declarations are the session's imports from it: an export cites them by identity
        # (`_Exporter.decl_ref`).
        if snapshot._import_version:
            var version = snapshot._import_version.value()
            for item in snapshot._import_identity.items():
                st.tables.import_identity[item.key] = item.value
                st.tables.import_version[item.key] = version
                # A replaced theorem and its replacement share an identity: it resolves to the later declaration.
                var known = st.tables.imported.get(item.value)
                if not known or known.value() < UInt32(item.key):
                    st.tables.imported[item.value] = UInt32(item.key)
            st.import_names = None
        return session^

    def seal(self, marker: Optional[ProfileMarker] = None) raises LibError -> Snapshot:
        """Seal this session into an immutable checked snapshot, closing the session.

        Past the refusals made before any change, the session is closed whatever happens (its workspace is the
        bank's or gone; handles stale, operations `SHAPE`). The rows are
        committed into the bank (`Workspace.commit`, which rolls the bank back on its own failure), then checked by
        the theory pass and the row checks as any base rows are; the new snapshot is the bank's verified prefix with
        `marker`. Earlier snapshots keep their prefix. The new snapshot keeps the earlier one's names, library
        imports and profile axioms, and lists the session's own profile axioms (`profile_axiom`) after them; a
        statement-only import the session made (`import_theorem`) becomes one of the bank's declarations
        and is not an import of the new snapshot, so a later export citing it is refused: export first.

        The marker is checked against the session's own prefix and the seal's whole bounded work (one unit per row
        to commit, one per row checked; finding the session's profile axioms reads one entry per declaration it
        commits, within that charge) charged before any change, so a `LIMIT` or a wrong marker leaves the session
        open and the bank sealable. A bank whose memory share cannot hold the rows refuses the commit and rolls itself
        back, the session closed. Only a disagreement after the commit (the bank's checks refusing rows the session's
        checks passed, or the marker no longer matching) poisons the bank: its rows past the earlier prefix stay
        unverified, earlier snapshots stay valid (and open: their prefixes are verified), and no later seal builds
        on it. That disagreement is unreachable by construction, the session's checks being the bank's; the poison
        is a guard.

        Not thread-safe against another seal of the same snapshot's bank: seal a bank's sessions from one thread.

        Args:
            marker: Optional profile marker.

        Returns:
            The sealed snapshot.

        Raises:
            LibError: `SHAPE`, before any change, for a session not opened over a snapshot, a fork, a closed session,
                a transaction or a fork of it open, or a bank that has advanced since the session's snapshot;
                `UNSUPPORTED` for a session that imported a trusted layer (the bank's pass trusts none); `KERNEL` for
                a marker that does not match the session's prefix (before any change), a poisoned bank, or a
                disagreement after the commit (which poisons it); `LIMIT` for an allowance that cannot pay for the seal
                (before any change) or a bank that cannot hold the rows.
        """
        ref st = self._state[]
        _alive(st)
        if not st.source:
            raise LibError(LibErrorKind.SHAPE, "sealing a session not opened over a snapshot")
        if st.fork_of != 0:
            raise LibError(LibErrorKind.SHAPE, "sealing a fork: merge it into its parent first")
        if len(st.scopes) > 0:
            raise LibError(LibErrorKind.SHAPE, "sealing with a transaction open: commit or discard it first")
        if st.ws[][].open_children() > 0:
            raise LibError(LibErrorKind.SHAPE, "sealing with a fork of this session open: merge it, or drop it and "
                           + "every handle made in it, first")
        if len(st.tables.trusted_layers) > 0:
            raise LibError(LibErrorKind.UNSUPPORTED, "sealing a session that imported a trusted layer")
        var store = st.source.value()._store.copy()
        if store[].poisoned:
            raise LibError(LibErrorKind.KERNEL, "the snapshot's bank refused an earlier seal")
        if store[].head != st.snapshot_seq or store[].bank.committed() != st.snapshot_seq:
            raise LibError(LibErrorKind.SHAPE, "the bank has advanced since this session's snapshot")
        _begin(st)
        try:
            _settle(st)
        except e:
            raise _failed(st, e, String("sealing the session: ", e))
        # Before any change: the marker against the session's own prefix, and the seal's whole bounded work charged,
        # one unit per row to commit and one per row the bank's checks pass over (the checks run on a saturating
        # allowance, as a session's own do). The session's own profile axioms, in declaration order, are read here,
        # one lookup per declaration it made: within the per-row charge.
        var own = List[UInt32]()
        try:
            var wv = st.ws[][].view()
            var mark_budget = Budget(UInt64.MAX)
            _ = _profile_extent(wv, st.core_end, UInt64(wv.top()), st.profile, marker, mark_budget)
            own = _own_profile_axioms(st, Int(wv.counts_at(st.snapshot_seq)[T_DECL]),
                                      Int(wv.counts_at(wv.top())[T_DECL]))
        except e:
            raise _kernel_error("sealing the session: ", e)
        var rows = st.charged_seq - st.snapshot_seq
        var cost = 2 * rows + 1
        if cost > st.budget.remaining:
            raise LibError(LibErrorKind.LIMIT, String("sealing the session: the allowance cannot pay for ", cost))
        st.budget.remaining -= cost
        var tr: Translation
        try:
            tr = _commit_to_bank(st, store)
        except e:
            raise _failed(st, e, String("sealing the session: committing into the bank: ", e))
        var top: UInt64
        try:
            top = _check_base(store)
        except e:
            store[].poisoned = True
            raise e._with_message(String("sealing the session: the bank disagrees (poisoned): ", e.message))
        try:
            var view = store[].bank.verified_view()
            var budget = Budget(UInt64.MAX)
            _ = _profile_extent(view, store[].core_end, top, store[].profile, marker, budget)
            store[].head = top
            ref source = st.source.value()
            # The session's declarations follow the earlier prefix, so its profile axioms follow the earlier ones.
            var profile_axioms = source._profile_axioms.copy()
            for d in own:
                profile_axioms.append(tr.index(T_DECL, d))
            return Snapshot(store=store, view=_SnapshotView(view^), marker=marker, aliases=source._aliases.copy(),
                            unresolved=source._unresolved.copy(), import_identity=source._import_identity.copy(),
                            import_version=source._import_version, profile_axioms=profile_axioms^)
        except e:
            # The bank disagrees with the session's own checks, or with the marker the session's prefix matched: an
            # internal disagreement, never a limit. Its rows past the earlier prefix stay unverified.
            store[].poisoned = True
            raise _kernel_error("sealing the session: the bank disagrees (poisoned): ", e)

    def fork(self, work: UInt64 = 1000000) raises LibError -> Self:
        """Fork this session into an independent child workspace.

        The two then evolve independently: neither sees the other's later
        rows, and handles of one are foreign to the other. Each can still
        roll back its own failed operations: a workspace truncates with a
        child open to a mark taken after the child was made (dag-storage
        item 4), and every operation takes its mark when it starts, after
        any fork. Forks may run on worker threads, one thread per fork, only
        under the fork rule of `ws_fork` (`ForkUnit`): every fork made
        before any is moved, and this session idle until every fork is
        joined, since its rollback must not run while a fork reads the rows
        they share (CG4). Otherwise the two are driven from one thread.

        Args:
            work: Work allowance for the fork.

        Returns:
            The forked session.

        Raises:
            LibError: `SHAPE` while a transaction is open; `LIMIT` when this session's allowance cannot pay for
                copying its tables (one unit per entry), or the fork's for adopting the snapshot; `KERNEL` when the
                workspace refuses a child. This session's rows and tables are then unchanged; after the child was
                made, its count of children made has grown by one (D8), and the copy's charge is spent.
        """
        _alive(self._state[])
        ref st = self._state[]
        if len(st.scopes) > 0:
            raise LibError(LibErrorKind.SHAPE, "fork with a transaction open: commit or discard it first")
        _begin(st)
        try:
            return Session(_state=_fork_state(st, work))
        except e:
            raise _failed(st, e, String("forking the session: ", e))

    def fork_cost(self) -> UInt64:
        """Work units required from this session to fork it.

        Returns:
            The fork copy cost.
        """
        return _fork_copy_cost(self._state[])

    def work_remaining(self) -> UInt64:
        """Remaining work units in this session's allowance.

        Returns:
            Remaining units.
        """
        return self._state[].budget.remaining

    def _storage_configurable(self) raises LibError:
        ref st = self._state[]
        _alive(st)
        if len(st.scopes) > 0 or st.ws[][].open_children() > 0:
            raise LibError(LibErrorKind.SHAPE, "configure storage outside transactions and with no open forks")

    def memory_limit(self) raises LibError -> UInt64:
        """Return the current workspace's tracked-storage byte limit, excluding its shared snapshot and scratch.

        Returns:
            The workspace allowance; `UInt64.MAX` means unlimited.

        Raises:
            LibError: `SHAPE` for a closed session.
        """
        _alive(self._state[])
        return self._state[].ws[][].memory_limit()

    def memory_used(self) raises LibError -> UInt64:
        """Return the current workspace's charged allocation bytes, including retained chunk capacity.

        Returns:
            Tracked workspace bytes, not process RSS or the shared snapshot's storage.

        Raises:
            LibError: `SHAPE` for a closed session.
        """
        _alive(self._state[])
        return self._state[].ws[][].charged_bytes()

    def set_memory_limit(self, bytes: UInt64) raises LibError:
        """Set the live session workspace's tracked-storage limit in bytes.

        Existing rows are kept. A limit below `memory_used()` is refused without changing the old limit. Raising
        it permits retry after allocation exhaustion. This setting is independent of work units and process RAM;
        it excludes the shared snapshot, authoring metadata and checker scratch. New forks inherit the remaining
        workspace allowance. Configure each new session opened after sealing separately.
        Checkpoint rollback keeps this operational setting; the setter consumes no proof work units.

        Args:
            bytes: The workspace byte limit; `UInt64.MAX` removes it.

        Raises:
            LibError: `LIMIT` if existing charges do not fit; `SHAPE` for a closed session, transaction or open fork.
        """
        self._storage_configurable()
        try:
            self._state[].ws[][].set_memory_limit(bytes)
        except error:
            if error.kind == BankErrorKind.LIMIT:
                raise LibError(LibErrorKind.LIMIT, error.message)
            raise LibError(LibErrorKind.SHAPE, error.message)

    def set_spill_directory(self, directory: String) raises LibError:
        """Choose an existing directory for the shared snapshot bank's private spill file.

        Call `spill()` to move eligible verified bank pages there; active workspace rows remain resident. The setting is
        shared by every session opened over this bank. A unique bank filename is created exclusively on the first
        spill and removed with the bank. Changing or disabling the directory is allowed only before file/cache
        activity; repeating the same directory is harmless. Serialize configuration with other sessions' seals
        and storage setters over the same snapshot bank.
        Directory validation and configuration consume no proof work units.

        Args:
            directory: Existing spill directory; empty disables spilling before it starts.

        Raises:
            LibError: `SHAPE` for a closed session, transaction, fork, missing backing snapshot, or relocation after
                spilling starts, or an invalid directory; `KERNEL` for a filesystem error. Refusal keeps the old setting.
        """
        self._storage_configurable()
        ref st = self._state[]
        if st.fork_of != 0 or not st.source:
            raise LibError(LibErrorKind.SHAPE, "configure spilling on a session opened over a snapshot")
        var path = String()
        if directory:
            for byte in directory.as_bytes():
                if byte == 0:
                    raise LibError(LibErrorKind.SHAPE, "NUL in the spill directory")
            var mode: UInt32
            try:
                mode = UInt32(stat(directory).st_mode)
            except error:
                raise LibError.from_kind(ErrorKind.STORAGE, String("checking the spill directory: ", error))
            if (mode & 0o170000) != 0o040000:
                raise LibError(LibErrorKind.SHAPE, "the spill directory must name a directory")
            path = String(directory, "/judgment-", st.source.value()._store[].bank.bank(), ".spill")
        try:
            st.source.value()._store[].bank.set_spill_path(path)
        except error:
            if error.kind == BankErrorKind.WORKSPACE:
                raise LibError(LibErrorKind.SHAPE, error.message)
            raise _kernel_error("configuring the spill file: ", error)

    def spill(self) raises LibError -> UInt64:
        """Spill eligible verified pages of the shared snapshot bank to its configured directory.

        Seal authored rows and open the returned snapshot before spilling those rows. Active workspace rows never
        spill. All sessions over the bank share its storage; serialize this pass with its seals and storage setters.
        A failure may have spilled some pages but keeps the session open and every checked row valid. Reads verify
        spilled data against its in-memory digest. Disabled spilling is a no-op.
        This maintenance pass scans the backing bank and performs synchronous I/O outside the proof work allowance.

        Returns:
            Bytes of resident chunks and index runs retired; this excludes the bank's spill cache allocation.

        Raises:
            LibError: `SHAPE` for a closed session, transaction, fork or missing backing snapshot; `LIMIT` when the
                bank cannot allocate its spill cache; `KERNEL` for spill I/O or integrity errors.
        """
        self._storage_configurable()
        ref st = self._state[]
        if st.fork_of != 0 or not st.source:
            raise LibError(LibErrorKind.SHAPE, "spill on a session opened over a snapshot")
        try:
            return st.source.value()._store[].writer[].spill()
        except error:
            if error.kind == BankErrorKind.LIMIT:
                raise LibError(LibErrorKind.LIMIT, error.message)
            raise _kernel_error("spilling the snapshot bank: ", error)

    def spend(self, amount: UInt64) raises LibError:
        """Consume work units from this session's allowance.

        Args:
            amount: Units to spend.

        Raises:
            LibError: `LIMIT`, charging nothing, when the allowance is smaller; `SHAPE` for a closed session.
        """
        _alive(self._state[])
        # Charged to the budget, so that its refusal is termbank's message.
        try:
            self._state[].budget.charge(amount)
        except error:
            raise LibError(LibErrorKind.LIMIT, error.message)

    def add_work(self, amount: UInt64) raises LibError:
        """Add work units to this session's allowance.

        Args:
            amount: Units to add.

        Raises:
            LibError: `LIMIT`, granting nothing, when the allowance would overflow; `SHAPE` for a closed session.
        """
        _alive(self._state[])
        ref st = self._state[]
        # A fork's spent work is its granted work less what remains (`merge`): both grow together.
        if amount > UInt64.MAX - st.budget.remaining or amount > UInt64.MAX - st.fork_work:
            raise LibError(LibErrorKind.LIMIT, "the session's allowance would overflow")
        st.budget.remaining += amount
        if st.fork_of != 0:
            st.fork_work += amount

    def __init__(out self, *, var _state: ArcPointer[_DagState]):
        """Internal: a session over a state, for `fork`.

        Args:
            _state: The state.
        """
        self._state = _state^

    def _marks(self) raises LibError -> _Marks:
        _alive(self._state[])
        return _mark(self._state[])

    def _start(self) raises LibError -> _Marks:
        _alive(self._state[])
        return _start(self._state[])

    def _truncate(self, m: _Marks) raises LibError:
        try:
            _truncate(self._state[], m)
        except e:
            raise _kernel_error("truncating the session's workspace: ", e)

    def _decide_and_check(self, trusted: Bool) raises LibError:
        _decide_and_check_state(self._state[], trusted)

    def import_theorems[S: TheoremSource](self, source: S, names: List[String]) raises LibError -> List[Fact]:
        """Import multiple theorems statement-only from a library source.

        The source declares their providers' closure and the whole class
        layer; the session decides and checks those rows, the class layer's
        coregularity taken from the library only when nothing but the core
        and the profile lies below the import (as the Store's import does).
        On any failure the workspace and the engine return to their state
        before the call, and nothing is registered.

        Parameters:
            S: Library source type.

        Args:
            source: Library source.
            names: Export names.

        Returns:
            The imported facts in order.

        Raises:
            LibError: `NO_MATCH` for a name the source does not resolve; `SHAPE` for a used name; `LIMIT` when the
                session's allowance runs out; `KERNEL` when the source fails or the kernel refuses a row.
        """
        _alive(self._state[])
        ref st = self._state[]
        for n in names:
            if n in st.tables.names:
                raise LibError(LibErrorKind.SHAPE, String("a fact named ", n, " is already registered"))
        var wanted: List[TheoremIdentity]
        _begin(st)
        try:
            wanted = source.resolve(names, st.budget)
        except e:
            var kind = LibErrorKind.LIMIT if _is_limit(e) else LibErrorKind.NO_MATCH
            raise _classified_error(e, kind, String("resolving the theorems: ", e))
        if len(wanted) != len(names):
            raise LibError(LibErrorKind.NO_MATCH, "the source resolved another number of names")
        var marks = self._start()
        var out = List[Fact]()
        try:
            var view = st.ws[][].view()
            # The trusted pass needs the import directly over the core and a recorded profile, nothing else: the profile
            # marker the session was opened with, matched against the bank (fail closed without one). Never inside a
            # transaction.
            var alone = (len(st.scopes) == 0 and st.tables.imports == 0 and st.profile_only
                         and view.top() == st.snapshot_seq and view.theory_mark() == view.top())
            st.engine.close_segment()
            var base = ImportBase(view, st.profile, st.engine.theory, st.tables.imported)
            var layer = source.declare(wanted, st.ws[][].writer(), base, st.budget)
            if len(layer.identities) != len(layer.decls):
                raise LibError(LibErrorKind.KERNEL, "a layer lists another number of identities than declarations")
            # The layer must list exactly the declarations written, in commit order: an unlisted one would be an
            # axiom without provenance.
            _ = st.ws[][].writer().publish()
            var first = marks.ws.counts[T_DECL]
            var end = st.ws[][].view().counts_at(st.ws[][].view().top())[T_DECL]
            if UInt32(len(layer.decls)) != end - first:
                raise LibError(LibErrorKind.KERNEL, "the layer does not list every declaration the source wrote")
            for i in range(len(layer.decls)):
                if layer.decls[i] != first + UInt32(i):
                    raise LibError(LibErrorKind.KERNEL, "the layer's declarations are not the rows written, in commit order")
            if len(layer.decls) > 0:
                # The layer is one segment over the session's theory, its declarations at positions 1 to n.
                if not layer.segment or layer.segment.value()[1] != UInt32(len(layer.decls)):
                    raise LibError(LibErrorKind.KERNEL, "the layer's segment does not hold its declarations")
                var v = st.ws[][].view()
                if v.segment_base(SegId(layer.segment.value()[0])).index != base.theory:
                    raise LibError(LibErrorKind.KERNEL, "the layer's segment does not extend the session's theory")
                for i in range(len(layer.decls)):
                    var row = v.decl(DeclId(layer.decls[i]))
                    if row.segment.index != layer.segment.value()[0] or row.position != UInt32(i + 1):
                        raise LibError(LibErrorKind.KERNEL, "a declaration of the layer is not at its position in the layer's segment")
            # The source's claim that its class layer is the library's whole layer in order decides the trusted pass
            # (ST9.8), as the Store's own import computes it; the session records that it was taken.
            var trusted = alone and layer.whole_layer_in_order
            var trusted_layer = String(layer.source, "|", layer.version) if trusted else String()
            self._decide_and_check(trusted)
            if layer.segment:
                # The session's later declarations follow the import's, as a later library version's do (ST7.2).
                st.engine.resume(layer.segment.value()[0], layer.segment.value()[1], st.work)
            for d in layer.decls:
                st.engine.adopt_declaration(d, st.work)
            var generation = st.epoch
            # Everything that can fail is read before the session's tables change.
            var ids = List[UInt32]()
            var statements = List[UInt32]()
            for i in range(len(names)):
                var d = layer.providers.get(wanted[i])
                if not d or d.value() >= end or (d.value() < first and not _imported(st, d.value())):
                    raise LibError(LibErrorKind.KERNEL, String("the source declared no provider of ", names[i]))
                ids.append(d.value())
                statements.append(st.engine.provided_statement(d.value(), st.work).index)
            var standin_of = Dict[Int, TheoremIdentity]()
            for item in layer.standins.items():
                if item.value < first or item.value >= end:
                    raise LibError(LibErrorKind.KERNEL, "a stand-in is not a declaration of the layer")
                standin_of[Int(item.value)] = item.key
            for i in range(len(layer.decls)):
                st.tables.imported[layer.identities[i]] = layer.decls[i]
                var key = Int(layer.decls[i])
                var who = standin_of.get(key)
                var identity = who.value() if who else layer.identities[i]
                st.tables.import_version[key] = layer.version
                st.import_names = None
                st.tables.import_identity[key] = identity
                st.tables.provenance[key] = _Provenance(DependencyClass.IMPORTED_STATEMENT,
                                                 String(layer.source, "|", layer.version, "|", identity), trusted_layer)
            for i in range(len(names)):
                st.tables.names[names[i]] = ids[i]
                out.append(Fact(self._state, generation, ids[i], statements[i]))
            st.tables.imports += 1
            if trusted:
                st.tables.trusted_layers.append(trusted_layer)
        except e:
            self._truncate(marks)
            raise _failed(st, e, String("importing theorems: ", e))
        return out^

    def import_theorem[S: TheoremSource](self, source: S, name: String) raises LibError -> Fact:
        """Import a single theorem statement-only from a library source.

        Parameters:
            S: Library source type.

        Args:
            source: Library source.
            name: Export name.

        Returns:
            The imported fact.

        Raises:
            LibError: On missing/invalid theorem or exhaustion.
        """
        _alive(self._state[])
        var names: List[String] = [name]
        var facts = self.import_theorems(source, names)
        return facts[0]

    def prove(self, name: String, var proof: UInt64) raises LibError -> Fact:
        """Declare a closed theorem from a workspace proof row.

        Args:
            name: Fresh theorem name.
            proof: Workspace proof row concluding a closed proposition.

        Returns:
            The declared theorem fact.

        Raises:
            LibError: `SHAPE` for a used name or a proof with hypotheses; `KERNEL` when the kernel refuses a row.
        """
        ref st = self._state[]
        if name in st.tables.names:
            raise LibError(LibErrorKind.SHAPE, String("a fact named ", name, " is already registered"))
        var marks = self._start()
        var out: Fact
        try:
            var d = _declare_theorem(st, name, proof)
            self._decide_and_check(False)
            var statement = st.engine.provided_statement(d, st.work)
            st.tables.origin[Int(d)] = _TheoremOrigin(UInt32(proof), NONE)
            st.tables.names[name] = d
            out = Fact(self._state, st.epoch, d, statement.index)
        except e:
            self._truncate(marks)
            raise _failed(st, e, String("declaring the theorem: ", e))
        return out

    def export(self, thm: Fact, name: String) raises LibError -> TheoremExport:
        """Export a theorem with its checked proof over its imports for library publication.

        Rows of the core prefix are cited by id, the profile's declarations
        by position, imported ones by identity and version; every other row
        of the closure is exported by content.

        Args:
            thm: Theorem declared in this session.
            name: Publication theorem name.

        Returns:
            The checked theorem export.

        Raises:
            LibError: `FORMAT` for a name that is neither a theorem name (dot-separated snake_case components, each
                `[a-z][a-z0-9_]*`, the first not `judgment`) nor a canonical `judgment.stmt.<sid>` with a sid of 64
                hex digits; `KERNEL` for a stale handle; `SHAPE` for an
                imported fact; `UNSUPPORTED` when the closure holds
                a declaration of the session's other than the theorem, or one of the snapshot outside the profile.
        """
        _alive(self._state[])
        if not _export_name(name):
            raise LibError(LibErrorKind.FORMAT, String("theorem name ", name, ": each dot-separated component must be ",
                                                       "snake_case, [a-z][a-z0-9_]*, the first not judgment; ",
                                                       "or judgment.stmt.<64 hex digits>"))
        _same(self._state, thm._state)
        _ = thm.declaration()
        ref st = self._state[]
        var origin = st.tables.origin.get(Int(thm._decl))
        if not origin:
            raise LibError(LibErrorKind.SHAPE, "only a theorem the session declared is exported")
        try:
            _ = st.ws[][].writer().publish()
            var x = _Exporter(st, name)
            var proof = x.ref_of(T_PROOF, origin.value().published)
            var view = st.ws[][].view()
            var d = DeclId(thm._decl)
            var statement = x.ref_of(T_NODE, view.decl_operand(d, 1))
            var pool = x.ref_of(T_POOL, view.decl(d).name.index)
            var fields: List[UInt64] = [pool, statement, proof]
            x.out.rows.append(ExportRow(UInt8(T_DECL), fields^))
            x.out.decl = export_ref(REF_OWN, UInt32(len(x.out.rows) - 1))
            x.out.statement = statement
            x.out.proof = proof
            return x^.take()
        except e:
            raise LibError(LibErrorKind.UNSUPPORTED, String("exporting the theorem: ", e))

    def prop_type(self) raises LibError -> TypeExpr:
        """Built-in proposition type `Prop`.

        Returns:
            The `Prop` type.

        Raises:
            LibError: On closed session or exhaustion.
        """
        _alive(self._state[])
        ref st = self._state[]
        st.fmt_charge(5)
        st.types.append(_DagTypeSyntax(st.ws[][].view().core().prop, String("Prop"), -1, -1, List[Int]()))
        return TypeExpr(self._state, st.epoch, len(st.types) - 1)

    def true_(self) raises LibError -> Expr:
        """Built-in truth constant `True`.

        Returns:
            `True`.

        Raises:
            LibError: On closed session or exhaustion.
        """
        return self._truth(True)

    def false_(self) raises LibError -> Expr:
        """Built-in falsehood constant `False`.

        Returns:
            `False`.

        Raises:
            LibError: On closed session or exhaustion.
        """
        return self._truth(False)

    def _truth(self, value: Bool, signature: UInt32 = NONE) raises LibError -> Expr:
        _alive(self._state[])
        ref st = self._state[]
        var label = String("True") if value else String("False")
        st.fmt_charge(UInt64(label.byte_length()) + 1)
        var kind = self.prop_type()
        var core = st.ws[][].view().core()
        var row = _atom_row(st, core.true_ if value else core.false_, label^, kind._row, signature=signature)
        return Expr(self._state, st.epoch, row)

    def declare_type(self, name: String) raises LibError -> TypeExpr:
        """Declare a nullary opaque type.

        Args:
            name: Fresh type name.

        Returns:
            The declared type.

        Raises:
            LibError: `SHAPE` for `Prop`; `KERNEL` for a used name or a refused row; `LIMIT`.
        """
        if name == "Prop":
            raise LibError(LibErrorKind.SHAPE, "Prop is reserved for the built-in proposition type")
        return self._type_atom(name, True)

    def import_type(self, name: String) raises LibError -> TypeExpr:
        """Import a nullary type declared in the snapshot or earlier imports.

        Args:
            name: Type name.

        Returns:
            The type handle.

        Raises:
            LibError: `NO_MATCH` for an unknown name; `KERNEL` for a type operator of arguments; `LIMIT`.
        """
        return self._type_atom(name, False)

    def _type_atom(self, name: String, declare: Bool) raises LibError -> TypeExpr:
        ref st = self._state[]
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        var marks = self._start()
        var kind = LibErrorKind.KERNEL
        try:
            var op = st.engine.type_operator(_pool(st, name), st.work)
            var known = op & UNKNOWN == 0
            if declare and known:
                raise LibError.from_kind(ErrorKind.NAME_CLASH, String("a type named ", name, " is already declared"))
            if not declare and not known:
                kind = LibErrorKind.NO_MATCH
                raise LibError(LibErrorKind.KERNEL, String("no type named ", name))
            var node = UInt32(st.engine.type_application(op, Span(List[UInt64]()), st.work))
            _settle(st)
            st.types.append(_DagTypeSyntax(node, name.copy(), -1, -1, List[Int]()))
            return TypeExpr(self._state, st.epoch, len(st.types) - 1)
        except e:
            raise _undone(st, marks, e, String("the type ", name, ": ", e), kind)

    def symbol(self, name: String, kind: TypeExpr, *, overloaded: Bool = False) raises LibError -> Expr:
        """Declare a constant of a concrete or generic type.

        Args:
            name: Fresh constant name.
            kind: Constant type.
            overloaded: Whether to declare an overloaded constant.

        Returns:
            The constant expression.

        Raises:
            LibError: `SHAPE` for `Prop` or a standard constant's name (declared at its own type); `KERNEL` for a used
                name, a stale type or a refused row; `LIMIT`.
        """
        if name == "Prop":
            raise LibError(LibErrorKind.SHAPE, "Prop is reserved for the built-in proposition type")
        _own(self._state, kind)
        return self._constant(name, Optional(kind._row), overloaded)

    def prop(self, name: String) raises LibError -> Expr:
        """Declare a constant of type `Prop`.

        Args:
            name: Fresh constant name.

        Returns:
            The proposition constant.

        Raises:
            LibError: As `symbol`.
        """
        return self.symbol(name, self.prop_type())

    def find(self, prefix: String = "", limit: Int = 20) raises LibError -> List[String]:
        """Find registered fact names matching a prefix.

        Args:
            prefix: Required prefix.
            limit: Maximum names returned.

        Returns:
            Sorted matching fact names.

        Raises:
            LibError: `SHAPE` for a closed session; `LIMIT` on exhaustion.
        """
        _alive(self._state[])
        if limit <= 0:
            return List[String]()
        ref st = self._state[]
        st.fmt_charge(UInt64(len(st.tables.names)) + 1)
        var found = List[String]()
        for item in st.tables.names.items():
            st.fmt_charge(UInt64(item.key.byte_length()) + 1)
            if item.key.startswith(prefix):
                _name_heap_charge(st, min(len(found) + 1, limit))
                _keep_name(found, item.key, limit)
        if st.prefix_facts:
            for item in st.prefix_facts.value().items():
                st.fmt_charge(UInt64(item.key.byte_length()) + 1)
                if item.key.startswith(prefix) and item.key not in st.tables.names:
                    _name_heap_charge(st, min(len(found) + 1, limit))
                    _keep_name(found, item.key, limit)
        # Only the least `limit` names survive; heap extraction sorts that prefix.
        for end in range(len(found) - 1, 0, -1):
            st.fmt_charge(1)
            _name_heap_charge(st, end)
            found.swap_elements(0, end)
            _name_sift(found, end)
        return found^

    def _admit_axiom(self, name: String, proposition: Expr, reason: String) raises LibError -> Fact:
        """Declare a labeled admission axiom and record its explanation atomically."""
        _alive(self._state[])
        ref st = self._state[]
        st.fmt_charge(UInt64(reason.byte_length()) + 2)
        if reason.byte_length() == 0:
            raise LibError(LibErrorKind.SHAPE, "an admission requires a nonempty explanation")
        var fact = self.axiom(name, proposition)
        st.tables.admitted[Int(fact._decl)] = reason
        return fact

    def import_symbol(self, name: String, type_args: List[TypeExpr] = List[TypeExpr]()) raises LibError -> Expr:
        """Import a constant declared in the snapshot, earlier imports, or this session.

        Args:
            name: Constant name.
            type_args: Explicit type arguments for polymorphic constants.

        Returns:
            The constant expression.

        Raises:
            LibError: `NO_MATCH` for an unknown name; `UNSUPPORTED` for a polymorphic constant without type arguments;
                `SHAPE` for a number of type arguments other than its parameters'; `KERNEL` for a
                stale or foreign handle or an instance the kernel refuses (one outside a parameter's sort); `LIMIT`.
        """
        if len(type_args) > 0:
            return _constant_at(self._state, name, type_args)
        return self._constant(name, None)

    def validate_type_arguments(self, types: List[TypeExpr]) raises LibError:
        """Validate that every type argument belongs to this live session.

        Ordinary session variables can occur alongside a proof's variables. Traversal reads the verified type DAG
        and charges the session allowance. A foreign owner, stale type, incompatible scopes or exhaustion raises
        its corresponding library error.

        Args:
            types: Type expressions to validate.

        Raises:
            LibError: On foreign or stale type handles, or exhaustion.
        """
        _ = _argument_scope(self._state, types)

    def _import_formal_overloaded(self, name: String) raises LibError -> Expr:
        # The declaration's own parameters, in stored order, are exactly the instance that
        # instance_definition accepts as its left-hand side. Read them from the verified declaration.
        ref st = self._state[]
        _alive(st)
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        var marks = self._start()
        var failure = LibErrorKind.KERNEL
        try:
            var head = st.engine.constant(_pool(st, name), st.work)
            if head & UNKNOWN != 0:
                failure = LibErrorKind.NO_MATCH
                raise LibError(LibErrorKind.KERNEL, String("no constant named ", name))
            var view = st.ws[][].verified_view()
            var d = view.head(HeadId(UInt32(head))).decl
            if d == NONE or view.decl_kind(DeclId(d)) != DECL_OVERLOADED_CONSTANT:
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, String(name, " is not an overloaded constant"))
            return self._formal_parameter(view, DeclId(d), HeadId(UInt32(head)), name.copy())
        except e:
            raise _undone(st, marks, e, String("reading the overloaded constant at its formal type: ", e), failure)

    def _formal_parameter(self, view: DagView, decl: DeclId, head: HeadId, var label: String) raises LibError -> Expr:
        ref st = self._state[]
        var count = Int(view.decl_operand(decl, 2))
        st.fmt_charge(UInt64(count))
        var parameters = List[NodeId](capacity=count)
        for i in range(count):
            parameters.append(view.decl_param(decl, i))
        var node = st.engine.w[].intern_node(head, 0, Span(parameters), st.work).index
        _ = _node_type(st, node)
        _settle(st)
        return Expr(self._state, st.epoch, _atom_row(st, node, label^))

    def parameter_formal(self, parameter: Declaration) raises LibError -> Expr:
        """Read an overloaded class parameter at its declaration's formal type parameters.

        Args:
            parameter: Live overloaded parameter declaration.

        Returns:
            The checked constant expression at its formal type parameters.

        Raises:
            LibError: `WRONG_KERNEL` for another session, `KERNEL` for a stale handle or a refused term,
                `SHAPE` for another declaration kind, or `LIMIT` for exhausted work.
        """
        _same(self._state, parameter._state)
        var decl = DeclId(parameter.declaration())
        ref st = self._state[]
        st.fmt_charge(1)
        var marks = self._start()
        var failure = LibErrorKind.KERNEL
        try:
            if _decl_kind(st, decl.index) != DECL_OVERLOADED_CONSTANT:
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, "the declaration is not an overloaded parameter")
            var view = st.ws[][].verified_view()
            var head = view.head_of(decl)
            if not head:
                raise LibError(LibErrorKind.KERNEL, "the parameter has no constant head")
            var name = PoolId(view.decl_operand(decl, 0))
            st.budget.charge(UInt64(view.pool_length(name)))
            return self._formal_parameter(view, decl, head.value(), _pool_string(view, name))
        except e:
            raise _undone(st, marks, e, String("reading the declared parameter at its formal type: ", e), failure)

    def _constant(self, name: String, kind: Optional[Int], overloaded: Bool = False) raises LibError -> Expr:
        ref st = self._state[]
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        var marks = self._start()
        var failure = LibErrorKind.KERNEL
        try:
            var pool = _pool(st, name)
            var c = st.engine.constant(pool, st.work)
            var known = c & UNKNOWN == 0
            var type: UInt32
            if kind:
                if known:
                    raise LibError.from_kind(ErrorKind.NAME_CLASH, String("a constant named ", name, " is already declared"))
                type = st.types[kind.value()].node
                if overloaded:
                    c = st.engine.overloaded_constant(pool, UInt64(type), st.work)
            else:
                if not known:
                    failure = LibErrorKind.NO_MATCH
                    raise LibError(LibErrorKind.KERNEL, String("no constant named ", name))
                var view = st.engine.w[].view()
                var d = view.head(HeadId(UInt32(c))).decl
                var k = view.decl_kind(DeclId(d)) if d != NONE else UInt8(0)
                # The type-parameter count: a Constant's operand 2, a Definition's operand 4 (K1.3).
                var params = UInt32(1)
                if d != NONE and (k == DECL_CONSTANT or k == DECL_OVERLOADED_CONSTANT):
                    params = view.decl_operand(DeclId(d), 2)
                elif d != NONE and k == DECL_DEFINITION:
                    params = view.decl_operand(DeclId(d), 4)
                if d == NONE or (k != DECL_CONSTANT and k != DECL_OVERLOADED_CONSTANT and k != DECL_DEFINITION) or params != 0:
                    failure = LibErrorKind.UNSUPPORTED
                    raise LibError(LibErrorKind.KERNEL, String("the constant ", name, " has type parameters or no declared type"))
                type = view.decl_operand(DeclId(d), 1)
            var node = UInt32(st.engine.constant_term(c, UInt64(type), st.work))
            if kind:
                # A name the engine knows a generic type for is declared at that type, not the one asked for.
                var v = st.engine.w[].view()
                var d = v.head(v.node(NodeId(node)).head).decl
                if d == NONE or v.decl_operand(DeclId(d), 1) != type:
                    failure = LibErrorKind.SHAPE
                    raise LibError(LibErrorKind.KERNEL, String("the name ", name, " is a standard constant's, of its own type"))
            _ = _node_type(st, node)
            _settle(st)
            var row = _atom_row(st, node, name.copy(), kind.value() if kind else -1)
            return Expr(self._state, st.epoch, row)
        except e:
            raise _undone(st, marks, e, String("the constant ", name, ": ", e), failure)

    def bound_var(self, name: String, kind: TypeExpr) raises LibError -> Expr:
        """Construct a bound variable for quantifiers and lambdas.

        An expression may mix it with fixed variables (`fix`): where it meets them, the session
        uses the variable's copy fixed on their chain (one per frame, under the same name), and binding the variable
        (`dag_lambda`, `forall`, `dag_exists`) binds its copies too, so the text and the bound term are as if
        the variable itself had been used. Fixed variables of sibling frames still cannot meet (`SHAPE`).

        The variable is a new local, distinct from every variable the session records: it is the
        construction engine's variable of `variant_e(kind, name)`, the first of `name`, `name′`, … that the engine
        holds no variable of, and `name` is its label. Names stay session-unique: a name is used until a truncation
        drops its variable.

        Args:
            name: Variable name.
            kind: Variable type.

        Returns:
            The bound variable expression.

        Raises:
            LibError: `SHAPE` for a used or reserved name (one that begins with `·`); `KERNEL` for a stale type;
                `LIMIT`.
        """
        _own(self._state, kind)
        _refuse_reserved(name)
        ref st = self._state[]
        if name in st.tables.bound_names:
            raise LibError(LibErrorKind.SHAPE, String("a variable named ", name, " was already created"))
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        var marks = self._start()
        try:
            var type_node = st.types[kind._row].node
            var local = UInt32(st.engine.variable(_variant_e(st, type_node, name), UInt64(type_node), st.work))
            var node = UInt32(st.engine.variable_term(UInt64(local), st.work))
            _settle(st)
            var row = _atom_row(st, node, name.copy(), kind._row, local)
            st.tables.bound_names[name] = row
            _record(st, local, row)
            return Expr(self._state, st.epoch, row)
        except e:
            raise _undone(st, marks, e, String("the variable ", name, ": ", e))

    def import_fact(self, name: String) raises LibError -> Fact:
        """Import an axiom, theorem, or definition equation by name.

        Its statement is authored from the stored one when first needed (by this call, `cite` or `use`): the
        connectives, equality and quantifiers in their authored forms, constants under their names, bound variables
        under fresh names. The fact is the snapshot's, so it stays valid across the session's rollbacks (G6). A name
        the snapshot does not hold is looked up among the declarations the session imported statement-only
        (`import_theorem(s)`, their signature closure included); such a fact is the session's, at its generation.

        Args:
            name: Fact name.

        Returns:
            The fact handle.

        Raises:
            LibError: `NO_MATCH` for a name no axiom, theorem or definition of the snapshot has; `UNSUPPORTED` for a
                statement the session cannot author (a let, a class predicate's head, a free local, or a statement
                stored before an ACU declaration whose canonical form no longer rebuilds it), or for a name the snapshot
                gives a fact of another kind (a type definition's); `SHAPE` for a name the session registered for another
                fact; `KERNEL` for an unreadable snapshot; `LIMIT`. A name the snapshot declares twice resolves to the later
                declaration; a name the snapshot gives a fact (a library's theorem name) resolves to that fact first. A bare
                statement identity (64 hexadecimal digits) is not a name: a library statement's canonical name is
                `judgment.stmt.<sid>`.
        """
        _alive(self._state[])
        ref st = self._state[]
        var d = _snapshot_decl(st, name, "importing the fact: ")
        # A name registered for another fact is refused before anything is authored (G9).
        var known = st.tables.names.get(name)
        if known and known.value() != d:
            raise LibError(LibErrorKind.SHAPE, "a fact with this name is already registered")
        _ensure_authored(self._state, d, 0)
        # An axiom's or a theorem's declaration of the snapshot is the snapshot's own row: the fact handle is issued at
        # generation 0 over its immutable stored statement (`decl_operand(d, 1)`), below every transaction and
        # truncation, so it stays valid whatever the session does (even if `_ensure_authored` interned a fresh
        # ACU-canonical node at `st.epoch`). A definition's equation may be a node the session made (its defining row's
        # conclusion), and a statement-only import is the session's own declaration: their handles have the session's
        # generation.
        var row = st.tables.fact_rows.get(_fact_key(d, 0))
        if not row:
            raise LibError(LibErrorKind.UNSUPPORTED, "importing the fact: no statement to author")
        var generation = st.epoch
        var statement = st.syntax[row.value()].node
        try:
            var view = st.ws[][].view()
            if view.decl_kind(DeclId(d)) != DECL_DEFINITION and d < view.counts_at(st.snapshot_seq)[T_DECL]:
                generation = 0
                statement = view.decl_operand(DeclId(d), 1)
        except e:
            raise _kernel_error("importing the fact: ", e)
        # Registered under its name: `fact(name)` finds it, and the
        # session's registered facts list it in import order. Importing it again returns it.
        if not known:
            st.tables.names[name] = d
        return Fact(self._state, generation, d, statement)

    def snapshot_fact(self, name: String) raises LibError -> Fact:
        """Look up a fact declared in this session's immutable base snapshot.

        An axiom's or a theorem's handle is at generation 0 over its stored statement, which is the snapshot's own
        row; a definition's equation is its defining row's conclusion at the session's signature, made in the session
        as an operation, at the session's generation, as `import_fact` issues them. A declaration the session imported
        statement-only (`import_theorem(s)`, its signature closure included) is found by name too, at the session's
        generation: a rollback can drop it.

        Args:
            name: Fact name in the base snapshot.

        Returns:
            The checked snapshot fact.

        Raises:
            LibError: `NO_MATCH` for a name no axiom, theorem or definition of the snapshot has; `UNSUPPORTED` for a
                name the snapshot gives a fact of another kind (a type definition's); `KERNEL` for an unreadable
                snapshot; `LIMIT`. A name the snapshot declares twice resolves to the later declaration; a name the
                snapshot gives a fact (a library's theorem name) resolves to that fact first.
        """
        _alive(self._state[])
        ref st = self._state[]
        var d = _snapshot_decl(st, name, "the snapshot's fact: ")
        return _snapshot_fact_at(self._state, d)

    def snapshot_declares(self, declaration: UInt32) raises LibError -> Bool:
        """Report whether a declaration id lies within this session's base snapshot.

        Args:
            declaration: Declaration index to test.

        Returns:
            True when declared in the base snapshot.

        Raises:
            LibError: `KERNEL` for an unreadable workspace.
        """
        _alive(self._state[])
        ref st = self._state[]
        try:
            return declaration < st.ws[][].view().counts_at(st.snapshot_seq)[T_DECL]
        except e:
            raise _kernel_error("reading the snapshot: ", e)

    def fact(self, name: String) raises LibError -> Fact:
        """Look up a registered or snapshot fact by name.

        Args:
            name: Fact name.

        Returns:
            The fact handle.

        Raises:
            LibError: `NO_MATCH` for an unknown name; `KERNEL` for a stale one; what `snapshot_fact` raises.
        """
        _alive(self._state[])
        ref st = self._state[]
        var d = st.tables.names.get(name)
        if not d:
            return self.snapshot_fact(name)
        # A snapshot's fact registered by `import_fact` (the snapshot's fact of the name) reads as the snapshot's, as
        # before its registration; a name the session registered for its own fact reads as it always did.
        # A name registered for a declaration below the snapshot boundary is a snapshot fact (`import_fact` registers
        # it, under its name or an alias), read as `snapshot_fact` reads it. Deciding by the declaration's position
        # needs no lookup of the name.
        var imported: Bool
        try:
            imported = d.value() < st.ws[][].view().counts_at(st.snapshot_seq)[T_DECL]
        except e:
            raise _kernel_error("reading the fact: ", e)
        if imported:
            # The registered declaration itself: the name may be shadowed in the snapshot (a later declaration of it,
            # or an alias registration), so it is not resolved again.
            return _snapshot_fact_at(self._state, d.value())
        var definition: Bool
        try:
            definition = st.ws[][].view().decl_kind(DeclId(d.value())) == DECL_DEFINITION
        except e:
            raise _kernel_error("reading the fact: ", e)
        if definition:
            # A definition's equation as its defining row concludes it at the session's signature, not the equation
            # recorded when it was made.
            var f = Fact(self._state, st.epoch, d.value(), _definition_equation(self._state, d.value()))
            _ = f.declaration()
            return f
        try:
            var statement = st.engine.provided_statement(d.value(), st.work)
            # A registered name's row is live: every truncation since it was registered dropped only rows above it.
            var f = Fact(self._state, st.epoch, d.value(), statement.index)
            var origin = st.tables.origin.get(Int(d.value()))
            if origin and origin.value().captured != NONE:
                f._captured = True
                f._statement = st.ws[][].verified_view().proof_conclusion_of(ProofId(origin.value().captured)).index
            _ = f.declaration()
            return f
        except e:
            raise _kernel_error("reading the fact: ", e)

    # Natural-deduction frames and steps, and the sequent rules. Every step checks its operands' handles (G6),
    # commits one proof row through the engine, builds its statement's authored syntax from its premises',
    # requires the two to agree, and decides and checks the rows; a failure
    # truncates the workspace and the engine to their marks (G9).

    def _premise(self, step: Step) raises LibError:
        _own(self._state, step)

    def _premise_row(self, step: Step) raises LibError -> ProofRow:
        self._premise(step)
        try:
            return self._state[].ws[][].verified_view().proof(ProofId(step._proof))
        except e:
            raise _kernel_error("reading the premise's construction site: ", e)

    def require_expression_signature(self, frame: Frame, expression: Expr) raises LibError:
        """Verify that `expression` is valid under `frame`'s canonical signature.

        Args:
            frame: Target frame.
            expression: Expression to check.

        Raises:
            LibError: SHAPE for a later signature, WRONG_KERNEL for a foreign handle,
                KERNEL for stale or unreadable rows, or LIMIT for exhausted work.
        """
        self._frame(frame, -1, "")
        self._operand(expression)
        ref st = self._state[]
        st.fmt_charge(1)
        var signature = TheoryId(st.syntax[expression._row].signature)
        var visible: Bool
        try:
            var view = st.ws[][].verified_view()
            var theory = view.context(CtxId(frame._context)).theory
            # Authored rows and the current constructor share a monotone history. An earlier frame needs exact
            # version-vector inclusion, including if this row and an older row normalize to the same node.
            visible = theory.index == st.engine.theory or _scope_theory(view, signature, theory, None, st.budget)
        except e:
            if e.kind == BankErrorKind.LIMIT:
                raise _classified_error(e, LibErrorKind.LIMIT, String(e))
            raise _kernel_error("reading the expression's canonical signature: ", e)
        if not visible:
            raise LibError(LibErrorKind.SHAPE, "authored expression requires a later canonical signature")

    def _site_signature(self, frame: Frame) raises LibError -> UInt32:
        self._frame(frame, -1, "")
        self._state[].fmt_charge(1)
        try:
            return _context_signature(self._state[], frame._context)
        except e:
            raise _kernel_error("reading the captured frame signature: ", e)

    def equal_at(self, frame: Frame, left: Expr, right: Expr) raises LibError -> Expr:
        """Construct an equality `left = right` at `frame`'s canonical signature.

        Args:
            frame: Authenticated frame.
            left: Left-hand expression.
            right: Right-hand expression.

        Returns:
            The checked equality proposition.

        Raises:
            LibError: On type/signature mismatch or exhaustion.
        """
        self.require_expression_signature(frame, left)
        self.require_expression_signature(frame, right)
        return _run_expr(self._state, _OP_EQ, left._row, [right._row], String("="), -1, self._site_signature(frame))

    def apply_at(self, frame: Frame, function: Expr, arguments: List[Expr]) raises LibError -> Expr:
        """Construct an application at `frame`'s canonical signature.

        Args:
            frame: Authenticated frame.
            function: Function expression.
            arguments: Argument expressions.

        Returns:
            The checked application expression.

        Raises:
            LibError: On type/signature mismatch or exhaustion.
        """
        self.require_expression_signature(frame, function)
        if len(arguments) == 0:
            return function
        self._state[].fmt_charge(UInt64(len(arguments)))
        var rows = List[Int](capacity=len(arguments))
        for arg in arguments:
            self.require_expression_signature(frame, arg)
            rows.append(arg._row)
        return _run_expr(self._state, _OP_APPLY, function._row, rows^, String(), -1, self._site_signature(frame))

    def lambda_at(self, frame: Frame, variable: Expr, body: Expr) raises LibError -> Expr:
        """Abstract `variable` over `body` at `frame`'s canonical signature.

        Args:
            frame: Authenticated frame.
            variable: Bound variable expression.
            body: Lambda body expression.

        Returns:
            The checked lambda expression.

        Raises:
            LibError: On invalid variable, signature mismatch, or exhaustion.
        """
        self.require_expression_signature(frame, variable)
        self.require_expression_signature(frame, body)
        return _run_expr(self._state, _OP_LAMBDA, body._row, [], String("λ"), variable._row, self._site_signature(frame))

    def replace_positions_at(self, frame: Frame, source: Expr, original: Expr,
                             replacement: Expr, positions: List[List[Int]]) raises LibError -> Expr:
        """Replace occurrences of `original` by `replacement` at canonical paths of `source` under `frame`.

        Interprets every path on `source`'s original canonical node (including under binders), rejects
        negative, duplicate, overlapping, out-of-bounds, and type-slot paths, checks that each selected
        occurrence equals `original` exactly (rejecting bound-open occurrences), preserves distinct
        occurrences of shared subterms, rebuilds under `frame`'s canonical signature using checked kernel
        constructors, and retains authored hidden-parameter provenance from the inputs.

        Args:
            frame: Authenticated occurrence frame.
            source: Canonical source expression.
            original: Closed term expected at every selected occurrence.
            replacement: Replacement term of the same type.
            positions: Distinct, nonoverlapping canonical slot paths.

        Returns:
            Rebuilt expression at `frame`'s canonical signature.

        Raises:
            LibError: `WRONG_KERNEL` for foreign handles; `KERNEL` for stale handles, scope violations,
                or mismatched replacement types; `SHAPE` for invalid/overlapping/non-matching paths,
                non-canonical source, or unavailable declarations/signatures; `LIMIT` on exhaustion.
        """
        self.require_expression_signature(frame, source)
        self.require_expression_signature(frame, original)
        self.require_expression_signature(frame, replacement)
        var sig = self._site_signature(frame)
        ref st = self._state[]
        var marks = self._marks()
        try:
            _node_usable_at_frame(st, frame._context, st.syntax[source._row].node)
            _node_usable_at_frame(st, frame._context, st.syntax[original._row].node)
            _node_usable_at_frame(st, frame._context, st.syntax[replacement._row].node)
            _begin(st)
            var source_node = st.syntax[source._row].node
            var original_node = st.syntax[original._row].node
            var replacement_node = st.syntax[replacement._row].node
            if st.engine.canonical_node(source_node, sig, st.work) != source_node:
                raise LibError(LibErrorKind.SHAPE, "SHAPE: positional input must be canonical in the occurrence theory")
            var orig_ty = st.engine.term_type(UInt64(original_node), st.work, sig)
            var repl_ty = st.engine.term_type(UInt64(replacement_node), st.work, sig)
            if orig_ty != repl_ty:
                raise LibError.from_kind(ErrorKind.ILL_TYPED, "ILL_TYPED: positional replacement has the wrong type")
            if len(positions) == 0:
                _settle(st)
                return source
            var rebuilt = _canon_replace_positions(st, frame._context, sig, source_node, original_node,
                                                   replacement_node, positions)
            _settle(st)
            var def_args = _collect_definition_args(st, [source._row, replacement._row])
            var row = _atom_row(st, rebuilt, String("…"), signature=sig)
            _attach_definition_args(st, row, def_args^)
            return Expr(self._state, st.epoch, row)
        except e:
            _rollback(st, marks)
            if e.kind == LibErrorKind.SHAPE:
                raise e^
            raise _failed(st, e, String("replacing canonical positions: ", e))

    def _require_step_scope(self, step: Step, frame: Frame) raises LibError:
        # Authenticate both handles before comparing their lexical and theory scope. A failed inclusion is
        # an authoring shape error; a read failure and an exhausted session retain their distinct error kinds.
        self._premise(step)
        self._frame(frame, -1, "")
        ref st = self._state[]
        var visible: Bool
        try:
            var view = st.ws[][].verified_view()
            var prefix = view.counts_at(st.snapshot_seq)[T_DECL]
            visible = _scope_step(view, ProofId(step._proof), CtxId(frame._context), prefix, st.budget)
        except e:
            if e.kind == BankErrorKind.LIMIT:
                raise _classified_error(e, LibErrorKind.LIMIT, String(e))
            raise _kernel_error("reading the premise's scope: ", e)
        if not visible:
            raise LibError(LibErrorKind.SHAPE, "the target must extend the premise's context")

    def _frame(self, frame: Frame, kind: Int, what: StaticString) raises LibError:
        _own(self._state, frame)
        if kind >= 0 and frame._kind != kind:
            raise LibError(LibErrorKind.SHAPE, String(what))

    def _refresh_context(self, frame: Frame, mut rebases: Dict[UInt32, UInt32]) raises LibError -> UInt32:
        # Refresh a proof construction site, retaining the original fix/assume identities on its chain (TD1.7).
        # The caller settles the batch before installing any of its frames.
        self._frame(frame, -1, "")
        ref st = self._state[]
        var at = frame._context
        var found = rebases.get(at)
        if not found:
            if self._site_signature(frame) != st.engine.sig:
                raise LibError(LibErrorKind.SHAPE, "refresh cannot change the proof's canonical signature")
            var view = st.ws[][].verified_view()
            var allowed: Bool
            var current = TheoryId(st.engine.theory)
            try:
                var source = view.context(CtxId(at)).theory
                allowed = _scope_theory(view, source, current, None, st.budget)
                if allowed and source.index != current.index:
                    var entry = CtxId(at)
                    var row = view.context(entry)
                    while entry.index != 0 and row.entry_kind == 0:
                        st.budget.charge(1)
                        entry = row.parent
                        row = view.context(entry)
                    at = st.engine.w[].intern_context(entry, current, row.sorts).index
            except e:
                raise _failed(st, e, String("rebasing the proof frame: ", e))
            if not allowed:
                raise LibError(LibErrorKind.SHAPE, "the current theory does not include the proof frame")
            rebases[frame._context] = at
        else:
            at = found.value()
        return at

    def _operand(self, e: Expr) raises LibError:
        _own(self._state, e)

    def _equation(self, step: Step) raises LibError:
        if not _infix(self._state[], step._row, "="):
            raise LibError(LibErrorKind.SHAPE, "the step's statement is not authored as an equation")

    def root(self) raises LibError -> Frame:
        """Unconditional empty root frame rebased to the current theory.

        Used explicitly for theorem construction and export even when a session has selected a default frame with
        ambient hypotheses (e.g. Scalar's finite hypotheses).

        Returns:
            The empty root frame.

        Raises:
            LibError: `SHAPE` for a closed session; `KERNEL` for a refused row; `LIMIT`.
        """
        _alive(self._state[])
        ref st = self._state[]
        var marks = self._start()
        try:
            var c = _base_context(st)
            return Frame(self._state, st.epoch, c, _FRAME_BASE, -1, False, False)
        except e:
            raise _undone(st, marks, e, String("the root frame: ", e))

    def select_default_frame(self, frame: Frame) raises LibError:
        """Nominate a checked frame as the default returned by `base()`.

        Preserves the order and exact identities of the frame's hypotheses across ordinary theory extensions,
        checkpoints/restores, retained transaction commits, and fork/merge. `root()` remains the explicit
        unconditional empty root for theorem construction and export.

        Args:
            frame: Live checked frame at the current canonical signature.

        Raises:
            LibError: `WRONG_KERNEL` for a foreign frame; `KERNEL` for a stale frame; `SHAPE` for a closed session
                or a frame from another canonical signature; `LIMIT` on exhaustion (leaving the selection unchanged).
        """
        _alive(self._state[])
        self._frame(frame, -1, "")
        var sig = self._site_signature(frame)
        ref st = self._state[]
        st.fmt_charge(1)
        if sig != st.engine.sig:
            raise LibError(LibErrorKind.SHAPE, "the default frame requires the session's current canonical signature")
        st.tables.default_frame = frame._context
        st.tables.default_frame_sig = sig

    def base(self) raises LibError -> Frame:
        """Default base frame (selected default frame if nominated, else `root()`).

        It is not the engine's top, which carries the fix frames of `bound_var` and `variable` and the rebases of
        declarations: on an ordinary session, a derivation over `base()` cites none of them and exports cleanly.

        Returns:
            The base frame.

        Raises:
            LibError: `SHAPE` if the canonical signature changed after a default frame was selected, or if the
                session is closed; `KERNEL` for a refused row; `LIMIT`.
        """
        _alive(self._state[])
        ref st = self._state[]
        if st.tables.default_frame == NONE:
            return self.root()
        st.fmt_charge(2)
        if st.engine.sig != st.tables.default_frame_sig:
            raise LibError(LibErrorKind.SHAPE, "the default frame requires its original canonical signature")
        var marks = self._start()
        try:
            var c = _rebase_default_frame(st)
            return Frame(self._state, st.epoch, c, _FRAME_BASE, -1, False, False)
        except e:
            raise _undone(st, marks, e, String("the base frame: ", e))

    def fix(self, frame: Frame, name: String, kind: TypeExpr) raises LibError -> Tuple[Frame, Expr]:
        """Extend a frame with a fixed variable, or return the variable this session fixed with that name, frame and
        type.

        The variable is a local over `frame`, distinct from every variable the session records over it: its
        key is `(frame, type, variant(name))`, and `name` is its label. A second call with the same name, frame and
        type returns the frame and the expression of the first.

        Args:
            frame: Parent frame.
            name: The variable's name: one the session has not used, or one it fixed over `frame` at `kind`.
            kind: Variable type.

        Returns:
            `(extended_frame, variable_expr)`.

        Raises:
            LibError: `SHAPE` for a reserved name (one that begins with `·`) or a name the session used for another
                variable; `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        var signature = self._site_signature(frame)
        _own(self._state, kind)
        _refuse_reserved(name)
        ref st = self._state[]
        var type_node = st.types[kind._row].node
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        if name in st.tables.bound_names:
            var held = self._held_fix(name, frame._context, type_node)
            if held:
                var g = st.epoch
                return (Frame(self._state, g, held.value()[0], _FRAME_FIX, held.value()[1], True, frame._local),
                        Expr(self._state, g, held.value()[1]))
            raise LibError(LibErrorKind.SHAPE, String("a variable named ", name, " was already created"))
        var marks = self._start()
        try:
            var local_name = _variant_r(st, frame._context, type_node, name)
            var fx = st.engine.nd_fix(frame._context, local_name, UInt64(type_node), st.work)
            var node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
            _settle(st)
            var row = _atom_row(st, node, name.copy(), kind._row, fx[0], signature=signature)
            st.tables.bound_names[name] = row
            _record(st, fx[0], row)
            var g = st.epoch
            return (Frame(self._state, g, fx[1], _FRAME_FIX, row, True, frame._local), Expr(self._state, g, row))
        except e:
            raise _undone(st, marks, e, String("fixing ", name, ": ", e))

    def _held_fix(self, name: String, parent: UInt32, type: UInt32) raises LibError -> Optional[Tuple[UInt32, Int]]:
        # The variable the session holds under `name` when its local's binding site is `(parent, type, ·)`: its fix
        # frame and its atom row (section 8, item 1); none otherwise.
        ref st = self._state[]
        var known = st.tables.bound_names.get(name)
        if not known:
            return None
        var row = known.value()
        var local = st.syntax[row].local
        # Only a variable the session records is returned: a helper's label (`_fix_internal`) names a reserved,
        # unrecorded local, which `fix` never hands out (section 8, item 1).
        if local == NONE or Int(local) not in st.tables.recorded:
            return None
        try:
            var view = st.engine.w[].view()
            var site = view.local(LocalId(local))
            if site.parent.index != parent or site.type.index != type:
                return None
            var fixed = view.local_frame(LocalId(local))
            if not fixed:
                return None
            return (fixed.value().index, row)
        except e:
            raise _kernel_error("reading the session's variable: ", e)

    def _fix_internal(self, frame: Frame, label: String, local_name: String, kind: TypeExpr,
                      mut held: Dict[Int, Int]) raises LibError -> Tuple[Frame, Expr]:
        """Internal: fix a helper's variable (D10). Not public API; its callers are the shell's own helpers (the
        derived rules' `_dag_derived._fresh_fix`, `_dag_arithmetic`'s subtraction, `_dag_arith_pow`'s power base, and
        `Class`'s definition laws), Scalar's `_DagProofs.fix` and judgment_nat's `_Fresh.fix`.

        Its label is a session name, as `fix` records one, and its local is fixed over `frame` under
        `variant(frame, kind, local_name, held)`: `local_name` is reserved and `held` holds the locals the helper has
        fixed (its `H(F)`), which the new local joins. The session does not record it as its own variable, so two
        helpers with equal `held` that fix one binding site share the local.

        Args:
            frame: The frame to extend.
            label: The variable's label: a session name the session has not used.
            local_name: The local's name: a reserved name (one that begins with `·`).
            kind: The variable's type.
            held: The helper's `H(F)`, local → atom row; the new local joins it.

        Returns:
            `(extended_frame, variable_expr)`.

        Raises:
            LibError: `SHAPE` for a used or reserved label (which a helper's retry loop reads) or a local name that
                is not reserved; `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        if not _reserved(local_name):
            raise LibError(LibErrorKind.SHAPE, String("a helper's local name must be reserved: ", local_name))
        var signature = self._site_signature(frame)
        _own(self._state, kind)
        _refuse_reserved(label)
        ref st = self._state[]
        if label in st.tables.bound_names:
            raise LibError(LibErrorKind.SHAPE, String("a variable named ", label, " was already created"))
        st.fmt_charge(UInt64(label.byte_length()) + UInt64(local_name.byte_length()) + 1)
        var type_node = st.types[kind._row].node
        var marks = self._start()
        try:
            var name = _variant(st, frame._context, type_node, local_name, held)
            var fx = st.engine.nd_fix(frame._context, name, UInt64(type_node), st.work)
            var node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
            _settle(st)
            var row = _atom_row(st, node, label.copy(), kind._row, fx[0], signature=signature)
            st.tables.bound_names[label] = row
            _record_in(held, fx[0], row)
            var g = st.epoch
            return (Frame(self._state, g, fx[1], _FRAME_FIX, row, True, frame._local), Expr(self._state, g, row))
        except e:
            raise _undone(st, marks, e, String("fixing ", label, ": ", e))

    def _bound_var_internal(self, label: String, local_name: String, kind: TypeExpr) raises LibError -> Expr:
        """Internal: make a helper's syntax variable (D10). Not public API; its callers are the shell's derived rules
        (`_dag_derived._fresh_var`), Scalar's `_Fresh` and judgment_nat's `_Fresh.var_`.

        Its label is a session name, as `bound_var` records one, and its local is the construction engine's variable
        of `variant_e(kind, local_name)`, a new local.

        Args:
            label: The variable's label: a session name the session has not used.
            local_name: The base of the local's name: a reserved name (one that begins with `·`).
            kind: The variable's type.

        Returns:
            The variable.

        Raises:
            LibError: `SHAPE` for a used or reserved label or a local name that is not reserved; `KERNEL` for a stale
                type; `LIMIT`.
        """
        if not _reserved(local_name):
            raise LibError(LibErrorKind.SHAPE, String("a helper's local name must be reserved: ", local_name))
        _own(self._state, kind)
        _refuse_reserved(label)
        ref st = self._state[]
        if label in st.tables.bound_names:
            raise LibError(LibErrorKind.SHAPE, String("a variable named ", label, " was already created"))
        st.fmt_charge(UInt64(label.byte_length()) + UInt64(local_name.byte_length()) + 1)
        var marks = self._start()
        try:
            var type_node = st.types[kind._row].node
            var local = UInt32(st.engine.variable(_variant_e(st, type_node, local_name), UInt64(type_node),
                                                  st.work))
            var node = UInt32(st.engine.variable_term(UInt64(local), st.work))
            _settle(st)
            var row = _atom_row(st, node, label.copy(), kind._row, local)
            st.tables.bound_names[label] = row
            return Expr(self._state, st.epoch, row)
        except e:
            raise _undone(st, marks, e, String("the variable ", label, ": ", e))

    def assume(self, frame: Frame, proposition: Expr, name: String = "") raises LibError -> Frame:
        """Extend a frame with an assumption.

        Args:
            frame: Parent frame.
            proposition: Assumed proposition.
            name: Optional display label.

        Returns:
            The assumption frame.

        Raises:
            LibError: `KERNEL` for a term that is not a proposition, a stale handle
                or a refused row; `LIMIT`.
        """
        self._frame(frame, -1, "")
        self._operand(proposition)
        ref st = self._state[]
        var marks = self._start()
        try:
            var node = st.syntax[proposition._row].node
            if _node_type(st, node) != st.ws[][].view().core().prop:
                raise LibError(LibErrorKind.KERNEL, "an assumption is a proposition")
            var f = st.engine.nd_assume(frame._context, UInt64(node), st.work)
            _settle(st)
            # One proposition over one frame is one assume frame (TD1.7): its authored row is the least (D11).
            _keep_least(st.tables.frame_rows, Int(f), proposition._row)
            return Frame(self._state, st.epoch, f, _FRAME_ASSUME, proposition._row, True, frame._local,
                            name)
        except e:
            raise _undone(st, marks, e, String("assuming: ", e))

    def register_claim(self, frame: Frame, proposition: Expr, query: String, decider: String,
                       version: String) raises LibError:
        """Record an external decider claim at `frame` for `proposition`.

        Args:
            frame: Frame at which the claim holds.
            proposition: Claimed proposition.
            query: Decider query string.
            decider: Decider identifier.
            version: Decider version string.

        Raises:
            LibError: `SHAPE` for another frame or another proposition than the frame's assumption; `FORMAT` for a
                claim of the same decider on the frame with another query or version; `KERNEL` for a stale handle; `WRONG_KERNEL` for another session's;
                `LIMIT`. Failure leaves the table as it was.
        """
        self._frame(frame, _FRAME_ASSUME, "a claim is registered on an assume frame")
        self._operand(proposition)
        ref st = self._state[]
        st.fmt_charge(_claim_size(query, decider, version))
        if st.syntax[frame._row].node != st.syntax[proposition._row].node:
            raise LibError(LibErrorKind.SHAPE, "external claim differs from its hypothesis")
        # Claims are keyed by frame and decider (D11): another decider's claim on the frame is added; the same claim
        # again changes nothing.
        var key = Int(frame._context)
        var claims = st.tables.claims.get(key).value().copy() if key in st.tables.claims else List[_DagClaim]()
        if _add_claim(claims, _DagClaim(query, decider, version)):
            st.tables.claims[key] = claims^

    def hypothesis(self, assumed: Frame) raises LibError -> Step:
        """Read the hypothesis step introduced by an assumption frame.

        Args:
            assumed: Assumption frame.

        Returns:
            Checked hypothesis step.

        Raises:
            LibError: `SHAPE` for another frame; `KERNEL` for a stale handle, a frame that does not extend the
                assumption's, or a refused row; `LIMIT`.
        """
        return self._hypothesis(assumed)

    def hypothesis(self, assumed: Frame, at: Frame) raises LibError -> Step:
        """Read an assumption frame's hypothesis at an extending frame.

        Args:
            assumed: Assumption frame.
            at: Extending frame.

        Returns:
            Checked hypothesis step at `at`.

        Raises:
            LibError: `SHAPE` for another frame; `KERNEL` for a stale handle, a frame that does not extend the
                assumption's, or a refused row; `LIMIT`.
        """
        return self._hypothesis(assumed, at)

    def _hypothesis(self, frame: Frame, at: Optional[Frame] = None) raises LibError -> Step:
        # The assumption of an assume frame, under it or under `at`, which must extend it.
        self._frame(frame, _FRAME_ASSUME, "hypothesis takes an assume frame")
        var site = frame
        if at:
            site = at.value()
            self._frame(site, -1, "")
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(site._context), UInt64(frame._context)], st.work, at=site._context)
            return _pending_step(state, p, frame._row, _hyp_rows(st, p, List[Int]()), site._local, frame._name)
        return _operation[Step](self._state, "the hypothesis: ", build)

    def truth(self, frame: Frame) raises LibError -> Step:
        """Prove `True` at a frame.

        Args:
            frame: Target frame.

        Returns:
            Checked step concluding `True`.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        self._frame(frame, -1, "")
        var kind = self.prop_type()
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_TRUTH, [UInt64(frame._context)], st.work, at=frame._context)
            var proof = st.engine.w[].view().proof(ProofId(p))
            st.budget.charge(5)
            var row = _atom_row(st, proof.conclusion.index, "True", kind._row, signature=proof.signature.index)
            return _pending_step(state, p, row, _hyp_rows(st, p, List[Int]()), frame._local)
        return _operation[Step](self._state, "truth: ", build)

    def imp_intro(self, frame: Frame, step: Step) raises LibError -> Step:
        """Discharge an assumption frame into an implication.

        Args:
            frame: Assumption frame.
            step: Consequent step.

        Returns:
            Checked implication step.

        Raises:
            LibError: `SHAPE` for another frame; `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        self._frame(frame, _FRAME_ASSUME, "→-introduction discharges an assume frame")
        var source = self._premise_row(step)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(frame._context), UInt64(step._proof)], st.work, at=source.context.index)
            var row = _build_expr(st, _OP_IMP, frame._row, [step._row], String("→"), -1, source.signature.index)
            return _pending_step(state, p, row, _hyp_rows(st, p, _sources(step)), frame._parent_local)
        return _operation[Step](self._state, "→-introduction: ", build)

    def imp_elim(self, implication: Step, antecedent: Step) raises LibError -> Step:
        """Apply modus ponens.

        Args:
            implication: `φ → ψ`.
            antecedent: `φ`.

        Returns:
            `ψ`.

        Raises:
            LibError: `SHAPE` for an implication not authored as one; `KERNEL` for a stale handle or a refused row;
                `LIMIT`.
        """
        var source = self._premise_row(implication)
        self._premise(antecedent)
        ref st = self._state[]
        if not _infix(st, implication._row, "→"):
            raise LibError(LibErrorKind.SHAPE, "the step's statement is not authored as an implication")
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_IMP_ELIM, [UInt64(implication._proof), UInt64(antecedent._proof)], st.work, at=source.context.index)
            var sources = _sources(implication)
            sources.extend(_sources(antecedent))
            return _pending_step(state, p, st.syntax[implication._row].args[1], _hyp_rows(st, p, sources),
                           implication._local or antecedent._local)
        return _operation[Step](self._state, "→-elimination: ", build)

    def and_intro(self, left: Step, right: Step) raises LibError -> Step:
        """Introduce a conjunction.

        Args:
            left: `φ`.
            right: `ψ`.

        Returns:
            `φ ∧ ψ`.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        var source = self._premise_row(left)
        self._premise(right)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_AND_INTRO, [UInt64(left._proof), UInt64(right._proof)], st.work, at=source.context.index)
            var row = _build_expr(st, _OP_AND, left._row, [right._row], String("∧"), -1, source.signature.index)
            var sources = _sources(left)
            sources.extend(_sources(right))
            return _pending_step(state, p, row, _hyp_rows(st, p, sources), left._local or right._local)
        return _operation[Step](self._state, "∧-introduction: ", build)

    def and_left(self, step: Step) raises LibError -> Step:
        """Project the left conjunct.

        Args:
            step: `φ ∧ ψ`.

        Returns:
            `φ`.

        Raises:
            LibError: `SHAPE` for a step not authored as a conjunction; `KERNEL` for a stale handle or a refused row;
                `LIMIT`.
        """
        return self._conjunct(step, 0)

    def and_right(self, step: Step) raises LibError -> Step:
        """Project the right conjunct.

        Args:
            step: `φ ∧ ψ`.

        Returns:
            `ψ`.

        Raises:
            LibError: `SHAPE` for a step not authored as a conjunction; `KERNEL` for a stale handle or a refused row;
                `LIMIT`.
        """
        return self._conjunct(step, 1)

    def _conjunct(self, step: Step, side: Int) raises LibError -> Step:
        var source = self._premise_row(step)
        ref st = self._state[]
        if not _infix(st, step._row, "∧"):
            raise LibError(LibErrorKind.SHAPE, "the step's statement is not authored as a conjunction")
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_AND_LEFT if side == 0 else RULE_AND_RIGHT, [UInt64(step._proof)], st.work, at=source.context.index)
            return _pending_step(state, p, st.syntax[step._row].args[side], _hyp_rows(st, p, _sources(step)),
                           step._local)
        return _operation[Step](self._state, "∧-elimination: ", build)

    def or_left(self, step: Step, right: Expr) raises LibError -> Step:
        """Introduce a disjunction on the left.

        Args:
            step: `φ`.
            right: `ψ`.

        Returns:
            `φ ∨ ψ`.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row (`ψ` not a proposition); `LIMIT`.
        """
        return self._disjoin(step, right, True)

    def or_right(self, left: Expr, step: Step) raises LibError -> Step:
        """Introduce a disjunction on the right.

        Args:
            left: `φ`.
            step: `ψ`.

        Returns:
            `φ ∨ ψ`.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row (`φ` not a proposition); `LIMIT`.
        """
        return self._disjoin(step, left, False)

    def _disjoin(self, step: Step, other: Expr, left: Bool) raises LibError -> Step:
        var source = self._premise_row(step)
        self.require_expression_signature(Frame(self._state, step._generation, source.context.index,
                                                   _FRAME_BASE, -1, step._local, step._local), other)
        ref st = self._state[]
        var marks = self._start()
        try:
            var term = UInt64(_canonical_node(st, other._row, source.signature.index))
            var p: UInt32
            var row: Int
            if left:
                p = st.engine.nd_row(RULE_OR_LEFT, [UInt64(step._proof), term], st.work, at=source.context.index)
                row = _build_expr(st, _OP_OR, step._row, [other._row], String("∨"), -1, source.signature.index)
            else:
                p = st.engine.nd_row(RULE_OR_RIGHT, [term, UInt64(step._proof)], st.work, at=source.context.index)
                row = _build_expr(st, _OP_OR, other._row, [step._row], String("∨"), -1, source.signature.index)
            return _finish(self._state, p, row, _hyp_rows(st, p, _sources(step)), step._local)
        except e:
            raise _undone(st, marks, e, String("∨-introduction: ", e))

    def or_elim(self, disjunction: Step, left: Step, right: Step) raises LibError -> Step:
        """Eliminate a disjunction using two implications.

        Args:
            disjunction: `φ ∨ ψ`.
            left: `φ → χ`.
            right: `ψ → χ`.

        Returns:
            `χ`.

        Raises:
            LibError: `SHAPE` for a left case not authored as an implication; `KERNEL` for a stale handle or a refused
                row; `LIMIT`.
        """
        var source = self._premise_row(disjunction)
        self._premise(left)
        self._premise(right)
        ref st = self._state[]
        if not _infix(st, left._row, "→"):
            raise LibError(LibErrorKind.SHAPE, "the left case's statement is not authored as an implication")
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_OR_ELIM, [UInt64(disjunction._proof), UInt64(left._proof),
                                                  UInt64(right._proof)], st.work, at=source.context.index)
            var sources = _sources(disjunction)
            sources.extend(_sources(left))
            sources.extend(_sources(right))
            return _pending_step(state, p, st.syntax[left._row].args[1], _hyp_rows(st, p, sources),
                           disjunction._local or left._local or right._local)
        return _operation[Step](self._state, "∨-elimination: ", build)

    def false_elim(self, falsehood: Step, proposition: Expr) raises LibError -> Step:
        """Derive any proposition from `False`.

        Args:
            falsehood: `False`.
            proposition: Target proposition.

        Returns:
            Checked step concluding `proposition`.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row (a premise that is not `False`, a target that is
                not a proposition); `LIMIT`.
        """
        var source = self._premise_row(falsehood)
        self.require_expression_signature(Frame(self._state, falsehood._generation, source.context.index,
                                                  _FRAME_BASE, -1, falsehood._local, False, ""), proposition)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var node = _canonical_node(st, proposition._row, source.signature.index)
            var p = st.engine.nd_row(RULE_FALSE_ELIM, [UInt64(falsehood._proof), UInt64(node)],
                                     st.work, at=source.context.index)
            return _pending_step(state, p, proposition._row, _hyp_rows(st, p, _sources(falsehood)), falsehood._local)
        return _operation[Step](self._state, "⊥-elimination: ", build)

    # ------------------------------------------------------------ the equational natural-deduction steps (W2)

    def eq_refl(self, frame: Frame, term: Expr) raises LibError -> Step:
        """Prove `term = term` at a frame.

        Args:
            frame: Target frame.
            term: Expression.

        Returns:
            Reflexivity step.

        Raises:
            LibError: `SHAPE` for a term authored at a later canonical signature, `KERNEL` for a stale handle
                or a refused row, or `LIMIT` when the allowance is exhausted.
        """
        self.require_expression_signature(frame, term)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_EQ_REFL, [UInt64(frame._context), UInt64(st.syntax[term._row].node)], st.work,
                                     at=frame._context)
            # The checked conclusion is canonical at the captured frame's signature. Reapplying equality
            # through the current constructor here would normalize it under laws introduced since that frame.
            var checked = st.engine.w[].view().proof(ProofId(p))
            var tau = _node_type(st, st.syntax[term._row].node)
            var prop = st.engine.w[].view().core().prop
            var head = _core_constant(st, "=", _arrow_node(st, tau, _arrow_node(st, tau, prop)))
            var row = _binary_syntax(st, checked.conclusion.index, checked.signature.index, head,
                                     term._row, term._row, String("="))
            return _pending_step(state, p, row, _hyp_rows(st, p, List[Int]()), frame._local)
        return _operation[Step](self._state, "reflexivity: ", build)

    def eq_sym(self, step: Step) raises LibError -> Step:
        """Reverse an equality step.

        Args:
            step: `a = b`.

        Returns:
            `b = a`.

        Raises:
            LibError: `SHAPE` for a step not authored as an equation; `KERNEL` for a stale handle or a refused row;
                `LIMIT`.
        """
        var source = self._premise_row(step)
        return self._symmetry(step, RULE_EQ_SYM, Optional(source.context.index), source.signature.index)

    def eq_trans(self, first: Step, second: Step) raises LibError -> Step:
        """Compose two equalities transitively.

        Args:
            first: `a = b`.
            second: `b = c`.

        Returns:
            `a = c`.

        Raises:
            LibError: `SHAPE` for a step not authored as an equation; `KERNEL` for a stale handle or a refused row
                (middle terms that differ); `LIMIT`.
        """
        var source = self._premise_row(first)
        self._premise(second)
        return self._transitivity(first, second, RULE_EQ_TRANS, Optional(source.context.index),
                                  source.signature.index)

    def congruence(self, function: Step, arguments: List[Step]) raises LibError -> Step:
        """Apply equality congruence across a function and argument equalities.

        Args:
            function: `f = g`.
            arguments: `[a_1 = b_1, ...]`.

        Returns:
            `f(a_1, ...) = g(b_1, ...)`.

        Raises:
            LibError: `SHAPE` for a step not authored as an equation; `KERNEL` for a stale handle or a refused row
                (an argument of the wrong type); `LIMIT`.
        """
        var source = self._premise_row(function)
        self._equation(function)
        for a in arguments:
            self._premise(a)
            self._equation(a)
        ref st = self._state[]
        var marks = self._start()
        try:
            var ops: List[UInt64] = [UInt64(function._proof), UInt64(len(arguments))]
            var lefts = List[Int]()
            var rights = List[Int]()
            var sources = _sources(function)
            var local = function._local
            for a in arguments:
                ops.append(UInt64(a._proof))
                lefts.append(st.syntax[a._row].args[0])
                rights.append(st.syntax[a._row].args[1])
                sources.extend(_sources(a))
                local = local or a._local
            var p = st.engine.nd_row(RULE_EQ_APPLY, ops, st.work, at=source.context.index)
            var sides = st.syntax[function._row].args.copy()
            var left = sides[0]
            var right = sides[1]
            if len(arguments) > 0:
                left = _build_expr(st, _OP_APPLY, sides[0], lefts, String(), -1, source.signature.index)
                right = _build_expr(st, _OP_APPLY, sides[1], rights, String(), -1, source.signature.index)
            var row = _build_expr(st, _OP_EQ, left, [right], String("="), -1, source.signature.index)
            return _finish(self._state, p, row, _hyp_rows(st, p, sources), local)
        except e:
            raise _undone(st, marks, e, String("congruence: ", e))

    def eq_subst(self, predicate: Expr, equation: Step, premise: Step) raises LibError -> Step:
        """Substitute along an equality through a lambda motive.

        Args:
            predicate: Lambda motive `λx. φ`.
            equation: `a = b`.
            premise: `φ[a/x]`.

        Returns:
            `φ[b/x]`. For a lambda motive it is authored as the substituted body, so that a step reading the
            statement's connective (`eq_sym`, `and_left`, …) applies to it; for any other predicate `P`, and for an
            instance a binder of `φ` would capture, it is authored as the application `P b`.

        Raises:
            LibError: `SHAPE` for an equation not authored as one; `KERNEL` for a stale handle or a refused row (a
                premise other than `P a`, a predicate of the wrong type); `LIMIT`.
        """
        var source = self._premise_row(equation)
        self._equation(equation)
        self._premise(premise)
        var frame = Frame(self._state, equation._generation, source.context.index, _FRAME_BASE, -1,
                             equation._local, equation._local, "")
        self.require_expression_signature(frame, predicate)
        ref st = self._state[]
        var marks = self._start()
        try:
            var p = st.engine.nd_row(RULE_EQ_SUBST, [UInt64(st.syntax[predicate._row].node), UInt64(equation._proof),
                                                   UInt64(premise._proof)], st.work, at=source.context.index)
            var b = st.syntax[equation._row].args[1]
            var row = -1
            if st.syntax[predicate._row].form == 4:
                # A lambda motive `λx. φ`: the statement is authored as φ[b/x], the kernel's canonical conclusion.
                # An instance the session cannot author by substitution (one φ's binders would capture, or an
                # opaque atom whose canonical node mentions x) keeps the application below.
                var before = _mark(st)
                try:
                    var memo = Dict[Int, Int]()
                    row = _substitute(st, st.syntax[predicate._row].args[0],
                                      st.syntax[st.syntax[predicate._row].binder].local, b, memo,
                                      source.signature.index)
                except e:
                    _truncate(st, before)
                    if e.kind != LibErrorKind.SHAPE:
                        raise e^
                    row = -1
                if row >= 0:
                    var pr = st.engine.w[].view().proof(ProofId(p))
                    var stated = _statement_row(st, row, pr.conclusion.index, pr.signature.index)
                    if stated < 0:
                        _truncate(st, before)
                        row = -1
                    else:
                        row = stated
            if row < 0:
                row = _build_expr(st, _OP_APPLY, predicate._row, [b], String(), -1, source.signature.index)
            var sources = _sources(equation)
            sources.extend(_sources(premise))
            return _finish(self._state, p, row, _hyp_rows(st, p, sources), equation._local or premise._local)
        except e:
            raise _undone(st, marks, e, String("substitution: ", e))

    def eq_abstract(self, frame: Frame, step: Step) raises LibError -> Step:
        """Abstract an equality over a fixed variable frame.

        Args:
            frame: Fix frame.
            step: `a = b`.

        Returns:
            `(λx. a) = (λx. b)`.

        Raises:
            LibError: `SHAPE` for another frame or a step not authored as an equation; `KERNEL` for a stale handle or
                a refused row (the eigenvariable condition); `LIMIT`.
        """
        self._frame(frame, _FRAME_FIX, "ξ abstracts a fix frame's variable")
        var source = self._premise_row(step)
        self._equation(step)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var local = st.syntax[frame._row].local
            var p = st.engine.nd_row(RULE_EQ_ABSTRACT, [UInt64(local), UInt64(step._proof)], st.work, at=source.context.index)
            var sides = st.syntax[step._row].args.copy()
            var left = _build_expr(st, _OP_LAMBDA, sides[0], List[Int](), String("λ"), frame._row, source.signature.index)
            var right = _build_expr(st, _OP_LAMBDA, sides[1], List[Int](), String("λ"), frame._row, source.signature.index)
            var row = _build_expr(st, _OP_EQ, left, [right], String("="), -1, source.signature.index)
            return _pending_step(state, p, row, _hyp_rows(st, p, _sources(step)), frame._parent_local)
        return _operation[Step](self._state, "ξ: ", build)

    # ------------------------------------------------------------ moving and converting steps (W3)

    def lift(self, step: Step) raises LibError -> Step:
        """Lift a checked step to the current theory signature at its frame.

        Args:
            step: Checked step.

        Returns:
            The lifted step.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        self._premise(step)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_ND_LIFT, [UInt64(step._proof)], st.work)
            return _pending_step(state, p, step._row, _hyp_rows(st, p, _sources(step)), step._local)
        return _operation[Step](self._state, "lift: ", build)

    def lift_to(self, step: Step, target: Frame) raises LibError -> Step:
        """Lift a step into an extending frame.

        Args:
            step: Checked step.
            target: Extending frame.

        Returns:
            Checked step at `target`.

        Raises:
            LibError: SHAPE for an inaccessible premise, WRONG_KERNEL for a foreign handle, KERNEL for a
                stale handle or refused inference, or LIMIT for exhausted work.
        """
        self._require_step_scope(step, target)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = _place_claim(st, step._proof, target._context)
            return _pending_step(state, p, step._row, List[Int](), target._local)
        return _operation[Step](self._state, "moving a claim to a captured frame: ", build)

    def convert(self, step: Step, target: Expr,
                unfold: List[Expr] = List[Expr]()) raises LibError -> Step:
        """Convert a step to a definitionally equal target proposition.

        Args:
            step: Checked step.
            target: Target proposition.
            unfold: Transparent definitions to unfold.

        Returns:
            Checked step concluding `target`.

        Raises:
            LibError: `SHAPE` for an unfolding entry that is not a defined constant; `KERNEL` for a stale handle or a
                refused row (terms that do not convert, a definition that is not transparent); `LIMIT`.
        """
        var source = self._premise_row(step)
        for u in unfold:
            self._operand(u)
        var frame = Frame(self._state, step._generation, source.context.index, _FRAME_BASE, -1,
                             step._local, step._local, "")
        self.require_expression_signature(frame, target)
        ref st = self._state[]
        var decls = List[UInt64]()
        var view = st.engine.w[].view()
        for u in unfold:
            var d: UInt32
            try:
                d = view.head(view.node(NodeId(st.syntax[u._row].node)).head).decl
            except e:
                raise _kernel_error("reading the bank: ", e)
            if d == NONE:
                raise LibError(LibErrorKind.SHAPE, "an unfolded term is not a declared constant")
            decls.append(UInt64(d))
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            # The target as the row reads it: canonical for the premise signature (authored before an ACU declaration,
            # it is not).
            var ops: List[UInt64] = [UInt64(step._proof), UInt64(_canonical_node(st, target._row, source.signature.index)), UInt64(len(decls))]
            ops.extend(decls[:])
            var p = st.engine.nd_row(RULE_CONVERT, ops, st.work, at=source.context.index)
            return _pending_step(state, p, target._row, _hyp_rows(st, p, _sources(step)), step._local)
        return _operation[Step](self._state, "conversion: ", build)

    def use(self, frame: Frame, fact: Fact, terms: List[Expr] = List[Expr](),
            type_args: List[TypeExpr] = List[TypeExpr]()) raises LibError -> Step:
        """Instantiate a fact at a frame with optional type and leading universal term arguments.

        The type arguments instantiate the fact's own parameters, in its declaration's order: the type variables of
        its statement in order of first occurrence (Definition S-3), or, for an instance definition, those of its
        type arguments, not the overloaded constant's. Authoring does not check sorts: a τ outside its parameter's
        sort is refused by the row (`KERNEL`, admissibility, Definition Y-11).

        A class-level fact used at a type its declaration does not apply to (an ACU operator at a function type,
        K2.9) concludes its stored normal form instantiated, which can order the operands otherwise than the authored
        statement does at that type. The step's statement is then the conclusion authored, with the terms as written
        and each remaining universal named `x·k`.

        Args:
            frame: Target frame.
            fact: Fact handle.
            terms: Term arguments for leading universals.
            type_args: Type arguments in header order.

        Returns:
            Checked step.

        Raises:
            LibError: `UNSUPPORTED` for a statement the session cannot author (a snapshot's or a statement-only
                import's is authored when first needed), a later part (a law: cite it), or a conclusion the session
                cannot author; `SHAPE` for more terms than authored universals, another number of type arguments
                than the fact's parameters, or a statement whose fixed variable's type mentions a parameter;
                `KERNEL` for a stale handle or a refused row (an instance of the wrong type or outside a sort, a
                polymorphic fact used without type arguments); `LIMIT`.
        """
        self._frame(frame, -1, "")
        _own(self._state, fact)
        for t in terms:
            self.require_expression_signature(frame, t)
        for t in type_args:
            _own(self._state, t)
        _ensure_authored(self._state, fact._decl, fact._part)
        ref st = self._state[]
        var known = st.tables.fact_rows.get(_fact_key(fact._decl, fact._part))
        if not known:
            raise LibError(LibErrorKind.UNSUPPORTED, "using a fact with no authored statement")
        if fact._part != 0:
            raise LibError(LibErrorKind.UNSUPPORTED, "a declaration's later part (a law) is not usable yet: cite it")
        var row = known.value()
        for _ in terms:
            if st.syntax[row].form != 3:
                raise LibError(LibErrorKind.SHAPE, "more instances than the fact's authored universals")
            row = st.syntax[row].args[0]
        # The type arguments follow the explicitly declared header when present (including unused parameters),
        # otherwise the authored statement's type variables in first-occurrence order (S-3). The stored statement can
        # be another node (a Proven in key form, Definition I-5) with its variables renamed and, in its parameter list,
        # reordered: a renaming keeps the statement's shape, so the i-th first occurrence in the authored statement is
        # the i-th in the stored one, and the row takes each stored parameter's type by that position.
        var explicit_header = _fact_key(fact._decl, fact._part) in st.tables.header_params
        var declared = List[UInt32]()
        if explicit_header:
            declared = _declaration_header(st, fact._decl, fact._part)
            if len(declared) > 0 and len(type_args) == 0:
                raise LibError(LibErrorKind.KERNEL, "a polymorphic fact requires its type arguments")
        var alphas = List[UInt32]()
        var occurring = List[UInt32]()
        var taus = List[Int]()
        var row_types = List[UInt32]()
        var unused_indices = List[Int]()
        if len(type_args) > 0:
            var params = List[UInt32]()
            var stored = List[UInt32]()
            var kind: UInt8
            try:
                occurring = _first_tvars(st, st.syntax[known.value()].node)
                var view = st.engine.w[].view()
                kind = view.decl_kind(DeclId(fact._decl))
                if kind == DECL_INSTANCE_DEFINITION:
                    var count = Int(view.decl_operand(DeclId(fact._decl), 1))
                    for i in range(count):
                        for p in _first_tvars(st, view.decl_operand(DeclId(fact._decl), 2 + i)):
                            if p not in params:
                                params.append(p)
                else:
                    for i in range(Int(view.decl(DeclId(fact._decl)).params)):
                        params.append(view.decl_param(DeclId(fact._decl), i).index)
                if kind == DECL_AXIOM or kind == DECL_PROVEN:
                    stored = _first_tvars(st, view.decl_operand(DeclId(fact._decl), 1))
                else:
                    stored = params.copy()
            except e:
                raise _kernel_error("reading the bank: ", e)
            alphas = declared.copy() if explicit_header else occurring.copy()
            if len(alphas) != len(type_args):
                raise LibError(LibErrorKind.SHAPE, String("the fact takes ", len(alphas), " type arguments, not ",
                                                          len(type_args)))
            if not explicit_header and len(params) != len(type_args):
                raise LibError(LibErrorKind.SHAPE, String("the fact takes ", len(params), " type arguments, not ",
                                                          len(type_args)))
            for t in type_args:
                taus.append(t._row)
            var mapping: _TypeSubst
            try:
                mapping = _type_substitution(alphas, taus, st.budget)
            except e:
                raise _failed(st, e, String("use: ", e))
            var used_alphas = Dict[UInt32, Bool]()
            if kind == DECL_AXIOM or kind == DECL_PROVEN:
                if len(stored) != len(occurring) or len(params) != len(stored):
                    raise LibError(LibErrorKind.KERNEL, "a stored parameter that its statement does not mention")
                for p in params:
                    var at = -1
                    for i in range(len(stored)):
                        if stored[i] == p:
                            at = i
                    if at < 0:
                        raise LibError(LibErrorKind.KERNEL, "a stored parameter that its statement does not mention")
                    var found = mapping.replacements.get(occurring[at])
                    if not found:
                        raise LibError(LibErrorKind.KERNEL, "a statement parameter is missing from its declared header")
                    used_alphas[occurring[at]] = True
                    row_types.append(st.types[found.value()].node)
            else:
                for p in params:
                    var found = mapping.replacements.get(p)
                    if not found:
                        raise LibError(LibErrorKind.KERNEL, "a stored parameter is missing from its declared header")
                    used_alphas[p] = True
                    row_types.append(st.types[found.value()].node)
            for i in range(len(alphas)):
                if alphas[i] not in used_alphas:
                    unused_indices.append(i)
        var marks = self._start()
        var failure = LibErrorKind.KERNEL
        try:
            var ops: List[UInt64] = [UInt64(frame._context), UInt64(fact._decl), UInt64(len(row_types))]
            for t in row_types:
                ops.append(UInt64(t))
            ops.append(UInt64(len(terms)))
            for t in terms:
                ops.append(UInt64(st.syntax[t._row].node))
            var out = known.value()
            if len(type_args) > 0:
                try:
                    out = _substitute_types(st, out, alphas, taus)
                except e:
                    if e.kind == LibErrorKind.SHAPE:
                        failure = LibErrorKind.SHAPE
                    raise e^
            var p = st.engine.nd_row(RULE_USE, ops, st.work, at=frame._context)
            if len(unused_indices) > 0:
                var sig = st.engine.w[].view().proof_signature(ProofId(p)).index
                var prop = st.engine.w[].view().core().prop
                for idx in unused_indices:
                    var alpha_node = alphas[idx]
                    var tau_node = st.types[type_args[idx]._row].node
                    var eq_type = _arrow_node(st, tau_node, _arrow_node(st, tau_node, prop))
                    var eq_at_tau = _core_constant(st, "=", eq_type, sig)
                    var check_tau = st.engine.nd_row(RULE_EQ_REFL, [UInt64(frame._context), UInt64(eq_at_tau)],
                                                     st.work, at=frame._context)
                    var pair = st.engine.nd_row(RULE_AND_INTRO, [UInt64(p), UInt64(check_tau)],
                                                st.work, at=frame._context)
                    p = st.engine.nd_row(RULE_AND_LEFT, [UInt64(pair)], st.work, at=frame._context)
                    var sort_children = List[NodeId]()
                    var v = st.engine.w[].view()
                    v.children(NodeId(alpha_node), sort_children)
                    st.budget.charge(UInt64(len(sort_children)))
                    for child in sort_children:
                        var cls_decl = v.head(v.node(child).head).decl
                        var mem = st.engine.nd_row(RULE_ND_OF_CLASS,
                                                   [UInt64(frame._context), UInt64(tau_node), UInt64(cls_decl)],
                                                   st.work, at=frame._context)
                        var mpair = st.engine.nd_row(RULE_AND_INTRO, [UInt64(p), UInt64(mem)],
                                                     st.work, at=frame._context)
                        p = st.engine.nd_row(RULE_AND_LEFT, [UInt64(mpair)], st.work, at=frame._context)
            # The universals at the terms, at once (`_substitute_all`).
            var locals = List[UInt32]()
            var bys = List[Int]()
            for t in terms:
                locals.append(st.syntax[st.syntax[out].binder].local)
                bys.append(t._row)
                out = st.syntax[out].args[0]
            if len(terms) > 0:
                var memo = Dict[Int, Int]()
                out = _substitute_all(st, out, locals, bys, memo)
            var conclusion = _conclusion(st, p)
            var proof_sig = st.engine.w[].view().proof_signature(ProofId(p)).index
            var stated = _statement_row(st, out, conclusion, proof_sig)
            if stated < 0:
                # A class-level fact at a type its declaration does not apply to (an ACU operator at a function type):
                # the conclusion instantiates the stored normal form, which the instance rebuilt at the type need not
                # be. The conclusion is authored instead (`_author_instance`). This is the general fallback for any
                # instance that does not state the conclusion: the text is then the kernel's form, which is what holds.
                var a = _Author(frame._context)
                try:
                    out = _author_instance(st, a, conclusion, terms)
                except e:
                    if a.unsupported:
                        failure = LibErrorKind.UNSUPPORTED
                    raise e^
            else:
                out = stated
            return _finish(self._state, p, out, _hyp_rows(st, p, List[Int]()), frame._local)
        except e:
            raise _undone(st, marks, e, String("use: ", e), failure)

    def transport(self, step: Step, target: Frame, locals: List[Tuple[Frame, Expr]],
                  hypotheses: List[Tuple[Frame, Step]]) raises LibError -> Step:
        """Transport a checked step into `target` by substituting its locals and hypotheses.

        Args:
            step: Source checked step.
            target: Target frame.
            locals: Pairs of source fix frame and replacement expression.
            hypotheses: Pairs of source assumption frame and justifying step.

        Returns:
            The transported checked step at `target`.

        Raises:
            LibError: `SHAPE` for a frame of the wrong kind; `KERNEL` for a stale handle or a refused row (a variable
                or an assumption used and not mapped, a judgment of another proposition); `LIMIT`.
        """
        self._premise(step)
        self._frame(target, -1, "")
        for pair in locals:
            self._frame(pair[0], _FRAME_FIX, "transport maps a fix frame's variable")
            self.require_expression_signature(target, pair[1])
        for pair in hypotheses:
            self._frame(pair[0], _FRAME_ASSUME, "transport discharges an assume frame")
            self._premise(pair[1])
        ref st = self._state[]
        var marks = self._start()
        try:
            var ops: List[UInt64] = [UInt64(step._proof), UInt64(target._context), UInt64(len(locals))]
            for pair in locals:
                ops.append(UInt64(st.syntax[pair[0]._row].local))
                ops.append(UInt64(st.syntax[pair[1]._row].node))
            ops.append(UInt64(len(hypotheses)))
            var sources = _sources(step)
            for pair in hypotheses:
                ops.append(UInt64(pair[0]._context))
                ops.append(UInt64(pair[1]._proof))
                sources.extend(_sources(pair[1]))
            var p = st.engine.nd_row(RULE_TRANSPORT, ops, st.work, at=target._context)
            # The statement with each variable's term, one variable at a time: the same as the kernel's simultaneous
            # substitution when no term mentions another mapped variable; otherwise `_finish` refuses the mismatch.
            var row = step._row
            for pair in locals:
                var memo = Dict[Int, Int]()
                row = _substitute(st, row, st.syntax[pair[0]._row].local, pair[1]._row, memo)
            return _finish(self._state, p, row, _hyp_rows(st, p, sources), target._local)
        except e:
            raise _undone(st, marks, e, String("transport: ", e))

    def discharge(self, step: Step, frames: List[Frame]) raises LibError -> Step:
        """Discharge a suffix of assumption and fix frames.

        Args:
            step: Checked step.
            frames: Frames to discharge, innermost first.

        Returns:
            Discharged step.

        Raises:
            LibError: `SHAPE` for frames that are not the step's chain; `KERNEL` for a stale handle or a refused row
                (a variable a kept assumption mentions); `LIMIT`.
        """
        self._premise(step)
        for f in frames:
            self._frame(f, -1, "")
        ref st = self._state[]
        var used = Dict[Int, Bool]()
        var outer: UInt32 = 0
        var chain = True
        try:
            var view = st.engine.w[].view()
            var row = view.proof(ProofId(step._proof))
            var ctx = _entry_frame(view, row.context.index) if row.rule >= 0x40 else UInt32(0)
            for f in frames:
                if f._kind == _FRAME_BASE or f._context != ctx:
                    chain = False
                    break
                ctx = _entry_frame(view, view.context(CtxId(ctx)).parent.index)
            outer = ctx
            for i in range(view.dset_count(row.deps)):
                var item = view.dset_item(row.deps, i)
                if (item >> 32) == DEP_HYP or (item >> 32) == DEP_LOCAL:
                    used[Int(item)] = True
        except e:
            raise _kernel_error("reading the bank: ", e)
        if not chain:
            raise LibError(LibErrorKind.SHAPE, "the frames are not the step's chain, innermost first")
        var marks = self._start()
        try:
            var p = st.engine.nd_row(RULE_EXPORT, [UInt64(step._proof), UInt64(outer)], st.work)
            var acc = step._row
            for f in frames:
                if f._kind == _FRAME_ASSUME and Int((DEP_HYP << 32) | UInt64(f._context)) in used:
                    acc = _build_expr(st, _OP_IMP, f._row, [acc], String("→"), -1)
                elif f._kind == _FRAME_FIX and Int((DEP_LOCAL << 32) | UInt64(st.syntax[f._row].local)) in used:
                    acc = _build_expr(st, _OP_FORALL, acc, List[Int](), String("∀"), f._row)
            var local = frames[len(frames) - 1]._parent_local if len(frames) > 0 else step._local
            return _finish(self._state, p, acc, _hyp_rows(st, p, _sources(step)), local)
        except e:
            raise _undone(st, marks, e, String("export: ", e))

    def forall_intro(self, frame: Frame, step: Step) raises LibError -> Step:
        """Generalize a fixed variable frame into a universal quantifier.

        Args:
            frame: Fix frame.
            step: Body step.

        Returns:
            Universal step.

        Raises:
            LibError: `SHAPE` for another frame; `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        self._frame(frame, _FRAME_FIX, "∀-introduction generalizes a fix frame")
        var source = self._premise_row(step)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var local = st.syntax[frame._row].local
            var p = st.engine.nd_row(RULE_FORALL_INTRO, [UInt64(local), UInt64(step._proof)], st.work, at=source.context.index)
            var row = _build_expr(st, _OP_FORALL, step._row, List[Int](), String("∀"), frame._row, source.signature.index)
            return _pending_step(state, p, row, _hyp_rows(st, p, _sources(step)), frame._parent_local)
        return _operation[Step](self._state, "∀-introduction: ", build)

    def forall_elim(self, step: Step, term: Expr) raises LibError -> Step:
        """Instantiate a leading universal quantifier at a term.

        Args:
            step: Universal step.
            term: Instance term.

        Returns:
            Instantiated step.

        Raises:
            LibError: `SHAPE` for a step not authored as a universal, or an instance that the statement's binders
                would capture; `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        var source = self._premise_row(step)
        self.require_expression_signature(Frame(self._state, step._generation, source.context.index,
                                                   _FRAME_BASE, -1, step._local, step._local), term)
        ref st = self._state[]
        if st.syntax[step._row].form != 3:
            raise LibError(LibErrorKind.SHAPE, "the step's statement is not authored as a universal")
        var marks = self._start()
        try:
            var p = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(step._proof), UInt64(_canonical_node(st, term._row, source.signature.index))],
                                     st.work, at=source.context.index)
            var binder = st.syntax[step._row].binder
            var memo = Dict[Int, Int]()
            var row = _substitute(st, st.syntax[step._row].args[0], st.syntax[binder].local, term._row, memo, source.signature.index)
            return _finish(self._state, p, row, _hyp_rows(st, p, _sources(step)), step._local)
        except e:
            _rollback(st, marks)
            var kind = LibErrorKind.SHAPE if e.kind == LibErrorKind.SHAPE else _failure(st, e)
            raise _failed(st, e, String("∀-elimination: ", e), kind)

    def refl(self, term: Expr) raises LibError -> Step:
        """Prove `⊢ term = term` as a sequent step.

        Args:
            term: Expression to relate to itself.

        Returns:
            The checked reflexivity step.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        self._operand(term)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_REFL, [UInt64(st.syntax[term._row].node)], st.work)
            var row = _build_expr(st, _OP_EQ, term._row, [term._row], String("="), -1)
            return _pending_step(state, p, row, List[Int](), False)
        return _operation[Step](self._state, "reflexivity: ", build)

    def sequent_assume(self, proposition: Expr) raises LibError -> Step:
        """Prove `proposition ⊢ proposition` as a sequent step.

        Args:
            proposition: Proposition to assume.

        Returns:
            The checked assumption step.

        Raises:
            LibError: `KERNEL` for a term that is not a proposition, a stale handle
                or a refused row; `LIMIT`.
        """
        self._operand(proposition)
        ref st = self._state[]
        var marks = self._start()
        try:
            var node = st.syntax[proposition._row].node
            if _node_type(st, node) != st.ws[][].view().core().prop:
                raise LibError(LibErrorKind.KERNEL, "an assumption is a proposition")
            var p = st.engine.nd_row(RULE_ASSUME, [UInt64(node)], st.work)
            return _finish(self._state, p, proposition._row, _hyp_rows(st, p, [proposition._row]), False)
        except e:
            raise _undone(st, marks, e, String("assuming: ", e))

    def sym(self, step: Step) raises LibError -> Step:
        """Reverse an equality step `Γ ⊢ a = b` to `Γ ⊢ b = a`.

        Args:
            step: Checked equality step.

        Returns:
            The reversed equality step.

        Raises:
            LibError: `SHAPE` for a step not authored as an equation; `KERNEL` for a stale handle or a refused row;
                `LIMIT`.
        """
        self._premise(step)
        return self._symmetry(step, RULE_SYM, None, NONE)

    def _symmetry(self, step: Step, rule: UInt8, at: Optional[UInt32], signature: UInt32) raises LibError -> Step:
        # `b = a` from a step authored as `a = b`, by `rule` at the frame `at`, built at `signature`.
        self._equation(step)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(rule, [UInt64(step._proof)], st.work, at=at)
            var sides = st.syntax[step._row].args.copy()
            var row = _build_expr(st, _OP_EQ, sides[1], [sides[0]], String("="), -1, signature)
            return _pending_step(state, p, row, _hyp_rows(st, p, _sources(step)), step._local)
        return _operation[Step](self._state, "symmetry: ", build)

    def trans(self, first: Step, second: Step) raises LibError -> Step:
        """Chain `Γ ⊢ a = b` and `Δ ⊢ b = c` into `Γ ∪ Δ ⊢ a = c`.

        Args:
            first: First equality step.
            second: Second equality step.

        Returns:
            The transitive equality step.

        Raises:
            LibError: `SHAPE` for a step not authored as an equation; `KERNEL` for a stale handle or a refused row;
                `LIMIT`.
        """
        self._premise(first)
        self._premise(second)
        return self._transitivity(first, second, RULE_TRANS, None, NONE)

    def _transitivity(self, first: Step, second: Step, rule: UInt8, at: Optional[UInt32],
                      signature: UInt32) raises LibError -> Step:
        # `s = u` from steps authored as `s = t` and `t = u`, by `rule` at the frame `at`, built at `signature`.
        self._equation(first)
        self._equation(second)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(rule, [UInt64(first._proof), UInt64(second._proof)], st.work, at=at)
            var row = _build_expr(st, _OP_EQ, st.syntax[first._row].args[0], [st.syntax[second._row].args[1]],
                                  String("="), -1, signature)
            var sources = _sources(first)
            sources.extend(_sources(second))
            return _pending_step(state, p, row, _hyp_rows(st, p, sources), first._local or second._local)
        return _operation[Step](self._state, "transitivity: ", build)

    def eq_mp(self, equation: Step, premise: Step) raises LibError -> Step:
        """Apply propositional equality `Γ ⊢ P = Q` to `Δ ⊢ P` yielding `Γ ∪ Δ ⊢ Q`.

        Args:
            equation: Checked propositional equality step.
            premise: Checked premise step.

        Returns:
            The derived step concluding `Q`.

        Raises:
            LibError: `SHAPE` for a step not authored as an equation; `KERNEL` for a stale handle or a refused row;
                `LIMIT`.
        """
        self._premise(equation)
        self._premise(premise)
        self._equation(equation)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_EQ_MP, [UInt64(equation._proof), UInt64(premise._proof)], st.work)
            var sources = _sources(equation)
            sources.extend(_sources(premise))
            return _pending_step(state, p, st.syntax[equation._row].args[1], _hyp_rows(st, p, sources),
                           equation._local or premise._local)
        return _operation[Step](self._state, "equality modus ponens: ", build)

    def abs_thm(self, variable: Expr, step: Step) raises LibError -> Step:
        """Abstract `variable` over both sides of an equality step.

        Args:
            variable: Local variable not free in the step's hypotheses.
            step: Checked equality step.

        Returns:
            The abstracted equality step.

        Raises:
            LibError: `SHAPE` for a step not authored as an equation or a term that is no variable; `KERNEL` for a
                stale handle or a refused row (`x` free in a hypothesis); `LIMIT`.
        """
        self._operand(variable)
        self._premise(step)
        self._equation(step)
        ref st = self._state[]
        var local = st.syntax[variable._row].local
        if local == NONE:
            raise LibError(LibErrorKind.SHAPE, "abstraction requires a variable created with bound_var or fix")
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_ABS_THM, [UInt64(local), UInt64(step._proof)], st.work)
            var sides = st.syntax[step._row].args.copy()
            var left = _build_expr(st, _OP_LAMBDA, sides[0], List[Int](), String("λ"), variable._row)
            var right = _build_expr(st, _OP_LAMBDA, sides[1], List[Int](), String("λ"), variable._row)
            var row = _build_expr(st, _OP_EQ, left, [right], String("="), -1)
            return _pending_step(state, p, row, _hyp_rows(st, p, _sources(step)), step._local)
        return _operation[Step](self._state, "abstraction: ", build)

    def app_thm(self, function: Step, argument: Step) raises LibError -> Step:
        """Combine `Γ ⊢ f = g` and `Δ ⊢ x = y` into `Γ ∪ Δ ⊢ f x = g y`.

        Args:
            function: Function equality step.
            argument: Argument equality step.

        Returns:
            The application congruence step.

        Raises:
            LibError: `SHAPE` for a step not authored as an equation, or a conclusion the kernel normalizes away
                from the authored one; `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        self._premise(function)
        self._premise(argument)
        self._equation(function)
        self._equation(argument)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_APP_THM, [UInt64(function._proof), UInt64(argument._proof), 0], st.work)
            var f = st.syntax[function._row].args.copy()
            var x = st.syntax[argument._row].args.copy()
            var left = _build_expr(st, _OP_APPLY, f[0], [x[0]], String(), -1)
            var right = _build_expr(st, _OP_APPLY, f[1], [x[1]], String(), -1)
            var row = _build_expr(st, _OP_EQ, left, [right], String("="), -1)
            var sources = _sources(function)
            sources.extend(_sources(argument))
            return _pending_step(state, p, row, _hyp_rows(st, p, sources), function._local or argument._local)
        return _operation[Step](self._state, "application: ", build)

    def deduct_antisym(self, first: Step, second: Step) raises LibError -> Step:
        """Derive propositional equality `P = Q` from mutual deductions `Γ, P ⊢ Q` and `Δ, Q ⊢ P`.

        Args:
            first: First deduction step.
            second: Second deduction step.

        Returns:
            The checked propositional equality step.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        self._premise(first)
        self._premise(second)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_DEDUCT_ANTISYM, [UInt64(first._proof), UInt64(second._proof)], st.work)
            var row = _build_expr(st, _OP_EQ, first._row, [second._row], String("="), -1)
            var sources = _sources(first)
            sources.extend(_sources(second))
            return _pending_step(state, p, row, _hyp_rows(st, p, sources), first._local or second._local)
        return _operation[Step](self._state, "deductAntisym: ", build)

    def prove_hyp(self, first: Step, second: Step) raises LibError -> Step:
        """Cut a proven premise `Γ ⊢ P` into `Δ ⊢ Q` eliminating hypothesis `P`.

        Args:
            first: Proof of the hypothesis.
            second: Step possibly depending on that hypothesis.

        Returns:
            The cut step.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        self._premise(first)
        self._premise(second)
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var p = st.engine.nd_row(RULE_PROVE_HYP, [UInt64(first._proof), UInt64(second._proof)], st.work)
            var conclusion = st.engine.w[].view().proof(ProofId(p)).conclusion.index
            var row = second._row if st.syntax[second._row].node == conclusion else first._row
            var sources = _sources(first)
            sources.extend(_sources(second))
            return _pending_step(state, p, row, _hyp_rows(st, p, sources), first._local or second._local)
        return _operation[Step](self._state, "proveHyp: ", build)

    # Axioms, theorems from steps, and citation.

    def axiom(self, name: String, proposition: Expr, *,
              header_params: Optional[List[TypeExpr]] = None) raises LibError -> Fact:
        """Declare an axiom with a closed proposition.

        Args:
            name: Fresh axiom name.
            proposition: Closed proposition.
            header_params: Optional explicit type parameter order.

        Returns:
            The axiom fact.

        Raises:
            LibError: `SHAPE`, before anything is built, for a used name, a term that is not a proposition, or a
                proposition that is not closed; `KERNEL` for a stale handle or a refused row; `LIMIT`.
        """
        self._operand(proposition)
        ref st = self._state[]
        if name in st.tables.names:
            raise LibError(LibErrorKind.SHAPE, String("a fact named ", name, " is already registered"))
        var is_prop: Bool
        try:
            is_prop = _node_type(st, st.syntax[proposition._row].node) == st.ws[][].view().core().prop
        except e:
            raise _failed(st, e, String("the axiom ", name, ": ", e))
        if not is_prop:
            # Not a proposition: `SHAPE`, before anything is built.
            raise LibError(LibErrorKind.SHAPE, String("the axiom ", name, " is not a proposition"))
        var has_free: Bool
        try:
            has_free = _authored_has_free_local(st, proposition._row)
        except e:
            raise _failed(st, e, String("the axiom ", name, ": ", e))
        if has_free:
            raise LibError(LibErrorKind.SHAPE, String("the axiom ", name, " is not closed"))
        var header = List[UInt32]()
        if header_params:
            header = _checked_header(self._state, proposition, header_params.value())
        var marks = self._start()
        try:
            var node = st.syntax[proposition._row].node
            var d = st.engine.axiom_named(_pool(st, name), UInt64(node), st.work).index
            _settle(st)
            st.tables.names[name] = d
            st.tables.fact_rows[Int(d)] = proposition._row
            if header_params:
                st.tables.header_params.set(Int(d), header^)
            return Fact(self._state, st.epoch, d, node)
        except e:
            raise _undone(st, marks, e, String("the axiom ", name, ": ", e))

    def profile_axiom(self, name: String, proposition: Expr, *,
                      header_params: Optional[List[TypeExpr]] = None) raises LibError -> Fact:
        """Declare an axiom of a semantic profile: `axiom`, with its dependency class recorded as `PROFILE_AXIOM`.

        The row, the checks and the refusals are `axiom`'s. The class lives in the session's provenance table, so a
        rollback, checkout or discarded transaction that drops the axiom drops it, and forks, merges and seals keep
        it; a session opened over the sealed snapshot classifies the axiom the same way.

        Profile builders (Scalar's axioms and classical principles) call it; an axiom declared with `axiom` stays
        `UNCLASSIFIED`. The class goes with the declaration: a rollback that drops the axiom drops it, and forks,
        merges, seals and sessions opened over the sealed snapshot keep it.

        Args:
            name: Fresh axiom name.
            proposition: Closed proposition.
            header_params: Optional explicit type parameter order.

        Returns:
            The axiom fact.

        Raises:
            LibError: As `axiom`: on invalid name, open/ill-typed proposition, or exhaustion.
        """
        var fact = self.axiom(name, proposition, header_params=header_params)
        # Nothing fails past the declaration: the class is recorded with it or not at all (G9).
        self._state[].tables.provenance[Int(fact._decl)] = _Provenance(DependencyClass.PROFILE_AXIOM, String(), String())
        return fact

    def definition_equation(self, symbol: Expr) raises LibError -> Step:
        """Read the checked defining equation of a defined constant expression.

        Args:
            symbol: Defined constant expression (possibly instantiated at type arguments).

        Returns:
            The checked defining equation step.

        Raises:
            LibError: SHAPE for another form, WRONG_KERNEL for another session, KERNEL for a stale handle
                or refused proof, UNSUPPORTED for an unreadable snapshot body, or LIMIT on exhaustion.
        """
        self._operand(symbol)
        ref st = self._state[]
        st.fmt_charge(1)
        var node = NodeId(st.syntax[symbol._row].node)
        var view = st.ws[][].verified_view()
        var id: DeclId
        var arity: UInt32
        var is_definition = False
        try:
            var atom = view.node(node)
            var head = view.head(atom.head)
            id = DeclId(head.decl)
            arity = atom.arity
            if head.decl != NONE and head.part == 0 and view.head_class(atom.head) == K_CONSTANT:
                var declaration = view.decl(id)
                is_definition = declaration.kind == DECL_DEFINITION and arity == declaration.params
        except e:
            raise _kernel_error("reading a definition occurrence: ", e)
        if not is_definition or st.syntax[symbol._row].form != 0:
            raise LibError(LibErrorKind.SHAPE, "a definition equation requires a bare defined constant")
        st.fmt_charge(UInt64(arity))
        var marks = self._start()
        var author = _Author(NONE)
        try:
            var proof = st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(id.index), 0], st.work)
            var stored = st.tables.fact_rows.get(Int(id.index))
            var body: Int
            # A snapshot fact may already have been authored from its canonical conclusion. Equal literals,
            # for example, can have conclusion True, without an authored right-hand side.
            if stored and st.syntax[stored.value()].form == 2 and st.syntax[stored.value()].label == "=":
                body = st.syntax[stored.value()].args[1]
            else:
                author = _Author(_base_context(st))
                body = _author_term(st, author, view.decl_operand(id, 2))
            var formal = List[UInt32](capacity=Int(arity))
            var actual = List[Int](capacity=Int(arity))
            var changed = False
            for i in range(Int(arity)):
                var parameter = view.decl_param(id, i).index
                var argument = view.child(node, i).index
                formal.append(parameter)
                actual.append(_author_type(st, author, argument))
                changed = changed or argument != parameter
            if changed:
                proof = _inst_row(st, proof, formal, actual)
            var explicit_args = st.syntax[symbol._row].definition_args.copy()
            if explicit_args:
                # A nested definition in the authored body can retain a parameter erased from the kernel head.
                # Its occurrence and the outer constant must acquire the same argument lifetime.
                var header = _declaration_header(st, id.index)
                ref arguments = explicit_args.value()[]
                st.budget.charge(UInt64(len(arguments)))
                var rows = List[Int](capacity=len(arguments))
                for argument in arguments:
                    rows.append(argument.row)
                body = _substitute_types(st, body, header, rows)
            elif changed:
                body = _substitute_types(st, body, formal, actual)
            var row = _build_expr(st, _OP_EQ, symbol._row, [body], String("="), -1)
            return _finish(self._state, proof, row, List[Int](), False)
        except e:
            _rollback(st, marks)
            var kind = LibErrorKind.UNSUPPORTED if author.unsupported else _failure(st, e)
            raise _failed(st, e, String("citing a defining equation: ", e), kind)

    def prove_step(self, name: String, step: Step, *, keep_evidence: Bool = False) raises LibError -> Fact:
        """Publish a closed checked step as a named proven theorem.

        Args:
            name: Fresh theorem name.
            step: Closed checked step.
            keep_evidence: Retain captured judgment alongside publication.

        Returns:
            The proven fact.

        Raises:
            LibError: `SHAPE` for a used name, a local step or one with hypotheses; `KERNEL` for a stale handle or a
                refused row; `LIMIT`.
        """
        self._premise(step)
        if step._local or len(step._hyps[]) > 0:
            raise LibError(LibErrorKind.SHAPE, "a theorem's step lies under no assumption and has no hypotheses")
        var capture = False
        if keep_evidence:
            try:
                capture = not len(_first_tvars(self._state[], self._state[].syntax[step._row].node))
            except e:
                raise _failed(self._state[], e, String("reading the theorem parameters: ", e))
        var fact = self.prove(name, UInt64(step._proof))
        self._state[].tables.fact_rows[Int(fact._decl)] = step._row
        if capture:
            # The publication proof can be a D-7 lift. It remains the evidence exported with the declaration.
            var published = self._state[].tables.origin.get(Int(fact._decl)).value().published
            self._state[].tables.origin[Int(fact._decl)] = _TheoremOrigin(published, step._proof)
            fact._statement = self._state[].syntax[step._row].node
            fact._captured = True
        return fact

    def cite(self, fact: Fact, type_args: List[TypeExpr] = List[TypeExpr]()) raises LibError -> Step:
        """Cite a fact as a checked step.

        An explicitly declared header supplies the type argument order, including unused parameters. Otherwise the
        order is first occurrence in the statement (Definition S-3). Subset laws use the subset constructor's header;
        specification laws use the witness's header.
        The instance is an `inst` row of the cited row (a type definition's law: of its open row, then restated closed
        through `convert`), and its statement the authored one at the types (`_substitute_types`). A type outside a
        parameter's sort is refused by the `inst` row (admissibility, Definition Y-11).

        Args:
            fact: Fact handle.
            type_args: Explicit type arguments.

        Returns:
            Checked step.

        Raises:
            LibError: `UNSUPPORTED` for a snapshot's or a statement-only import's statement the session cannot
                author (a let; either is authored when first needed); `SHAPE`
                for another number of type arguments than parameters; `KERNEL` for a stale handle or a refused row (a
                type outside a sort); `WRONG_KERNEL` for another session's type; `LIMIT`.
        """
        _own(self._state, fact)
        for t in type_args:
            _own(self._state, t)
        _ensure_authored(self._state, fact._decl, fact._part)
        ref st = self._state[]
        var row = st.tables.fact_rows.get(_fact_key(fact._decl, fact._part))
        if not row:
            raise LibError(LibErrorKind.UNSUPPORTED, "citing a fact with no authored statement")
        var explicit_header = _fact_key(fact._decl, fact._part) in st.tables.header_params
        var declared = List[UInt32]()
        if explicit_header and len(type_args):
            declared = _declaration_header(st, fact._decl, fact._part)
        var marks = self._start()
        var failure = LibErrorKind.KERNEL
        try:
            if len(type_args) > 0:
                var occurring = _first_tvars(st, st.syntax[row.value()].node)
                var alphas = declared.copy() if explicit_header else occurring.copy()
                if len(alphas) != len(type_args):
                    failure = LibErrorKind.SHAPE
                    raise LibError(LibErrorKind.KERNEL, String("the fact has ", len(alphas), " type parameters, not ", len(type_args)))
                var taus = List[Int]()
                for t in type_args:
                    taus.append(t._row)
                var out = _substitute_types(st, row.value(), alphas, taus)
                var mapping = _type_substitution(alphas, taus, st.budget)
                # The checked substitution is over surviving variables, possibly renamed by statement keying.
                var p: UInt32
                var k = _decl_kind(st, fact._decl)
                if k == DECL_TYPE_DEFINITION:
                    # The checked open law follows the constructor's declared header, independently of
                    # first occurrence in the carrier or the law's normalized statement (Y-1, Q-8).
                    var params = _decl_params(st, fact._decl)
                    st.budget.charge(UInt64(len(params)))
                    var ordered = List[Int](capacity=len(params))
                    for q in params:
                        var found = mapping.replacements.get(q)
                        if not found:
                            raise LibError(LibErrorKind.KERNEL, "a law parameter is missing from its declared header")
                        ordered.append(found.value())
                    var open = st.engine.nd_row(RULE_DEFINE_TYPE_OP, [UInt64(fact._decl), UInt64(fact._part)], st.work)
                    var at = _inst_row(st, open, params, ordered)
                    p = st.engine.nd_row(RULE_CONVERT, [UInt64(at), UInt64(st.syntax[out].node), 0], st.work)
                else:
                    var rule = RULE_DEFINE_CONST if k == DECL_DEFINITION else (
                        RULE_DEFINE_INSTANCE if k == DECL_INSTANCE_DEFINITION else (
                            RULE_DEFINE_CONST_LIST if k == DECL_SPECIFICATION else RULE_AXIOM))
                    var cited = st.engine.nd_row(rule, [UInt64(fact._decl), UInt64(fact._part)], st.work)
                    var paired = _citation_parameters(st, _conclusion(st, cited), _canonical_node(st, row.value()))
                    st.budget.charge(UInt64(len(paired[1])))
                    var ordered = List[Int](capacity=len(paired[1]))
                    for q in paired[1]:
                        var found = mapping.replacements.get(q)
                        if not found:
                            raise LibError(LibErrorKind.KERNEL, "a statement parameter is missing from its declared header")
                        ordered.append(found.value())
                    p = _inst_row(st, cited, paired[0], ordered)
                return _finish(self._state, p, out, List[Int](), False)
            if _decl_kind(st, fact._decl) == DECL_TYPE_DEFINITION:
                # A type definition's law row `[d, part]` concludes it open, over a local the engine fixed; a
                # `convert` row that cites it reads its claim as the closure (LC-21(1)) and restates that, the law
                # as authored. Existing row kinds only.
                var open = st.engine.nd_row(RULE_DEFINE_TYPE_OP, [UInt64(fact._decl), UInt64(fact._part)], st.work)
                # cl orders binders and antecedents as Q-3(4) does, not as authored: fine for one local and no
                # hypothesis, as a type definition's laws have; another reuse of this path must match that order.
                var target = UInt64(st.syntax[row.value()].node)
                var closed = st.engine.nd_row(RULE_CONVERT, [UInt64(open), target, 0], st.work)
                return _finish(self._state, closed, row.value(), List[Int](), False)
            # An axiom's or a theorem's row is its sequent `[d, 0]`; a definition's equation is its `defineConst` row,
            # an instance definition's its `defineInstance` row.
            var k = _decl_kind(st, fact._decl)
            var rule = RULE_DEFINE_CONST if k == DECL_DEFINITION else (
                RULE_DEFINE_INSTANCE if k == DECL_INSTANCE_DEFINITION else (
                    RULE_DEFINE_CONST_LIST if k == DECL_SPECIFICATION else RULE_AXIOM))
            var p = st.engine.nd_row(rule, [UInt64(fact._decl), UInt64(fact._part)], st.work)
            var stored_node = _conclusion(st, p)
            var authored_node = st.syntax[row.value()].node
            if stored_node != authored_node:
                authored_node = _canonical_node(st, row.value())
            if stored_node != authored_node:
                # Omitted arguments preserve authored types, even when Proven renamed them in its key (I-5, Q-8).
                var paired = _citation_parameters(st, stored_node, authored_node)
                st.budget.charge(UInt64(len(paired[1])))
                var original = List[Int](capacity=len(paired[1]))
                var author = _Author(0)
                for parameter in paired[1]:
                    original.append(_author_type(st, author, parameter))
                p = _inst_row(st, p, paired[0], original)
            return _finish(self._state, p, row.value(), List[Int](), False)
        except e:
            raise _undone(st, marks, e, String("citing the fact: ", e), failure)

    # ------------------------------------------------------------------ declarations
    #
    # Declarations over the construction engine's own methods: each decides and checks its rows before handing out a
    # handle, and a failure truncates the workspace and the engine to their marks (G9), as every operation does.

    def type_var(self, name: String, sort: List[Class] = List[Class]()) raises LibError -> TypeExpr:
        """Construct a type variable with an optional class sort.

        A type variable is its name and sort: the same name and sort give the same variable. Statements are keyed up
        to renaming their type variables (Definition I-5), so the name chosen changes no identity.

        Args:
            name: Variable name.
            sort: Class constraints.

        Returns:
            The type variable.

        Raises:
            LibError: `SHAPE` for an empty name; `KERNEL` for a stale class; `WRONG_KERNEL` for another session's;
                `LIMIT`.
        """
        return _type_var(self._state, name, sort)

    def class_(self, name: String) raises LibError -> ClassBuilder:
        """Start a type-class declaration.

        Args:
            name: Fresh class name.

        Returns:
            A class builder whose `parameter` returns `Constant`.

        Raises:
            LibError: `SHAPE` for an empty name or a merged fork.
        """
        _alive(self._state[])
        if name.byte_length() == 0:
            raise LibError(LibErrorKind.SHAPE, "a class needs a name")
        return ClassBuilder(self._state, name)

    def _class_parameter_declarations(self, class_: Class) raises LibError -> List[Declaration]:
        """Read a class's directly declared parameters in declaration order (Definition Y-8).

        Args:
            class_: A live class of this session.

        Returns:
            An independent list of checked declaration handles, excluding inherited parameters.

        Raises:
            LibError: `WRONG_KERNEL` for another session; `KERNEL` for a stale class; `LIMIT` before result allocation.
        """
        _own(self._state, class_)
        ref st = self._state[]
        st.fmt_charge(3)
        try:
            if _decl_kind(st, class_._decl) != DECL_CLASS:
                raise LibError(LibErrorKind.KERNEL, "the handle is not a class declaration")
            var view = st.ws[][].verified_view()
            var declaration = DeclId(class_._decl)
            var supers = Int(view.decl_operand(declaration, 1))
            var count = Int(view.decl_operand(declaration, 2 + supers))
            st.budget.charge(UInt64(count) + 1)
            var result = List[Declaration](capacity=count)
            for i in range(count):
                var parameter = view.decl_operand(declaration, 3 + supers + i)
                result.append(Declaration(self._state, class_._generation, parameter))
            return result^
        except error:
            raise _failed(st, error, String("reading the class parameters: ", error))

    def import_class(self, name: String) raises LibError -> Class:
        """Import a class declared in the snapshot or earlier imports by name.

        Args:
            name: Class name.

        Returns:
            The class handle.

        Raises:
            LibError: `NO_MATCH` for an unknown name; `SHAPE` for a name that is not a class's; `LIMIT`.
        """
        _alive(self._state[])
        ref st = self._state[]
        st.fmt_charge(UInt64(name.byte_length()) + 7)
        var failure = LibErrorKind.KERNEL
        try:
            var head = st.engine.constant(_pool(st, String("class.", name)), st.work)
            if head & UNKNOWN != 0:
                failure = LibErrorKind.NO_MATCH
                raise LibError(LibErrorKind.KERNEL, String("no class named ", name))
            var view = st.engine.w[].view()
            var d = view.head(HeadId(UInt32(head))).decl
            if d == NONE or view.decl_kind(DeclId(d)) != DECL_CLASS:
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, String("the name class.", name, " is not a class's predicate"))
            return Class(self._state, st.epoch, d, name)
        except e:
            raise _failed(st, e, String("the class ", name, ": ", e), failure)

    def of_class(self, kind: TypeExpr, class_: Class) raises LibError -> Step:
        """Prove `class(TYPE[kind])` using the session's checked instance declarations.

        Args:
            kind: Type to check membership for.
            class_: Target class.

        Returns:
            Checked membership step.

        Raises:
            LibError: `KERNEL` for a type not of the class (the kernel's side condition), a stale handle or a refused
                row; `WRONG_KERNEL` for another session's handle; `LIMIT`.
        """
        _same(self._state, kind._state)
        _same(self._state, class_._state)
        kind._check()
        class_._check()
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Step:
            ref st = state[]
            var row = _membership_row(st, class_._decl, class_._name, kind._row)
            var p = st.engine.nd_row(RULE_ND_OF_CLASS, [UInt64(_base_context(st)), UInt64(st.types[kind._row].node),
                                                      UInt64(class_._decl)], st.work)
            return _pending_step(state, p, row, List[Int](), False)
        return _operation[Step](self._state, "of_class: ", build)

    def import_constructor(self, name: String) raises LibError -> TypeConstructor:
        """Import a type constructor declared in the snapshot or earlier imports.

        Lookup uses the checked theory's declaration namespace (K1.3), not its type-operator aliases. It declares
        nothing. Display text never supplies type identity (LG1).

        Args:
            name: Constructor name.

        Returns:
            The type constructor handle.

        Raises:
            LibError: `NO_MATCH` for an absent declaration; `SHAPE` for another kind or a closed session;
                `UNSUPPORTED` for an unsafe display label; `KERNEL` for unreadable storage; `LIMIT`.
        """
        _alive(self._state[])
        ref st = self._state[]
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        var failure = LibErrorKind.KERNEL
        var found: Tuple[UInt32, UInt32, Int, UInt32]
        try:
            found = _constructor_named(st, name, failure)
        except e:
            raise _failed(st, e, String("importing the constructor: ", e), failure)
        _import_constructor_label(st, name)
        return TypeConstructor(self._state, found[3], found[0], UInt64(found[1]), name, found[2])

    def import_type_constructor(self, name: String) raises LibError -> TypeConstructor:
        """Look up a type constructor of this session by name.

        A snapshot's constructor is issued at generation 0, valid whatever the session's transactions do; one the
        session or an import declared has the session's generation.

        Args:
            name: Qualified type constructor name.

        Returns:
            The checked type constructor handle.

        Raises:
            LibError: `NO_MATCH` for an unknown name; `SHAPE` for `Prop`, a built-in constructor or a closed session;
                `KERNEL` for an unreadable workspace; `LIMIT`.
        """
        _alive(self._state[])
        if name == "Prop":
            raise LibError(LibErrorKind.SHAPE, "Prop is the built-in proposition type, not a constructor")
        ref st = self._state[]
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        var marks = self._start()
        var missing = False
        var shape = False
        try:
            var op = st.engine.type_operator(_pool(st, name), st.work)
            if op & UNKNOWN != 0:
                missing = True
                raise LibError(LibErrorKind.KERNEL, String("no type constructor named ", name))
            _settle(st)
            var view = st.engine.w[].view()
            var row = view.head(HeadId(UInt32(op)))
            if row.decl == NONE:
                shape = True
                raise LibError(LibErrorKind.KERNEL, String(name, " is a built-in type constructor, not a declared one"))
            var generation = st.epoch
            if row.decl < view.counts_at(st.snapshot_seq)[T_DECL]:
                generation = 0
            return TypeConstructor(self._state, generation, row.decl, op, name, Int(row.arity))
        except e:
            _rollback(st, marks)
            raise LibError(LibErrorKind.NO_MATCH if missing else (LibErrorKind.SHAPE if shape else _failure(st, e)),
                           String("importing the type constructor: ", e))

    def type_constructor(self, name: String, arity: Int) raises LibError -> TypeConstructor:
        """Declare a type constructor of given arity.

        Args:
            name: Fresh type constructor name.
            arity: Number of type parameters.

        Returns:
            The type constructor handle.

        Raises:
            LibError: `SHAPE` for an arity out of range, an empty name or `Prop`; `KERNEL` for a used name or a refused
                row; `LIMIT`.
        """
        _alive(self._state[])
        if arity < 0 or arity > 65535:
            raise LibError(LibErrorKind.SHAPE, "a type constructor's arity is between 0 and 65,535")
        if name.byte_length() == 0 or name == "Prop":
            raise LibError(LibErrorKind.SHAPE, "a type constructor needs a name other than Prop")
        ref st = self._state[]
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        var marks = self._start()
        try:
            var pool = _pool(st, name)
            var op = st.engine.type_operator(pool, st.work)
            if op & UNKNOWN == 0:
                raise LibError.from_kind(ErrorKind.NAME_CLASH, String("a type named ", name, " is already declared"))
            # An unknown operator's first application declares it at that arity (K1.3): applied to type variables.
            var args = List[UInt64]()
            for i in range(arity):
                args.append(st.engine.type_variable(_pool(st, String("_", name, "_", i)), st.work))
            _ = st.engine.type_application(op, Span(args), st.work)
            var head = st.engine.type_operator(pool, st.work)
            _settle(st)
            var d = st.engine.w[].view().head(HeadId(UInt32(head))).decl
            return TypeConstructor(self._state, st.epoch, d, head, name, arity)
        except e:
            raise _undone(st, marks, e, String("the type constructor ", name, ": ", e))

    def instance(self, constructor: TypeConstructor, argument_sorts: List[List[Class]], class_: Class,
                 witness: Fact) raises LibError:
        """Declare a parametric class instance for a type constructor.

        Args:
            constructor: Type constructor.
            argument_sorts: Required class sort per type argument.
            class_: Target class.
            witness: Checked membership witness fact.

        Raises:
            LibError: `KERNEL` for another statement, a wrong number of sorts, an arity that adds no membership, arities
                no longer coregular (Definition Y-9), a stale handle or a refused row; `WRONG_KERNEL` for another
                session's handle; `LIMIT`. Failure leaves the session as it was.
        """
        _alive(self._state[])
        _own(self._state, constructor)
        var sorts = List[List[UInt64]]()
        for sort in argument_sorts:
            var classes = List[UInt64]()
            for c in sort:
                _own(self._state, c)
                classes.append(UInt64(c._decl))
            sorts.append(classes^)
        self._declare_instance(constructor._head, sorts, class_, witness)

    def instance(self, kind: TypeExpr, class_: Class, witness: Fact) raises LibError:
        """Declare a ground class instance for a concrete type.

        Args:
            kind: Concrete type.
            class_: Target class.
            witness: Checked membership witness fact.

        Raises:
            LibError: `SHAPE` for a type that is not a declared type without arguments; otherwise as the constructor
                form.
        """
        _alive(self._state[])
        _own(self._state, kind)
        ref st = self._state[]
        var head: UInt64
        var nullary: Bool
        try:
            var view = st.engine.w[].view()
            var row = view.node(NodeId(st.types[kind._row].node))
            var d = view.head(row.head).decl
            nullary = row.arity == 0 and d != NONE and view.decl_kind(DeclId(d)) == DECL_TYPE_CONSTRUCTOR
            head = UInt64(row.head.index)
        except e:
            raise _kernel_error("reading the bank: ", e)
        if not nullary:
            raise LibError(LibErrorKind.SHAPE,
                           "an instance at a type takes a declared type without arguments; use the constructor form")
        self._declare_instance(head, List[List[UInt64]](), class_, witness)

    def _declare_instance(self, head: UInt64, sorts: List[List[UInt64]], class_: Class,
                          witness: Fact) raises LibError:
        _same(self._state, class_._state)
        _same(self._state, witness._state)
        class_._check()
        witness._check()
        ref st = self._state[]
        st.fmt_charge(UInt64(len(sorts)) + 1)
        var marks = self._start()
        try:
            var nodes = List[UInt64]()
            for classes in sorts:
                nodes.append(st.engine.sort_node(Span(classes), st.work))
            _ = st.engine.declare_instance(head, Span(nodes), UInt64(class_._decl), UInt64(witness._decl), st.work)
            _settle(st)
        except e:
            raise _undone(st, marks, e, String("the instance: ", e))

    def class_relation(self, sub: Class, super_: Class, witness: Fact) raises LibError:
        """Declare a derived subclass relation between two classes.

        Args:
            sub: Subclass.
            super_: Superclass.
            witness: Checked implication witness fact.

        Raises:
            LibError: `KERNEL` for another statement, a cycle, arities no longer coregular, a stale handle or a refused
                row; `WRONG_KERNEL` for another session's handle; `LIMIT`. Failure leaves the session as it was.
        """
        _alive(self._state[])
        _same(self._state, sub._state)
        _same(self._state, super_._state)
        _same(self._state, witness._state)
        sub._check()
        super_._check()
        witness._check()
        ref st = self._state[]
        st.fmt_charge(1)
        var marks = self._start()
        try:
            _ = st.engine.class_relation(UInt64(sub._decl), UInt64(super_._decl), UInt64(witness._decl), st.work)
            _settle(st)
        except e:
            raise _undone(st, marks, e, String("the class relation: ", e))

    def instance_definition(self, constant: Expr, type_args: List[TypeExpr],
                            body: Expr) raises LibError -> Fact:
        """Define an instance of an overloaded constant at explicit types.

        Type arguments with type variables give a generic instance definition, over those variables (as
        `InstanceDefinitionBuilder` makes); the body's type variables must be among them.

        Args:
            constant: Overloaded constant expression.
            type_args: Target type arguments.
            body: Defining body expression.

        Returns:
            The checked instance equation fact.

        Raises:
            LibError: `SHAPE` for an expression that is not an overloaded constant at its declared type (an applied
                one, or an instance `op[τ]`), another number of type arguments, or a body that is not closed;
                `KERNEL` for an overlapping instance definition,
                a body of another type or with another type variable, a stale handle or a refused row;
                `WRONG_KERNEL` for another session's handle; `LIMIT`. Failure leaves the session as it was.
        """
        _alive(self._state[])
        self._operand(constant)
        self._operand(body)
        for t in type_args:
            _own(self._state, t)
        ref st = self._state[]
        st.fmt_charge(UInt64(len(type_args)) + 1)
        var marks = self._start()
        var failure = LibErrorKind.KERNEL
        try:
            var shape = _overloaded_shape(st, st.syntax[constant._row].node)
            var params = shape[1]
            if not shape[0]:
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, "only an overloaded constant has instance definitions")
            if not shape[2]:
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, "give the overloaded constant at its declared type, as its class's parameter is")
            if len(type_args) != params:
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, String("an instance definition takes one type per parameter: ", params, ", not ",
                                   len(type_args)))
            if _has_local(st, st.syntax[body._row].node):
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, "the body is not closed")
            var types = List[UInt64]()
            var children = List[NodeId]()
            for t in type_args:
                types.append(UInt64(st.types[t._row].node))
                children.append(NodeId(st.types[t._row].node))
            var head = UInt64(shape[3])
            var r = st.engine.define_instance(head, Span(types), UInt64(st.syntax[body._row].node), st.work)
            var decl = r[0].index
            _settle(st)
            # The equation as authored: the constant at the type arguments, `=`, the body.
            var node = st.engine.w[].intern_node(HeadId(shape[3]), 0, Span(children), st.work).index
            _ = _node_type(st, node)
            var atom = _atom_row(st, node, format_syntax(st, constant._row))
            var equation = _build_expr(st, _OP_EQ, atom, [body._row], String("="), -1)
            _settle(st)
            st.tables.fact_rows[Int(decl)] = equation
            return Fact(self._state, st.epoch, decl, st.syntax[equation].node)
        except e:
            raise _undone(st, marks, e, String("the instance definition: ", e), failure)

    def specification(self, names: List[String], witness: Fact) raises LibError -> Specification:
        """Declare constants by existential specification from a checked witness.

        Args:
            names: Fresh constant names matching the existential binders.
            witness: Checked existential fact.

        Returns:
            The specification handle.

        Raises:
            LibError: `SHAPE` for no names, an empty or repeated name, `Prop`, or a witness not authored with k leading
                universals and k antecedents; `UNSUPPORTED` for a witness without an authored statement, or one that is
                itself a declaration's later part (a law), which the kernel might accept, for now; `KERNEL`
                for a used name, a witness of another form, a stale handle or a refused row; `WRONG_KERNEL` for
                another session's witness; `LIMIT`. Failure leaves the session as it was.
        """
        _alive(self._state[])
        _own(self._state, witness)
        ref st = self._state[]
        var k = len(names)
        if k == 0:
            raise LibError(LibErrorKind.SHAPE, "a specification needs at least one name")
        for i in range(k):
            if names[i].byte_length() == 0 or names[i] == "Prop":
                raise LibError(LibErrorKind.SHAPE, "a specified constant needs a name")
            for j in range(i):
                if names[j] == names[i]:
                    raise LibError(LibErrorKind.SHAPE, String("the name ", names[i], " repeats"))
            st.fmt_charge(UInt64(names[i].byte_length()) + 1)
        var authored = st.tables.fact_rows.get(_fact_key(witness._decl, witness._part))
        if not authored or witness._part != 0:
            raise LibError(LibErrorKind.UNSUPPORTED, "a specification's witness needs an authored statement")
        # The authored witness: k universals, then k antecedents.
        var body = authored.value()
        for _ in range(k):
            if st.syntax[body].form != 3:
                raise LibError(LibErrorKind.SHAPE, "the witness has fewer leading universals than names")
            body = st.syntax[body].args[0]
        for _ in range(k):
            if not _infix(st, body, "→"):
                raise LibError(LibErrorKind.SHAPE, "the witness has fewer antecedents than names")
            body = st.syntax[body].args[1]
        # Preserve authored order before normalization can erase the law's variables.
        var explicit_header = Int(witness._decl) in st.tables.header_params
        var header = List[UInt32]()
        if explicit_header:
            header = _declaration_header(st, witness._decl)
        var marks = self._start()
        try:
            if not explicit_header:
                header = _first_tvars(st, st.syntax[authored.value()].node)
            var pools = List[UInt64]()
            for name in names:
                var pool = _pool(st, name)
                if st.engine.constant(pool, st.work) & UNKNOWN == 0:
                    raise LibError.from_kind(ErrorKind.NAME_CLASH, String("a constant named ", name, " is already declared"))
                pools.append(pool)
            var r = st.engine.specify(Span(pools), witness._decl, st.work)
            var d = r[0].index
            _settle(st)
            # Each constant at its own type: the witness's i-th quantifier's type (Definition S-3).
            var constants = List[Int]()
            var out = authored.value()
            for i in range(k):
                var binder = st.syntax[out].binder
                var local = st.syntax[binder].local
                var kind = _local_type(st, local)
                var used = _first_tvars(st, kind)
                st.fmt_charge(UInt64(len(used) + len(header)) + 1)
                var present = Dict[UInt32, Bool]()
                for parameter in used:
                    present[parameter] = True
                var filtered = List[UInt32](capacity=len(used))
                for parameter in header:
                    if parameter in present:
                        filtered.append(parameter)
                st.tables.header_params.set(_fact_key(d, UInt32(i + 1)), filtered^)
                var head = st.engine.constant(pools[i], st.work)
                var node = UInt32(st.engine.constant_term(head, UInt64(kind), st.work))
                var atom = _atom_row(st, node, names[i].copy())
                constants.append(atom)
                var memo = Dict[Int, Int]()
                out = _substitute(st, st.syntax[out].args[0], local, atom, memo)
            for _ in range(k):
                out = st.syntax[out].args[1]
            _settle(st)
            st.tables.header_params.set(_fact_key(d, r[1]), header^)
            st.tables.fact_rows[_fact_key(d, r[1])] = out
            var law = Fact(self._state, st.epoch, d, st.syntax[out].node, part=r[1])
            return Specification(self._state, st.epoch, d, constants^, law)
        except e:
            raise _undone(st, marks, e, String("the specification: ", e))

    def subset(self, name: String, predicate: Expr, inhabited: Fact,
               abs_name: Optional[String] = None, rep_name: Optional[String] = None) raises LibError -> Subset:
        """Declare a subset type directly from a predicate and nonemptiness witness.

        Args:
            name: Fresh subset type name.
            predicate: Characteristic predicate `P : τ -> Prop`.
            inhabited: Checked witness `∃x. P(x)`.
            abs_name: Optional abstraction constant name.
            rep_name: Optional representation constant name.

        Returns:
            The subset type handle.

        Raises:
            LibError: `SHAPE` for an empty name, `Prop`, a predicate that is not closed or not a predicate,
                empty or equal abstraction and representation names, or a name a constant already has;
                `UNSUPPORTED` for a predicate not authored as a λ; `KERNEL` for a used type name, a witness of
                another statement, a predicate with type variables, a stale handle or a refused row; `WRONG_KERNEL` for
                another session's handle; `LIMIT`. Failure leaves the session as it was.
        """
        return self._subset(name, predicate, inhabited, abs_name=abs_name, rep_name=rep_name)

    def subset(self, name: String, predicate: Expr, inhabited: Fact, type_params: List[TypeExpr],
               abs_name: Optional[String] = None, rep_name: Optional[String] = None) raises LibError -> Subset:
        """Declare a subset type with explicit type parameters from a predicate and witness.

        Args:
            name: Fresh subset type name.
            predicate: Characteristic predicate `P : τ -> Prop`.
            inhabited: Checked witness `∃x. P(x)`.
            type_params: Ordered type parameters.
            abs_name: Optional abstraction constant name.
            rep_name: Optional representation constant name.

        Returns:
            The subset type handle.

        Raises:
            LibError: `SHAPE` for an empty name, `Prop`, a predicate that is not closed or not a predicate,
                empty or equal abstraction and representation names, or a name a constant already has;
                `UNSUPPORTED` for a predicate not authored as a λ; `KERNEL` for a used type name, a witness of
                another statement, a predicate with type variables, a stale handle or a refused row; `WRONG_KERNEL` for
                another session's handle; `LIMIT`. Failure leaves the session as it was.
        """
        return self._subset(name, predicate, inhabited, type_params, abs_name, rep_name)

    def _subset(self, name: String, predicate: Expr, inhabited: Fact,
               parameters: List[TypeExpr] = List[TypeExpr](), abs_name: Optional[String] = None,
               rep_name: Optional[String] = None) raises LibError -> Subset:
        # A subset type from its predicate and witness, over the given type parameters.
        _alive(self._state[])
        self._operand(predicate)
        _own(self._state, inhabited)
        for t in parameters:
            _own(self._state, t)
        ref st = self._state[]
        if name.byte_length() == 0 or name == "Prop":
            raise LibError(LibErrorKind.SHAPE, "a subset needs a name")
        var abs_name_ = abs_name.value() if abs_name else String(name, "_abs")
        var rep_name_ = rep_name.value() if rep_name else String(name, "_rep")
        if abs_name_.byte_length() == 0 or rep_name_.byte_length() == 0 or abs_name_ == rep_name_:
            raise LibError(LibErrorKind.SHAPE, "a subset's functions need two distinct names")
        st.fmt_charge(UInt64(name.byte_length() + abs_name_.byte_length() + rep_name_.byte_length()) * 2 + 32)
        var marks = self._start()
        var failure = LibErrorKind.KERNEL
        try:
            var pnode = st.syntax[predicate._row].node
            if _has_local(st, pnode):
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, "the predicate is not closed")
            var sigma = _predicate_domain(st, pnode)
            if sigma == NONE:
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, "the predicate is not of type σ → Prop")
            # σ as authored, for the second law's variable: the predicate's λ binder's type.
            var pbinder = st.syntax[predicate._row].binder
            if pbinder < 0 or st.syntax[pbinder].type_id < 0:
                failure = LibErrorKind.UNSUPPORTED
                raise LibError(LibErrorKind.KERNEL, "a subset's predicate is authored as a λ for now")
            var sigma_row = st.syntax[pbinder].type_id
            var pool = _pool(st, name)
            var abs_pool = _pool(st, abs_name_)
            var rep_pool = _pool(st, rep_name_)
            if st.engine.type_operator(pool, st.work) & UNKNOWN == 0:
                raise LibError.from_kind(ErrorKind.NAME_CLASH, String("a type named ", name, " is already declared"))
            for named in [(abs_pool, abs_name_), (rep_pool, rep_name_)]:
                if st.engine.constant(named[0], st.work) & UNKNOWN == 0:
                    failure = LibErrorKind.SHAPE
                    raise LibError.from_kind(ErrorKind.NAME_CLASH, String("a constant named ", named[1], " is already declared"))
            var params = List[UInt32]()
            var param_rows = List[Int]()
            var param_nodes = List[UInt64]()
            for t in parameters:
                params.append(st.types[t._row].node)
                param_rows.append(t._row)
                param_nodes.append(UInt64(st.types[t._row].node))
            var r = st.engine.define_type_from_witness(pool, abs_pool, rep_pool, params, pnode, inhabited._decl,
                                                       st.work)
            var d = r[0].index
            _settle(st)
            var op = st.engine.type_operator(pool, st.work)
            var kappa = UInt32(st.engine.type_application(op, Span(param_nodes), st.work))
            st.types.append(_DagTypeSyntax(kappa, name.copy(), -1, -1, param_rows^))
            var kind = len(st.types) - 1
            var abs_node = UInt32(st.engine.constant_term(st.engine.constant(abs_pool, st.work),
                                                          UInt64(_arrow_node(st, sigma, kappa)), st.work))
            var rep_node = UInt32(st.engine.constant_term(st.engine.constant(rep_pool, st.work),
                                                          UInt64(_arrow_node(st, kappa, sigma)), st.work))
            var abs_row = _atom_row(st, abs_node, abs_name_.copy())
            var rep_row = _atom_row(st, rep_node, rep_name_.copy())
            # The laws authored over a variable `value` of each law's type.
            var laws = List[Int]()
            for part in range(2):
                var carrier = kappa if part == 0 else sigma
                var local = UInt32(st.engine.variable(_pool(st, "·value"), UInt64(carrier), st.work))
                var value = _atom_row(st, UInt32(st.engine.variable_term(UInt64(local), st.work)), String("value"),
                                      kind if part == 0 else sigma_row, local)
                var inner = _build_expr(st, _OP_APPLY, rep_row if part == 0 else abs_row, [value], String(), -1)
                var outer = _build_expr(st, _OP_APPLY, abs_row if part == 0 else rep_row, [inner], String(), -1)
                var statement = _build_expr(st, _OP_EQ, outer, [value], String("="), -1)
                if part == 1:
                    var holds = _build_expr(st, _OP_APPLY, predicate._row, [value], String(), -1)
                    statement = _build_expr(st, _OP_EQ, holds, [statement], String("="), -1)
                laws.append(_build_expr(st, _OP_FORALL, statement, List[Int](), String("∀"), value))
            _settle(st)
            st.budget.charge(UInt64(len(params)) * 2 + 2)
            st.tables.header_params.set(_fact_key(d, 3), params.copy())
            st.tables.header_params.set(_fact_key(d, 4), params^)
            st.tables.fact_rows[_fact_key(d, 3)] = laws[0]
            st.tables.fact_rows[_fact_key(d, 4)] = laws[1]
            var abs_rep = Fact(self._state, st.epoch, d, st.syntax[laws[0]].node, part=3)
            var rep_abs = Fact(self._state, st.epoch, d, st.syntax[laws[1]].node, part=4)
            return Subset(self._state, st.epoch, d, kind, abs_row, rep_row, abs_rep, rep_abs, op, name,
                             len(parameters))
        except e:
            raise _undone(st, marks, e, String("the subset ", name, ": ", e), failure)

    def subset(self, name: String) raises LibError -> SubsetBuilder:
        """Start a generic subset type builder.

        Args:
            name: Fresh subset type name.

        Returns:
            A subset builder.

        Raises:
            LibError: `SHAPE` for an empty name or `Prop`.
        """
        _alive(self._state[])
        if name.byte_length() == 0 or name == "Prop":
            raise LibError(LibErrorKind.SHAPE, "a subset needs a name")
        return SubsetBuilder(self._state, name)

    def instance_definition(self, constant: Expr) raises LibError -> InstanceDefinitionBuilder:
        """Start an instance definition builder for an overloaded constant expression.

        Args:
            constant: Overloaded constant expression at its declared type.

        Returns:
            An instance definition builder.

        Raises:
            LibError: `KERNEL` for a stale handle; `WRONG_KERNEL` for another session's.
        """
        _alive(self._state[])
        self._operand(constant)
        return InstanceDefinitionBuilder(self._state, constant)

    def define(self, name: String, body: Expr, transparent: Bool = True, *,
               header_params: Optional[List[TypeExpr]] = None) raises LibError -> Definition:
        """Define a closed constant by a body expression.

        Args:
            name: Fresh constant name.
            body: Closed defining expression.
            transparent: Whether explicit conversion may unfold this definition.
            header_params: Optional explicit type parameter order.

        Returns:
            The definition handle.

        Raises:
            LibError: `SHAPE` for a used name or a body that is not closed; `KERNEL` for a stale
                handle or a refused row; `LIMIT`.
        """
        self._operand(body)
        ref st = self._state[]
        if name in st.tables.names:
            raise LibError(LibErrorKind.SHAPE, String("a fact named ", name, " is already registered"))
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        var header = List[UInt32]()
        if header_params:
            header = _checked_header(self._state, body, header_params.value())
        var marks = self._start()
        var failure = LibErrorKind.KERNEL
        try:
            var pool = _pool(st, name)
            if st.engine.constant(pool, st.work) & UNKNOWN == 0:
                failure = LibErrorKind.SHAPE
                raise LibError.from_kind(ErrorKind.NAME_CLASH, String("a constant named ", name, " is already declared"))
            if _has_local(st, st.syntax[body._row].node) or _authored_has_free_local(st, body._row):
                # A scoped body is refused (including computationally erased witnesses).
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, "the body is not closed")
            var d = st.engine.define_constant(pool, UInt64(st.syntax[body._row].node), st.work,
                                              transparent=transparent).index
            _settle(st)
            var view = st.engine.w[].view()
            var sigma = view.decl_operand(DeclId(d), 1)
            var params = Int(view.decl_operand(DeclId(d), 4))
            var head = st.engine.constant(pool, st.work)
            var node = UInt32(st.engine.constant_term(head, UInt64(sigma), st.work))
            var atom = _atom_row(st, node, name.copy())
            var equation = _build_expr(st, _OP_EQ, atom, [body._row], String("="), -1)
            _settle(st)
            # The equation is the definition's, cited through it, not a fact by name.
            st.tables.fact_rows[Int(d)] = equation
            if header_params:
                st.tables.header_params.set(Int(d), header^)
            return Definition(self._state, st.epoch, d, atom, equation, st.syntax[equation].node, params)
        except e:
            raise _undone(st, marks, e, String("the definition ", name, ": ", e.message), failure)

    def acu_operator(self, operator: Expr, unit: Optional[Expr], associativity: Fact,
                     commutativity: Fact, identity: Optional[Fact] = None) raises LibError -> Declaration:
        """Register an associative-commutative(-unital) canonical operator.

        Args:
            operator: Binary operator expression.
            unit: Optional identity element.
            associativity: Checked associativity fact.
            commutativity: Checked commutativity fact.
            identity: Optional checked identity fact.

        Returns:
            The ACU registration declaration handle.

        Raises:
            LibError: `SHAPE` for a unit without its law or a law without its unit, or a law that is a part of a
                declaration (a specification's or a type definition's law); `KERNEL` for a stale or foreign
                handle, or a declaration the kernel refuses (a law of another statement, an operator that is not an
                instance); `LIMIT`.
        """
        _alive(self._state[])
        self._operand(operator)
        for f in [associativity, commutativity]:
            _own(self._state, f)
            _whole_law(f)
        if Bool(unit) != Bool(identity):
            raise LibError(LibErrorKind.SHAPE, "an ACU operator's unit and its law go together")
        if unit:
            self._operand(unit.value())
        if identity:
            _same(self._state, identity.value()._state)
            identity.value()._check()
            _whole_law(identity.value())
        ref st = self._state[]
        var marks = self._start()
        try:
            var u = UInt64(st.syntax[unit.value()._row].node) if unit else UInt64.MAX
            var ul = identity.value()._decl if identity else NONE
            var d = st.engine.declare_acu_operator(UInt64(st.syntax[operator._row].node), u, associativity._decl,
                                                   commutativity._decl, ul, st.work).index
            _settle(st)
            return Declaration(self._state, st.epoch, d)
        except e:
            raise _undone(st, marks, e, String("the ACU operator: ", e))

    def literal_kind(self, name: String, implementation: LiteralImpl, carrier: TypeExpr, domain: Optional[Expr],
                     bindings: List[Tuple[LiteralOp, Expr]], laws: List[Tuple[LiteralLaw, Fact]],
                     base: Optional[Declaration] = None) raises LibError -> Declaration:
        """Declare a checked literal kind on a carrier type.

        Args:
            name: Fresh kind name.
            implementation: Kernel literal implementation.
            carrier: Carrier type.
            domain: Optional domain predicate.
            bindings: Operation bindings.
            laws: Checked law facts.
            base: Optional base literal kind for polynomials.

        Returns:
            The literal-kind declaration handle.

        Raises:
            LibError: `SHAPE` for a law that does not exist or a law that is a part of a declaration; `KERNEL` for a
                stale or foreign handle, or a kind the kernel refuses (a missing or wrong law, a binding of another
                type); `LIMIT`.
        """
        _alive(self._state[])
        _own(self._state, carrier)
        if domain:
            self._operand(domain.value())
        for b in bindings:
            self._operand(b[1])
        var codes = List[Tuple[Int, UInt32]]()
        for l in laws:
            _own(self._state, l[1])
            _whole_law(l[1])
            var code = law_code(l[0])
            if code < 0:
                raise LibError(LibErrorKind.SHAPE, "a literal law that does not exist")
            codes.append((code, l[1]._decl))
        if base:
            _same(self._state, base.value()._state)
            base.value()._check()
        ref st = self._state[]
        st.fmt_charge(UInt64(name.byte_length()) + 1)
        var marks = self._start()
        try:
            var binds = List[Tuple[Int, UInt64]]()
            for b in bindings:
                binds.append((Int(b[0].code), UInt64(st.syntax[b[1]._row].node)))
            var dom = UInt64(st.syntax[domain.value()._row].node) if domain else UInt64.MAX
            var d = st.engine.declare_literal_kind(_pool(st, name), UInt32(implementation.code),
                                                   UInt64(st.types[carrier._row].node), dom, binds, codes,
                                                   base.value()._decl if base else NONE, st.work).index
            _settle(st)
            return Declaration(self._state, st.epoch, d)
        except e:
            raise _undone(st, marks, e, String("the literal kind ", name, ": ", e))

    def literal_kind_named(self, name: String) raises LibError -> Declaration:
        """Look up a registered literal kind declaration by name.

        The handle is the kind's declaration row, valid while the row is (G6); `literal` takes it. A session reopened
        over a sealed snapshot finds its kinds this way, as `import_fact` finds its facts.

        Args:
            name: Registered literal kind name.

        Returns:
            The checked literal kind declaration handle.

        Raises:
            LibError: `NO_MATCH` for a name no literal kind the session sees has; `SHAPE` for a closed session;
                `KERNEL` for an unreadable workspace; `LIMIT`.
        """
        _alive(self._state[])
        ref st = self._state[]
        var found: UInt32
        try:
            found = _literal_kind_named(st, name)
        except e:
            raise _failed(st, e, String("finding the literal kind: ", e))
        if found == NONE:
            raise LibError(LibErrorKind.NO_MATCH, String("no literal kind named ", name))
        # A snapshot's kind is issued at generation 0, valid whatever the session's transactions do; a kind the
        # session declared has the session's generation, as its own handles do.
        var generation = st.epoch
        try:
            if found < st.ws[][].view().counts_at(st.snapshot_seq)[T_DECL]:
                generation = 0
        except e:
            raise _kernel_error("finding the literal kind: ", e)
        return Declaration(self._state, generation, found)

    def literal(self, kind: Declaration, value: LiteralValue) raises LibError -> Expr:
        """Construct a checked literal expression.

        Args:
            kind: Literal-kind declaration handle.
            value: Literal value.

        Returns:
            The literal expression.

        Raises:
            LibError: `SHAPE` for a declaration that is not a literal kind or a value of another form; `KERNEL` for a
                stale or foreign handle; `LIMIT`.
        """
        _alive(self._state[])
        _own(self._state, kind)
        ref st = self._state[]
        var encoding: List[UInt8]
        var unit: Int
        try:
            encoding = _literal_encoding(st, kind._decl, value)
            unit = _literal_unit(st, kind._decl, value, encoding)
        except e:
            raise LibError(LibErrorKind.SHAPE, String("the literal: ", e))
        st.fmt_charge(UInt64(len(encoding)) + 1)
        if unit >= 0:
            # 0 and 1 have no atom: they are the instances the kind binds to `ZERO` and `ONE` (C1.4, K2.3).
            var bound: UInt32
            try:
                bound = st.ws[][].view().literal_binding(DeclId(kind._decl), unit)
            except e:
                raise _kernel_error("the literal: ", e)
            if bound == NONE:
                raise LibError(LibErrorKind.SHAPE, "the literal: the kind binds no instance to ZERO or ONE")
            return Expr(self._state, st.epoch, _atom_row(st, bound, String(value)))
        var marks = self._start()
        try:
            var node = UInt32(st.engine.literal(kind._decl, encoding, st.work))
            _settle(st)
            return Expr(self._state, st.epoch, _atom_row(st, node, String(value)))
        except e:
            raise _undone(st, marks, e, String("the literal: ", e))

    def transaction(self) raises LibError -> Transaction:
        """Open a nested transaction scope.

        Returns:
            The transaction handle.

        Raises:
            LibError: `KERNEL` when the workspace refuses a child; `LIMIT`.
        """
        _alive(self._state[])
        ref st = self._state[]
        try:
            return Transaction(self._state, _open_scope(st))
        except e:
            raise _failed(st, e, String("opening a transaction: ", e))

    def snapshot(self) raises LibError -> TheorySnapshot:
        """Take a lightweight rollback snapshot of the current session state.

        Every row built so far is decided and checked first, so the snapshot
        lies at the verified end of the workspace.

        Returns:
            The theory snapshot.

        Raises:
            LibError: `SHAPE` while a transaction is open or for a merged fork; `LIMIT` when the allowance cannot pay
                for copying the tables (one unit per entry); `KERNEL` when the kernel refuses a row built so far.
        """
        _alive(self._state[])
        ref st = self._state[]
        if len(st.scopes) > 0:
            raise LibError(LibErrorKind.SHAPE, "snapshot with a transaction open: commit or discard it first")
        var size = st.tables.snapshot_cost()
        _begin(st)
        st.fmt_charge(size)
        try:
            _settle(st)
            var tables = _Scope(st.ws, st.engine.mark(), st.epoch, len(st.truncations), 0, st)
            return TheorySnapshot(self._state, _SnapshotData(st.ws[][].mark(), tables^, st.epoch, st.forks, size))
        except e:
            raise _failed(st, e, String("taking a snapshot: ", e))

    def checkout(self, snapshot: TheorySnapshot) raises LibError:
        """Return to an earlier snapshot, charging rollback work.

        Args:
            snapshot: Snapshot taken from this session.

        Raises:
            LibError: `WRONG_KERNEL` for another session's snapshot; `SHAPE` while a transaction is open, when a fork
                was made after the snapshot (its rows lie over the snapshot's; this holds even once that fork is
                merged or dropped, since forks are counted, not tracked) or for a merged fork; `KERNEL` for a
                stale snapshot, one a later return went below, or a truncation the workspace refuses; `LIMIT` when
                the allowance cannot pay for copying the tables back, before anything changes.
        """
        self._return(snapshot, True)

    def rollback(self, snapshot: TheorySnapshot) raises LibError:
        """Return to an earlier snapshot without charging rollback work.

        Args:
            snapshot: Snapshot taken from this session.

        Raises:
            LibError: On invalid snapshot, open transaction, or later fork.
        """
        self._return(snapshot, False)

    def _return(self, snapshot: TheorySnapshot, charge: Bool) raises LibError:
        _same(self._state, snapshot._state)
        _alive(self._state[])
        ref st = self._state[]
        ref data = snapshot._data[]
        if len(st.scopes) > 0:
            raise LibError(LibErrorKind.SHAPE, "checkout with a transaction open: commit or discard it first")
        if st.forks > data.forks:
            raise LibError(LibErrorKind.SHAPE, "a fork was made after the snapshot: its rows lie over the snapshot's")
        if not _snapshot_live(st, data):
            raise LibError(LibErrorKind.KERNEL, "stale snapshot (G6): a later return went below it")
        _begin(st)
        if charge:
            st.fmt_charge(data.size)
        try:
            _truncate(st, _Marks(data.ws, data.tables.engine))
        except e:
            raise _kernel_error("returning to the snapshot: ", e)
        _restore(st, data.tables)

    def merge(self, fork: Self) raises LibError:
        """Merge a forked child session back into this session.

        This session must not have declared or made a variable since the fork, so that the fork's theory and frame
        chain extend this session's.

        Args:
            fork: A live fork of this session.

        Raises:
            LibError: `SHAPE` for a session that is not this session's fork, a merged fork, a transaction open in
                either session, a declaration or a variable this session made since the fork, or a variable name both
                made since the fork; `FORMAT` for a claim the two sessions registered differently on a frame from before
                the fork; `LIMIT` when the allowance cannot pay for the merge, before anything changes; `KERNEL` when
                the kernel refuses a row of the fork or the workspace refuses the commit. Decided after the fork's
                rows are committed (D11): `SHAPE` for a variable the fork recorded that is one this session recorded
                since the fork (the same binding site, also when it is the same variable, such as one copy made in
                two sibling forks), and `FORMAT` for claims of one decider on one frame that differ. These close the
                fork and leave this session unchanged: the committed rows are truncated before any table changes.
        """
        _alive(self._state[])
        if Pointer(to=self._state[]) == Pointer(to=fork._state[]):
            raise LibError(LibErrorKind.SHAPE, "a session does not merge itself")
        ref st = self._state[]
        ref fs = fork._state[]
        _alive(fs)
        if fs.fork_of != _address(st):
            raise LibError(LibErrorKind.SHAPE, "not a fork of this session")
        if len(st.scopes) > 0 or len(fs.scopes) > 0:
            raise LibError(LibErrorKind.SHAPE, "merge with a transaction open: commit or discard it first")
        var decls: UInt32
        try:
            var view = st.ws[][].view()
            decls = view.counts_at(view.top())[T_DECL]
        except e:
            raise _kernel_error("reading the session's workspace: ", e)
        if decls != fs.fork_decls:
            raise LibError(LibErrorKind.SHAPE, "this session has declared since the fork")
        # A variable this session made since the fork lies on its own frame chain, which the fork's does not extend:
        # the merged engine's top would drop it, and its live handles would fail.
        if st.engine.top != fs.fork_top:
            raise LibError(LibErrorKind.SHAPE, "this session has made a variable since the fork")
        for item in fs.tables.bound_names.items():
            if item.value >= fs.fork_syntax and item.key in st.tables.bound_names:
                raise LibError(LibErrorKind.SHAPE, String("a variable named ", item.key, " was made in both sessions"))
        # A frame from before the fork is both sessions': a claim either registered on it must agree with the other's,
        # as a second registration in one session must. Reading them is charged with the merge.
        var compared = UInt64(0)
        for item in fs.tables.claims.items():
            compared += 1
            if UInt32(item.key) >= fs.fork_contexts or item.key not in st.tables.claims:
                continue
            var mine = _registered(st.tables.claims, item.key).copy()
            compared += _claims_size(item.value)
            for theirs in item.value:
                _ = _add_claim(mine, theirs)
        var spent = fs.fork_work - fs.budget.remaining if fs.fork_work > fs.budget.remaining else UInt64(0)
        _begin(st)
        var remapped = UInt64(2 * (len(fs.syntax) - fs.fork_syntax) + len(fs.types) - fs.fork_types)
        # The fork's tables are translated, and this session's frames, claims and copies are copied under them.
        # The claims are combined per claim after the commit (D11): this session's and the fork's.
        var kept = UInt64(len(st.tables.frame_rows) + st.tables.claim_count() + fs.tables.claim_count() + len(st.tables.rebound)
                          + len(st.tables.rebound_origin) + len(st.tables.recorded) + len(fs.tables.recorded)) + compared
        _charge_transition(st.budget, spent,
                           _with_definition_history(fs, remapped + fs.tables.snapshot_cost() + kept + fs.definition_arguments))
        _begin(fs)
        try:
            _settle(fs)
        except e:
            raise _failed(fs, e, String("merging the fork: ", e))
        try:
            _merge_fork(st, fs, spent)
        except e:
            raise _failed(st, e, String("merging the fork: ", e), e.kind)

    def symbol(self, name: String) raises LibError -> ConstantBuilder:
        """Start a generic constant declaration header.

        Args:
            name: Fresh constant name.

        Returns:
            A constant builder accepting `type_var` and `finish`.

        Raises:
            LibError: On invalid/duplicate name or exhaustion.
        """
        return dag_constant(self, name, overloaded=False)

    def overloaded(self, name: String) raises LibError -> ConstantBuilder:
        """Start an overloaded constant declaration header.

        Args:
            name: Fresh constant name.

        Returns:
            An overloaded constant builder accepting `type_var` and `finish`.

        Raises:
            LibError: On invalid/duplicate name or exhaustion.
        """
        return dag_constant(self, name, overloaded=True)

    def axiom(self, name: String) raises LibError -> AxiomBuilder:
        """Start a generic axiom header.

        Args:
            name: Fresh axiom name.

        Returns:
            An axiom builder accepting `type_var`, `var`, `given`, and `finish`.

        Raises:
            LibError: On invalid/duplicate name or exhaustion.
        """
        return dag_axiom(self, name)

    def definition(self, name: String, transparent: Bool = True) raises LibError -> DefinitionBuilder:
        """Start a generic definition header.

        Args:
            name: Fresh definition name.
            transparent: Whether explicit conversion may unfold this definition.

        Returns:
            A definition builder accepting `type_var`, `var`, and `finish`.

        Raises:
            LibError: On invalid/duplicate name or exhaustion.
        """
        return dag_definition(self, name, transparent)

    def theorem(self, name: String) raises LibError -> _DagProof:
        """Start a named theorem header before declaring its goal.

        Args:
            name: Fresh theorem name.

        Returns:
            An unfinished proof header.

        Raises:
            LibError: On invalid/duplicate name or exhaustion.
        """
        return dag_theorem(self, name)

    def theorem(self, name: String, target: Expr) raises LibError -> _DagProof:
        """Start a named theorem with its target proposition fixed.

        Args:
            name: Fresh theorem name.
            target: Goal proposition.

        Returns:
            An unfinished proof.

        Raises:
            LibError: On invalid name, target, or exhaustion.
        """
        return dag_theorem(self, name, target)

    def lemma(self, name: String) raises LibError -> _DagProof:
        """Start a named lemma header before declaring its goal.

        Args:
            name: Fresh lemma name.

        Returns:
            An unfinished proof header.

        Raises:
            LibError: On invalid/duplicate name or exhaustion.
        """
        return dag_lemma(self, name)

    def lemma(self, name: String, target: Expr) raises LibError -> _DagProof:
        """Start a named lemma with its target proposition fixed.

        Args:
            name: Fresh lemma name.
            target: Goal proposition.

        Returns:
            An unfinished proof.

        Raises:
            LibError: On invalid name, target, or exhaustion.
        """
        return dag_lemma(self, name, target)

    def proof(self) raises LibError -> _DagProof:
        """Start a forward proof whose conclusion is supplied to finish.

        Returns:
            A forward proof handle.

        Raises:
            LibError: On closed session or exhaustion.
        """
        return dag_proof(self)

    def transform(self, expression: Expr) raises LibError -> Transformation:
        """Start an independent checked expression transformation.

        Args:
            expression: Starting expression.

        Returns:
            A transformation handle.

        Raises:
            LibError: On foreign/stale expression or exhaustion.
        """
        var p = dag_proof(self)
        return p.transform(expression)

    def arithmetic(self, kind: TypeExpr) raises LibError -> Arithmetic:
        """Look up the bound arithmetic profile for a concrete carrier type.

        Args:
            kind: Carrier type.

        Returns:
            The carrier's arithmetic profile.

        Raises:
            LibError: If unbound or on invalid type/exhaustion.
        """
        return dag_arithmetic(self, kind)

    def arithmetic(self, kind: TypeExpr, zero: Expr, one: Expr, add: Expr, mul: Expr,
                   neg: Optional[Expr] = None) raises LibError -> Arithmetic:
        """Bind arithmetic notation on a concrete carrier type.

        Args:
            kind: Concrete carrier type.
            zero: Additive identity.
            one: Multiplicative identity.
            add: Binary addition.
            mul: Binary multiplication.
            neg: Optional unary negation.

        Returns:
            The carrier's arithmetic profile.

        Raises:
            LibError: On type mismatch, duplicate binding, or exhaustion.
        """
        return dag_arithmetic(self, kind, zero, one, add, mul, neg)

    def class_parameters(self, class_: Class) raises LibError -> List[Constant]:
        """Read a class's own overloaded parameters in declaration order.

        Args:
            class_: Live class of this session.

        Returns:
            Pinned `Constant` handles.

        Raises:
            LibError: On foreign/stale class or exhaustion.
        """
        return dag_class_parameters(self, class_)

    def specification_symbols(self, specification: Specification) raises LibError -> List[Constant]:
        """Read a specification's constants as pinned `Constant` handles in witness order.

        Args:
            specification: Live specification of this session.

        Returns:
            Pinned `Constant` handles.

        Raises:
            LibError: On foreign/stale specification or exhaustion.
        """
        return dag_specification_symbols(self, specification)

    def instance(self, kind: TypeExpr, class_: Class, witness: Step) raises LibError:
        """Declare a ground class instance from a closed checked step (such as `of_class`).

        Args:
            kind: Concrete type.
            class_: Target class.
            witness: Closed checked membership step.

        Raises:
            LibError: On open/invalid witness or exhaustion.
        """
        var published = _publish_closed_witness(self, witness)
        self.instance(kind, class_, published)

    def class_relation(self, sub: Class, super_: Class, witness: Step) raises LibError:
        """Declare a derived subclass relation from a closed checked step.

        Args:
            sub: Subclass.
            super_: Superclass.
            witness: Closed checked implication step.

        Raises:
            LibError: On open/invalid witness, cycle, or exhaustion.
        """
        var published = _publish_closed_witness(self, witness)
        self.class_relation(sub, super_, published)

    def instance_definition(self, constant: Constant) raises LibError -> InstanceDefinitionBuilder:
        """Start an instance definition builder for an overloaded `Constant`.

        Args:
            constant: Overloaded constant handle.

        Returns:
            An instance definition builder.

        Raises:
            LibError: `SHAPE` if not overloaded, or handle/exhaustion errors.
        """
        if not constant.is_overloaded():
            raise LibError(LibErrorKind.SHAPE, "instance_definition requires an overloaded constant")
        return self.instance_definition(constant._data[].formal)

    def instance_definition(self, constant: Constant, type_args: List[TypeExpr],
                            body: Expr) raises LibError -> Fact:
        """Define an instance of an overloaded `Constant` at explicit types.

        Args:
            constant: Overloaded constant handle.
            type_args: Target type arguments in header order.
            body: Defining body expression.

        Returns:
            The checked instance equation fact.

        Raises:
            LibError: `SHAPE` if not overloaded, or handle/exhaustion errors.
        """
        if not constant.is_overloaded():
            raise LibError(LibErrorKind.SHAPE, "instance_definition requires an overloaded constant")
        return self.instance_definition(constant._data[].formal, type_args, body)
