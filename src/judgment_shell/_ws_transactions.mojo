"""Transactions, snapshots of a `Session`, and forks: `Transaction`, `Retained`,
`TheorySnapshot`, the remapping of handles a commit retains, and a fork's state and merge.
"""
from ._ws_state import _take_workspace
from judgment_core import ErrorKind
from std.collections import Array, Dict
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import (
    NONE, T_CONTEXT, T_DECL, T_HEAD, T_LOCAL, T_NODE, T_PROOF, T_THEORY, TABLES, Translation, WorkspaceMark,
)
from judgment_core import WorkspaceSlot, WriterSource
from ._dag_proof import dag_theorem, _DagProof
from .errors import _charge, _kernel_error, LibError, LibErrorKind
from ._ws_snapshots import TheoremIdentity
from ._ws_state import (
    _begin, _combine_claims, _DagArithmeticData, _DagClaim, _DagState, _DagTypeArgument, _fact_key, _failed, _id,
    _keep_least, _mark, _rekey, _rekey_claims, _rekey_least, _remap_params, _remap_rigids, _Scope,
    _shift, _TheoremOrigin, _truncate,
)
from ._ws_rows import _record_in, _settle, TypeExpr
from ._ws_export import _open_slot
from ._ws_handles import Declaration, Definition, Expr, Fact, _own, Step, Subset
from .ws_session import Session


struct Retained(Movable):
    """What a committed transaction retains: replacement handles in the parent, in the order requested."""

    var _exprs: List[Expr]
    """The expressions."""
    var _types: List[TypeExpr]
    """The types."""
    var _facts: List[Fact]
    """The facts."""
    var _steps: List[Step]
    """The steps."""
    var _declarations: List[Declaration]
    """The declarations (ACU operators, literal kinds)."""
    var _definitions: List[Definition]
    """The definitions, including their defining equations and type schemes."""
    var _subsets: List[Subset]
    """The subset types with their constructors, operations and two checked laws."""

    def __init__(out self):
        """Internal; returned by `Transaction.commit`."""
        self._exprs = List[Expr]()
        self._types = List[TypeExpr]()
        self._facts = List[Fact]()
        self._steps = List[Step]()
        self._declarations = List[Declaration]()
        self._definitions = List[Definition]()
        self._subsets = List[Subset]()

    def expressions(self) -> List[Expr]:
        """Retained expressions in commit order.

        Returns:
            Replacement expression handles.
        """
        return self._exprs.copy()

    def types(self) -> List[TypeExpr]:
        """Retained types in commit order.

        Returns:
            Replacement type handles.
        """
        return self._types.copy()

    def facts(self) -> List[Fact]:
        """Retained facts in commit order.

        Returns:
            Replacement fact handles.
        """
        return self._facts.copy()

    def steps(self) -> List[Step]:
        """Retained checked steps in commit order.

        Returns:
            Replacement step handles.
        """
        return self._steps.copy()

    def declarations(self) -> List[Declaration]:
        """Retained declarations in commit order.

        Returns:
            Replacement declaration handles.
        """
        return self._declarations.copy()

    def definitions(self) -> List[Definition]:
        """Retained definitions in commit order.

        Returns:
            Replacement definition handles.
        """
        return self._definitions.copy()

    def subsets(self) -> List[Subset]:
        """Retained subset types in commit order.

        Returns:
            Replacement subset handles.
        """
        return self._subsets.copy()


def _retained_fact(state: ArcPointer[_DagState], tr: Translation, fact: Fact) -> Fact:
    # A type definition has two separately citable parts under one declaration.
    # A snapshot fact (generation 0) keeps generation 0 across commit so discarding an outer transaction
    # does not invalidate a pre-existing snapshot handle.
    var generation: UInt32 = 0 if fact._generation == 0 else state[].epoch
    var retained = Fact(state, generation, tr.index(T_DECL, fact._decl), tr.index(T_NODE, fact._statement), part=fact._part)
    retained._captured = fact._captured
    return retained


struct Transaction(ImplicitlyCopyable):
    """A nested scope of a `Session` over a child workspace, as `Session.transaction`: commit or
    discard it, innermost first."""

    var _state: ArcPointer[_DagState]
    var _open_epoch: UInt32

    def __init__(out self, state: ArcPointer[_DagState], open_epoch: UInt32):
        """Internal; transactions come from `Session.transaction`.

        Args:
            state: The session's state.
            open_epoch: The session's epoch when it opened, which names it.
        """
        self._state = state.copy()
        self._open_epoch = open_epoch

    def _innermost(self) raises LibError:
        ref st = self._state[]
        if len(st.scopes) == 0 or st.scopes[len(st.scopes) - 1].open_epoch != self._open_epoch:
            raise LibError(LibErrorKind.SHAPE,
                           "not the innermost open transaction (closed, or one opened inside it is open)")

    def discard(self) raises LibError:
        """Discard this transaction and invalidate handles created inside it.

        Raises:
            LibError: `SHAPE` for a closed transaction or one with an open transaction inside; `KERNEL` when the
                workspace refuses.
        """
        self._innermost()
        try:
            _discard_scope(self._state[])
        except e:
            raise _kernel_error("discarding the transaction: ", e)

    def commit(self, expressions: List[Expr] = List[Expr](), facts: List[Fact] = List[Fact](),
               types: List[TypeExpr] = List[TypeExpr](), definitions: List[Definition] = List[Definition](),
               subsets: List[Subset] = List[Subset](), steps: List[Step] = List[Step](),
               declarations: List[Declaration] = List[Declaration](),
               exprs: List[Expr] = List[Expr]()) raises LibError -> Retained:
        """Commit this transaction and return retained replacement handles.

        Retained facts and steps always keep their proof rows.

        Args:
            expressions: Expressions to retain.
            facts: Facts to retain.
            types: Types to retain.
            definitions: Definitions to retain.
            subsets: Subsets to retain.
            steps: Steps to retain.
            declarations: Declarations to retain.
            exprs: Alias for `expressions`.

        Returns:
            Replacement handles in the parent scope.

        Raises:
            LibError: `SHAPE` for a closed transaction or one with an open transaction inside; `KERNEL` for a stale
                or foreign handle, or a commit the workspace refuses, which discards the scope; `LIMIT` when the
                allowance cannot pay for the commit's adoption, raised before anything changes and leaving the
                scope open. The adoption is charged what the scope spent (a bound; it may overcharge until adoption
                translates the engine's caches instead of re-keying): a scope that spent more than half of what
                remained when it opened cannot commit, and must be discarded.
        """
        self._innermost()
        var all_exprs = List[Expr](capacity=len(exprs) + len(expressions))
        for e in exprs:
            _own(self._state, e)
            all_exprs.append(e)
        for e in expressions:
            _own(self._state, e)
            all_exprs.append(e)
        for t in types:
            _own(self._state, t)
        for f in facts:
            _own(self._state, f)
        for s in steps:
            _own(self._state, s)
        for k in declarations:
            _own(self._state, k)
        ref st = self._state[]
        st.fmt_charge(UInt64(len(definitions)) + UInt64(len(subsets)))
        for definition in definitions:
            _own(self._state, definition)
        for subset in subsets:
            _own(self._state, subset)
            st.fmt_charge(UInt64(subset._name.byte_length()))
        _begin(st)
        var tr: Translation
        try:
            tr = _commit_scope(st)
        except e:
            raise _failed(st, e, String("committing the transaction: ", e))
        var out = Retained()
        for e in all_exprs:
            out._exprs.append(Expr(self._state, st.epoch, e._row))
        for t in types:
            out._types.append(TypeExpr(self._state, st.epoch, t._row))
        for f in facts:
            out._facts.append(_retained_fact(self._state, tr, f))
        for s in steps:
            var retained = Step(self._state, st.epoch, tr.index(T_PROOF, s._proof), s._row, s._hyps[].copy(),
                                   s._local, s._name)
            if s._scheme:
                retained._scheme = _retained_fact(self._state, tr, s._scheme.value())
            out._steps.append(retained)
        for k in declarations:
            out._declarations.append(Declaration(self._state, st.epoch, tr.index(T_DECL, k._decl)))
        for d in definitions:
            out._definitions.append(Definition(self._state, st.epoch, tr.index(T_DECL, d._decl),
                d._atom, d._equation, tr.index(T_NODE, d._statement), d._params))
        for s in subsets:
            out._subsets.append(Subset(self._state, st.epoch, tr.index(T_DECL, s._decl), s._kind, s._abs, s._rep,
                _retained_fact(self._state, tr, s._abs_rep), _retained_fact(self._state, tr, s._rep_abs),
                UInt64(tr.index(T_HEAD, UInt32(s._head))), s._name, s._arity, retained=True))
        return out^


def _open_scope(mut st: _DagState) raises LibError -> UInt32:
    # A child workspace over the session's verified rows becomes the session's and the engine's; the parent stays idle
    # (it cannot be truncated while the child is open, so the session writes nothing to it).
    st.fmt_charge(st.tables.snapshot_cost())
    # The child sees the parent's verified rows only: every row the engine wrote (its setup's names included) is
    # decided and checked first, or the child would reuse their ids under the engine's caches.
    _settle(st)
    var view = st.ws[][].view()
    var decls = view.counts_at(view.top())[T_DECL]
    var child = st.ws[][].child()
    var slot = ArcPointer(WorkspaceSlot(child^))
    var mark = st.engine.mark()
    st.epoch += 1
    st.scopes.append(_Scope(st.ws, mark, st.epoch, len(st.truncations), decls, st))
    st.engine.w = WriterSource(slot)
    st.ws = slot^
    return st.epoch


def _close_scope(mut st: _DagState, var sc: _Scope):
    # The scope's handles become stale; the child's truncations named the child's ids.
    while len(st.truncations) > sc.truncations:
        _ = st.truncations.pop()
    st.epoch += 1
    st.closed.append((sc.open_epoch, st.epoch))


def _restore(mut st: _DagState, sc: _Scope):
    # The session's tables as the scope found them: the child's declaration ids are the parent's next ones, so no
    # entry made inside may survive to name a later parent declaration.
    st.tables = sc.tables.copy()
    st.import_names = None


def _discard_scope(mut st: _DagState) raises LibError:
    var sc = st.scopes.pop()
    st.engine.w = WriterSource(sc.parent)
    st.engine.truncate(sc.engine)
    var child = _take_workspace(st)
    child^.discard()
    st.ws = sc.parent.copy()
    st.charged_seq = min(st.charged_seq, UInt64(st.ws[][].view().top()))
    _restore(st, sc)
    _close_scope(st, sc^)


def _commit_scope(mut st: _DagState) raises LibError -> Translation:
    # The child is decided and checked, committed into the parent, and the engine continues there; the session's
    # tables are remapped through the translation; the parent's new rows are decided and checked. A refused commit
    # has rolled the parent back and consumed the child: the scope is discarded.
    _settle(st)
    var view = st.ws[][].view()
    var counts = view.counts_at(view.top())
    var end = counts[T_DECL]
    # Adopting the committed declarations runs after the commit, which is irreversible: it is charged here, while a
    # refusal (LIMIT) still changes nothing and leaves the scope open (G-atomic). Its bound is what the child spent:
    # adoption interns the declarations' names and keys their statements, work the child did declaring them (a row
    # count does not bound keying).
    # Remapping the session's tables after the commit is prepaid here too (`_remap_cost`): charged after the
    # commit, a LIMIT would leave the rows committed and the scope closed while the call reports a failure.
    var opened = st.scopes[len(st.scopes) - 1].remaining
    var syntax_first = st.scopes[len(st.scopes) - 1].syntax_len
    var types_first = st.scopes[len(st.scopes) - 1].types_len
    var rows = opened - st.budget.remaining if opened > st.budget.remaining else UInt64(0)
    _charge_transition(st.budget, rows, _remap_cost(st))
    var arguments = _prepare_definition_arguments(st, syntax_first, st.scopes[len(st.scopes) - 1].open_epoch, st.epoch + 1)
    var sc = st.scopes.pop()
    var child = _take_workspace(st)
    var tr: Translation
    try:
        tr = child^.commit(sc.parent[][], st.work)
    except e:
        st.engine.w = WriterSource(sc.parent)
        st.engine.truncate(sc.engine)
        st.ws = sc.parent.copy()
        _restore(st, sc)
        _close_scope(st, sc^)
        raise e
    var committed = List[UInt32]()
    for d in range(Int(sc.decls), Int(end)):
        committed.append(tr.index(T_DECL, UInt32(d)))
    # The engine's adoption runs on the saturating allowance; the session prepaid it above (`rows`).
    st.engine.after_commit(WriterSource(sc.parent), sc.engine, tr, committed, UInt64.MAX)
    st.ws = sc.parent.copy()
    # The committed rows were paid for in the child.
    st.charged_seq = UInt64(st.ws[][].view().top())
    _remap(st, tr, counts, arguments, syntax_first, types_first)
    _close_scope(st, sc^)
    _settle(st)
    return tr^


def _prepare_definition_arguments(st: _DagState, first: Int, closing: UInt32, generation: UInt32,
                                  type_prefix: Int = 0, type_offset: Int = 0
                                  ) raises LibError -> Dict[Int, ArcPointer[List[_DagTypeArgument]]]:
    """Stage detached receipt lists before committing or copying a workspace.

    The caller prepays this finite syntax/receipt traversal and each receipt's complete scope/truncation history in its transition cost. Source-invalid receipts stay
    poisoned; valid receipts in the closing scope are reissued. Earlier generations remain outside nested scopes.
    Forks use closing=0 to rebase the owner's generation domain; merge also shifts authored type-row indices.
    """
    var result = Dict[Int, ArcPointer[List[_DagTypeArgument]]]()
    for i in range(first, len(st.syntax)):
        var actual = st.syntax[i].definition_args.copy()
        if not actual:
            continue
        var copied = List[_DagTypeArgument](capacity=len(actual.value()[]))
        for argument in actual.value()[]:
            var live = argument.row >= 0 and argument.row < len(st.types)
            if live:
                live = st.valid(argument.generation, T_NODE, st.types[argument.row].node)
            var row = _shift(argument.row, type_prefix, type_offset) if live else -1
            var epoch = generation if argument.generation >= closing else argument.generation
            copied.append(_DagTypeArgument(row, epoch))
        result[i] = ArcPointer(copied^)
    return result^


def _charge_transition(mut budget: Budget, adopted: UInt64, remapped: UInt64) raises LibError:
    # Check both costs without adding them in UInt64. A refused transition can retry with its original allowance.
    var after = budget
    _charge(after, adopted)
    _charge(after, remapped)
    budget = after


def _with_definition_history(st: _DagState, base: UInt64) -> UInt64:
    # Every receipt can visit each scope/truncation record once. Saturation prevents admission overflow.
    var visits = UInt64(len(st.closed)) + UInt64(len(st.truncations))
    if visits and st.definition_arguments > (UInt64.MAX - base) // visits:
        return UInt64.MAX
    return base + st.definition_arguments * visits


def _remap_cost(st: _DagState) -> UInt64:
    # One unit per entry `_remap` rewrites, and one.
    return _with_definition_history(st, UInt64(2 * len(st.syntax) + len(st.types) + len(st.tables.names) + len(st.tables.fact_rows) + len(st.tables.frame_rows)
        + st.tables.claim_count() + len(st.tables.rigid_scopes) + len(st.tables.origin) + len(st.tables.admitted) + len(st.tables.arithmetic)
        + len(st.tables.recorded))
        + st.tables.header_params.size() + st.definition_arguments + 1)


def _remap(mut st: _DagState, tr: Translation, counts: Array[UInt32, TABLES],
           arguments: Dict[Int, ArcPointer[List[_DagTypeArgument]]],
           syntax_first: Int = 0, types_first: Int = 0) raises LibError:
    # Every id the session keeps, in the parent's ids (an id below the child's prefix maps to itself).
    # Rows created before the committing scope opened already live in the parent's id space (or were already
    # tombstoned before it opened) and must not be mutated in place.
    # Prepaid by `_commit_scope` (`_remap_cost`), before the commit.
    # D11: entries two ids map onto one key keep the least row. A transaction's child deduplicates against everything
    # it sees, so its commit maps no two of its rows onto one, and claims never combine here (an internal error if
    # they did, after the commit; a fork merge decides its combinations before any table changes).
    var claims: Dict[Int, List[_DagClaim]]
    try:
        claims = _rekey_claims(st.tables.claims, tr, counts)
    except e:
        # Cannot happen: this runs after the commit, but a transaction's child deduplicates every row against the
        # parent's prefix it sees, so the translation maps no two of its frames onto one and no claims combine.
        raise LibError.from_kind(ErrorKind.INTERNAL, String("INTERNAL: a commit combined two frames' claims: ", e))
    for i in range(syntax_first, len(st.syntax)):
        if st.syntax[i].definition_args:
            st.syntax[i].definition_args = arguments.get(i).value().copy()
        st.syntax[i].node = _id(tr, counts, T_NODE, st.syntax[i].node)
        st.syntax[i].signature = _id(tr, counts, T_THEORY, st.syntax[i].signature)
        st.syntax[i].local = _id(tr, counts, T_LOCAL, st.syntax[i].local)
    for i in range(types_first, len(st.types)):
        st.types[i].node = _id(tr, counts, T_NODE, st.types[i].node)
    var names = Dict[String, UInt32]()
    for item in st.tables.names.items():
        names[item.key] = _id(tr, counts, T_DECL, item.value)
    st.tables.names = names^
    var rows = Dict[Int, Int]()
    for item in st.tables.fact_rows.items():
        rows[_fact_key(_id(tr, counts, T_DECL, UInt32(item.key & 0xFFFF_FFFF)), UInt32(item.key >> 32))] = item.value
    st.tables.fact_rows = rows^
    st.tables.frame_rows = _rekey_least(st.tables.frame_rows, tr, counts, T_CONTEXT)
    var rebound = Dict[Int, Int]()
    for item in st.tables.rebound.items():
        var frame = _id(tr, counts, T_CONTEXT, UInt32(item.key >> 32))
        var original = _id(tr, counts, T_LOCAL, UInt32(item.key & 0xFFFF_FFFF))
        _keep_least(rebound, (Int(frame) << 32) | Int(original), item.value)
    st.tables.rebound = rebound^
    st.tables._invalidate_copies()
    st.tables.claims = claims^
    var recorded = Dict[Int, Int]()
    for item in st.tables.recorded.items():
        _record_in(recorded, _id(tr, counts, T_LOCAL, UInt32(item.key)), item.value)
    st.tables.recorded = recorded^
    var origin = Dict[Int, _TheoremOrigin]()
    for item in st.tables.origin.items():
        origin[Int(_id(tr, counts, T_DECL, UInt32(item.key)))] = item.value.translated(tr, counts)
    st.tables.origin = origin^
    st.tables.header_params = _remap_params(st.tables.header_params, tr, counts)
    st.tables.rigid_scopes = _remap_rigids(st.tables.rigid_scopes, tr, counts)
    st.tables.import_version = _rekey(st.tables.import_version, tr, counts, T_DECL)
    st.import_names = None
    st.tables.import_identity = _rekey(st.tables.import_identity, tr, counts, T_DECL)
    st.tables.provenance = _rekey(st.tables.provenance, tr, counts, T_DECL)
    var imported = Dict[TheoremIdentity, UInt32]()
    for item in st.tables.imported.items():
        imported[item.key] = _id(tr, counts, T_DECL, item.value)
    st.tables.imported = imported^
    if st.tables.default_frame != NONE:
        st.tables.default_frame = _id(tr, counts, T_CONTEXT, st.tables.default_frame)
    if st.tables.default_frame_sig != NONE:
        st.tables.default_frame_sig = _id(tr, counts, T_THEORY, st.tables.default_frame_sig)
    var admitted = Dict[Int, String]()
    for item in st.tables.admitted.items():
        var d = _id(tr, counts, T_DECL, UInt32(item.key))
        if d != NONE:
            admitted[Int(d)] = item.value.copy()
    st.tables.admitted = admitted^
    var arith = Dict[UInt32, _DagArithmeticData]()
    for item in st.tables.arithmetic.items():
        var ty = _id(tr, counts, T_NODE, item.key)
        if ty != NONE:
            arith[ty] = item.value.translated(tr, counts)
    st.tables.arithmetic = arith^


struct _SnapshotData(Movable):
    # What a snapshot restores: the workspace's and the engine's marks, the session's tables, and when it was taken.
    var ws: WorkspaceMark
    var tables: _Scope
    var epoch: UInt32
    var forks: Int
    var size: UInt64

    def __init__(out self, ws: WorkspaceMark, var tables: _Scope, epoch: UInt32, forks: Int, size: UInt64):
        self.ws = ws.copy()
        self.tables = tables^
        self.epoch = epoch
        self.forks = forks
        self.size = size


struct TheorySnapshot(ImplicitlyCopyable):
    """A point of a `Session` to return to, wrapped by `TheorySnapshot`: the workspace's and the engine's marks
    and the session's names, facts and imports."""

    var _state: ArcPointer[_DagState]
    var _data: ArcPointer[_SnapshotData]

    def __init__(out self, state: ArcPointer[_DagState], var data: _SnapshotData):
        """Internal; snapshots come from `Session.snapshot`.

        Args:
            state: The session's state.
            data: What the snapshot restores.
        """
        self._state = state.copy()
        self._data = ArcPointer(data^)

    def fact(self, name: String) raises LibError -> Fact:
        """Look up a registered fact visible in this session.

        Args:
            name: Fact name.

        Returns:
            The checked fact handle.

        Raises:
            LibError: `NO_MATCH` if absent, or session errors.
        """
        return Session(_state=self._state.copy()).fact(name)

    def theorem(self, name: String) raises LibError -> _DagProof:
        """Start a named theorem header on the snapshot's owning session.

        Args:
            name: Fresh theorem name.

        Returns:
            An unfinished proof header.

        Raises:
            LibError: On invalid name or exhaustion.
        """
        return dag_theorem(Session(_state=self._state.copy()), name)

    def theorem(self, name: String, target: Expr) raises LibError -> _DagProof:
        """Start a named theorem with target proposition on the snapshot's owning session.

        Args:
            name: Fresh theorem name.
            target: Goal proposition.

        Returns:
            An unfinished proof.

        Raises:
            LibError: On invalid name, target, or exhaustion.
        """
        return dag_theorem(Session(_state=self._state.copy()), name, target)


def _snapshot_live(st: _DagState, data: _SnapshotData) -> Bool:
    # A snapshot is stale once a later truncation went below its mark in some table (G6), as a handle is.
    for t in st.truncations:
        if t[0] > data.epoch:
            for table in range(TABLES):
                if t[1][table] < data.ws.counts[table]:
                    return False
    return True


def _publish_closed_witness(d: Session, witness: Step) raises LibError -> Fact:
    if len(witness.hypotheses()) > 0:
        raise LibError(LibErrorKind.SHAPE, "a witness must be a closed step with no open hypotheses")
    var moved = d.lift_to(witness, d.root())
    var suffix = 0
    while True:
        var name = String("_authoring_witness_", suffix)
        var exists = True
        try:
            _ = d.fact(name)
        except e:
            if e.kind == LibErrorKind.NO_MATCH:
                exists = False
            else:
                raise e^
        if not exists:
            return d.prove_step(name, moved)
        if suffix == Int.MAX:
            raise LibError(LibErrorKind.LIMIT, "private witness theorem name capacity exhausted")
        suffix += 1


def _fork_state(mut st: _DagState, work: UInt64) raises LibError -> ArcPointer[_DagState]:
    # The fork sees this session's verified rows: everything is decided and checked first. Copying the tables is
    # charged to this session, one unit per entry, before anything is made.
    st.budget.charge(_fork_copy_cost(st))
    _settle(st)
    var arguments = _prepare_definition_arguments(st, 0, 0, 0)
    var child = st.ws[][].child()
    var f = _open_slot(ArcPointer(WorkspaceSlot(child^)), st.profile, st.core_end, None, work,
                       Optional((st.profile_decls, st.profile_only)))
    ref fs = f[]
    # The fork's own declarations are the session's beyond the same snapshot: export and the trusted pass compare
    # against it, not against the child's prefix.
    fs.snapshot_seq = st.snapshot_seq
    fs.source = st.source.copy()
    fs.syntax = st.syntax.copy()
    fs.definition_arguments = st.definition_arguments
    for item in arguments.items():
        fs.syntax[item.key].definition_args = item.value.copy()
    fs.types = st.types.copy()
    fs.tables = st.tables.copy()
    fs.proofs = st.proofs
    fs.ports = st.ports
    var pv = fs.ws[][].view()
    fs.fork_of = _address(st)
    fs.fork_decls = pv.counts_at(pv.top())[T_DECL]
    fs.fork_syntax = len(fs.syntax)
    fs.fork_types = len(fs.types)
    fs.fork_work = work
    fs.fork_top = st.engine.top
    fs.fork_contexts = pv.counts_at(pv.top())[T_CONTEXT]
    st.forks += 1
    return f^


def _fork_copy_cost(st: _DagState) -> UInt64:
    # What forking charges the session for copying its tables: one unit per entry of every table `_fork_state`
    # copies (the snapshot's own tables included), plus one (`fork_cost`; G3).
    var cost = 2 * len(st.syntax) + len(st.types)
    if st.source:
        ref source = st.source.value()
        cost += (len(source._aliases) + len(source._unresolved) + len(source._import_identity)
                 + len(source._profile_axioms))
    return _with_definition_history(st, UInt64(cost) + st.tables.fork_cost() + st.definition_arguments + 1)


def _address(st: _DagState) -> UInt64:
    # A state's identity, as `_same` compares states.
    return UInt64(Int(Pointer(to=st)))


def _whole_law(f: Fact) raises LibError:
    """Refuse a fact that is a part of its declaration: a law here is the statement of a theorem or an axiom."""
    if f._part != 0:
        raise LibError(LibErrorKind.SHAPE, "a law here is a theorem or an axiom")


def _merge_fork(mut st: _DagState, mut fs: _DagState, spent: UInt64) raises LibError:
    # The fork's workspace, settled, is committed into this session's; the fork is closed whatever happens. The
    # engine takes the fork's declaration state and adopts its declarations; the tables take the fork's entries, its
    # authored syntax appended after this session's own, every id translated.
    var view = fs.ws[][].view()
    var counts = view.counts_at(view.top())
    var end = counts[T_DECL]
    var branch = fs.engine.mark()
    var arguments = _prepare_definition_arguments(fs, fs.fork_syntax, 0, st.epoch, fs.fork_types, len(st.types))
    var before = _mark(st)
    var child = _take_workspace(fs)
    fs.merged = True
    var tr = child^.commit(st.ws[][], st.work)
    # D11: what the commit's translation decides is refused before any table changes, and the committed rows are
    # truncated again: a local the fork recorded that maps onto one this session recorded after the fork (SHAPE), and
    # claims of one decider on one frame that disagree (FORMAT).
    var refusal = Optional[LibError]()
    for item in fs.tables.recorded.items():
        if item.value < fs.fork_syntax:
            continue
        var mine = st.tables.recorded.get(Int(_id(tr, counts, T_LOCAL, UInt32(item.key))))
        if mine and mine.value() >= fs.fork_syntax:
            refusal = LibError(LibErrorKind.SHAPE, String( "a variable the fork made is one this session made since the fork: ",
                             fs.syntax[item.value].label))
            break
    var claims = st.tables.claims.copy()
    if not refusal:
        try:
            for item in fs.tables.claims.items():
                _combine_claims(claims, Int(_id(tr, counts, T_CONTEXT, UInt32(item.key))), item.value)
        except e:
            refusal = LibError(LibErrorKind.FORMAT, "conflicting external claim registration")
    if refusal:
        _truncate(st, before)
        raise refusal.value().copy()
    var committed = List[UInt32]()
    for d in range(Int(fs.fork_decls), Int(end)):
        committed.append(tr.index(T_DECL, UInt32(d)))
    # The fork paid for its rows; the engine's adoption runs on the saturating allowance, prepaid by `spent`.
    st.engine.adopt_branch(branch, fs.engine.variables(), tr, committed, UInt64.MAX)
    st.charged_seq = UInt64(st.ws[][].view().top())
    var so = len(st.syntax)
    var to = len(st.types)
    for i in range(fs.fork_types, len(fs.types)):
        var t = fs.types[i].copy()
        t.node = _id(tr, counts, T_NODE, t.node)
        t.domain = _shift(t.domain, fs.fork_types, to)
        t.codomain = _shift(t.codomain, fs.fork_types, to)
        for k in range(len(t.args)):
            t.args[k] = _shift(t.args[k], fs.fork_types, to)
        st.types.append(t^)
    for i in range(fs.fork_syntax, len(fs.syntax)):
        var x = fs.syntax[i].copy()
        x.node = _id(tr, counts, T_NODE, x.node)
        x.signature = _id(tr, counts, T_THEORY, x.signature)
        x.local = _id(tr, counts, T_LOCAL, x.local)
        x.function = _shift(x.function, fs.fork_syntax, so)
        x.binder = _shift(x.binder, fs.fork_syntax, so)
        x.type_id = _shift(x.type_id, fs.fork_types, to)
        if x.definition_args:
            x.definition_args = arguments.get(i).value().copy()
            st.definition_arguments += UInt64(len(x.definition_args.value()[]))
        for k in range(len(x.args)):
            x.args[k] = _shift(x.args[k], fs.fork_syntax, so)
        st.syntax.append(x^)
    # This session declared nothing since the fork: the fork's entries extend its own.
    var names = Dict[String, UInt32]()
    for item in fs.tables.names.items():
        names[item.key] = _id(tr, counts, T_DECL, item.value)
    st.tables.names = names^
    var rows = Dict[Int, Int]()
    for item in fs.tables.fact_rows.items():
        rows[_fact_key(_id(tr, counts, T_DECL, UInt32(item.key & 0xFFFF_FFFF)), UInt32(item.key >> 32))] = _shift(
            item.value, fs.fork_syntax, so)
    st.tables.fact_rows = rows^
    # Frames, claims and copies are this session's own, which it may have added since the fork (an assume frame
    # leaves the frame chain's top where it was), and then the fork's, translated: the fork's entries from before the
    # fork are this session's, and a frame the fork made is new here.
    # Entries of either side that map onto one key keep the least row (D11).
    var frames = st.tables.frame_rows.copy()
    for item in fs.tables.frame_rows.items():
        _keep_least(frames, Int(_id(tr, counts, T_CONTEXT, UInt32(item.key))), _shift(item.value, fs.fork_syntax, so))
    st.tables.frame_rows = frames^
    st.tables.claims = claims^
    var origin = Dict[Int, _TheoremOrigin]()
    for item in fs.tables.origin.items():
        origin[Int(_id(tr, counts, T_DECL, UInt32(item.key)))] = item.value.translated(tr, counts)
    st.tables.origin = origin^
    st.tables.header_params = _remap_params(fs.tables.header_params, tr, counts)
    st.tables.rigid_scopes = _remap_rigids(fs.tables.rigid_scopes, tr, counts, fs.fork_types, to)
    st.tables.import_version = _rekey(fs.tables.import_version, tr, counts, T_DECL)
    st.import_names = None
    st.tables.import_identity = _rekey(fs.tables.import_identity, tr, counts, T_DECL)
    st.tables.provenance = _rekey(fs.tables.provenance, tr, counts, T_DECL)
    var imported = Dict[TheoremIdentity, UInt32]()
    for item in fs.tables.imported.items():
        imported[item.key] = _id(tr, counts, T_DECL, item.value)
    st.tables.imported = imported^
    st.tables.imports = fs.tables.imports
    st.tables.trusted_layers = fs.tables.trusted_layers.copy()
    for item in fs.tables.bound_names.items():
        if item.value >= fs.fork_syntax:
            st.tables.bound_names[item.key] = _shift(item.value, fs.fork_syntax, so)
    # The fork's copies: frames and original locals translated, rows shifted as the fork's syntax is.
    var rebound = st.tables.rebound.copy()
    for item in fs.tables.rebound.items():
        var frame = _id(tr, counts, T_CONTEXT, UInt32(item.key >> 32))
        var original = _id(tr, counts, T_LOCAL, UInt32(item.key & 0xFFFF_FFFF))
        _keep_least(rebound, (Int(frame) << 32) | Int(original), _shift(item.value, fs.fork_syntax, so))
    st.tables.rebound = rebound^
    # The fork's recorded variables join this session's (D10); a local both record keeps the least row.
    for item in fs.tables.recorded.items():
        _record_in(st.tables.recorded, _id(tr, counts, T_LOCAL, UInt32(item.key)), _shift(item.value, fs.fork_syntax, so))
    var origins = st.tables.rebound_origin.copy()
    for item in fs.tables.rebound_origin.items():
        origins[_shift(item.key, fs.fork_syntax, so)] = _shift(item.value, fs.fork_syntax, so)
    st.tables.rebound_origin = origins^
    st.tables._invalidate_copies()
    if fs.tables.default_frame != NONE:
        st.tables.default_frame = _id(tr, counts, T_CONTEXT, fs.tables.default_frame)
        st.tables.default_frame_sig = _id(tr, counts, T_THEORY, fs.tables.default_frame_sig)
    var admitted = Dict[Int, String]()
    for item in fs.tables.admitted.items():
        var d = _id(tr, counts, T_DECL, UInt32(item.key))
        if d != NONE:
            admitted[Int(d)] = item.value.copy()
    st.tables.admitted = admitted^
    var arith = Dict[UInt32, _DagArithmeticData]()
    for item in fs.tables.arithmetic.items():
        var ty = _id(tr, counts, T_NODE, item.key)
        if ty != NONE:
            arith[ty] = item.value.shifted(tr, counts, fs.fork_syntax, so, fs.fork_types, to)
    st.tables.arithmetic = arith^
    _settle(st)
