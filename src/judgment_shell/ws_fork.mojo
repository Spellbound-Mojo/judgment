"""A fork of a DAG session moved to a worker thread.

`ForkUnit` owns one fork made by `Session.fork`, so that a search or a lemma job can drive N forks of one session
on N threads. This holds only under the fork rule:

(a) every fork is made, on the parent's thread, before any is moved;
(b) the parent session, and every handle of it, is idle until every fork is
    joined;
(c) each fork, and every handle made from it, is used by one thread at a time;
(d) `merge`, `fork_cost` and every other use of the parent come after the join;
(e) a fork that is not merged is dropped after the join, or on its worker.

Workers carry plain data and the units themselves, never a handle of the
parent session (an expression, a fact, a step, a frame): a parent handle read
on a worker would read the parent's state, which only the parent's thread may.

After one ordinary fork merges, the parent has declared since the others
were made, so they cannot merge. Declaration-free lemma workers instead
transfer their checked proof rows and register each theorem on the parent
in input order; no author callback is replayed.
"""
from ._ws_state import _take_workspace

from fp.effects import ThreadTransferable

from termbank.dag import NONE, ProofId, T_DECL, T_NODE, T_PROOF
from .ws_session import Session
from .errors import LibError, LibErrorKind, _kernel_error
from ._dag_proof import _DagProof
from ._dag_proof_core import _p_closed
from ._ws_handles import Expr, Fact, Step
from ._ws_rows import _settle
from ._ws_replay import _author_conclusion
from ._ws_state import _TheoremOrigin, _alive, _begin
from ._ws_terms import _first_tvars


struct ForkProof(Movable, ThreadTransferable):
    """A closed checked proof retained by its owning fork until ordered integration.

    This is proof work, with no new theory declarations. Construction and proof
    callbacks must leave the theory unchanged; declare their shared vocabulary
    on the parent before preparing jobs. No worker handle escapes the fork.
    """
    var _proof: UInt32
    var _capture: Bool
    var _owner: UInt64

    def __init__(out self, proof: UInt32, capture: Bool, owner: UInt64):
        """Internal; produced by `ForkUnit.check_lemma`.

        Args:
            proof: The closed checked proof row.
            capture: Preserve its monomorphic judgment alongside publication.
            owner: Owning session identity.
        """
        self._proof = proof
        self._capture = capture
        self._owner = owner



struct ForkUnit(Movable, ThreadTransferable):
    """One fork of a DAG session, owned by one worker thread at a time.

    The reviewed basis of the `ThreadTransferable` claim: what the fork owns is
    its own (its state's tables are deep copies; its workspace, writer, store
    and construction engine are made for it, the engine's signature answers
    included), and what it shares with its parent and its siblings is either
    read-only while the parent is idle (the parent's rows and indexes beneath
    the child workspace, the bank's columns, the snapshot of a session opened over one) or
    written only through atomics or under a lock: reference counts, the bank
    tree's reader-epoch table, the parent's child count and closed word on
    drop, and the parent's count of children made, which only `fork` itself (on the
    parent's thread, before any move) writes. Its raw-address fields (the
    writer source, the overlay columns' parents, the epoch table) point into
    heap memory that the fork owns or keeps alive through reference counts, as
    for `Workspace`.

    A session opened over a snapshot hands each fork a copy of the snapshot:
    its alias tables, its view (a value whose storage is shared through
    reference counts) and its store (shared). A fork's reads never use the
    snapshot's view, only its alias tables; the bank storage that view and the
    forks' workspaces read is read through reader epochs, and the only state a
    read writes is the spill frames' cache, through compare-and-swap; and the
    store's writer is touched only by `seal`, which a fork refuses before any
    change. So the forks of such a session may run on threads too, under the
    same rule.

    The rule in the module documentation must hold, and the workers that hold
    units at once must stay well below the bank's reader slots (128). A read
    holds one slot; a commit into a fork's workspace (`Workspace._into`, a
    transaction's commit) holds a second for its source while `_ws_enter`
    holds the target's, so a worker holds at most two at once.
    """

    var _fork: Session

    def __init__(out self, var fork: Session):
        """Own a fork for a worker.

        Args:
            fork: A fork made by `Session.fork`; no handle of it may stay with another thread.
        """
        self._fork = fork^

    def take(deinit self) -> Session:
        """The fork, for the thread that holds the unit.

        Returns:
            The fork; to move it on, wrap it in a unit again.
        """
        return self._fork^


    @staticmethod
    def prepare(parent: Session, work: UInt64, hidden: List[String]) raises LibError -> Self:
        """Prepare a proof worker, hiding batch names outside its dependency closure.

        Args:
            parent: Idle coordinator session.
            work: This worker's allowance.
            hidden: Earlier batch names the job did not declare as dependencies.

        Returns:
            One exclusively owned worker fork.

        Raises:
            LibError: As `Session.fork`.
        """
        var child = parent.fork(work)
        for name in hidden:
            _ = child._state[].tables.names.pop(name, UInt32(NONE))
        return Self(child^)

    def work_remaining(self) -> UInt64:
        """Read the remaining work allowance.

        Returns:
            Remaining work units.
        """
        return self._fork.work_remaining()

    def check_lemma(mut self, name: String, statement: def(Session) thin raises LibError -> Expr,
                    prove: def(mut _DagProof, List[Fact]) thin raises LibError -> None,
                    uses: List[String]) raises LibError -> ForkProof:
        """Run a statement and proof callback once, retaining a closed proof without declaring it.

        Args:
            name: Fresh theorem name for eventual integration.
            statement: Builds its goal from the shared vocabulary.
            prove: Solves the draft using the supplied dependencies.
            uses: Declared dependency names, in callback argument order.

        Returns:
            Closed proof work owned by this fork.

        Raises:
            LibError: The callback's error, unfinished goals, or a callback that
                changes the theory or leaves a transaction open.
        """
        ref d = self._fork
        var facts = List[Fact]()
        for dependency in uses:
            facts.append(d.fact(dependency))
        var draft = d.theorem(name, statement(d))
        prove(draft, facts)
        if not draft._root or draft._state[].finished or draft._state[].forward or draft._state[].header_open:
            raise LibError(LibErrorKind.SHAPE, "lemma proof requires an unfinished declared root")
        var closed = _p_closed(draft._state)
        if closed._local or len(closed._hyps[]):
            raise LibError(LibErrorKind.SHAPE, "lemma worker must return a closed proof")
        ref st = d._state[]
        if len(st.scopes):
            raise LibError(LibErrorKind.SHAPE, "lemma callback left a transaction open")
        var declared: Bool
        try:
            _settle(st)
            var view = st.ws[][].view()
            declared = view.counts_at(view.top())[T_DECL] != st.fork_decls
        except e:
            raise _kernel_error("checking a lemma worker: ", e)
        if declared:
            raise LibError(LibErrorKind.SHAPE, "lemma callbacks must leave the theory unchanged; declare shared vocabulary before preparing jobs")
        var capture: Bool
        try:
            capture = not len(_first_tvars(st, st.syntax[closed._row].node))
        except e:
            raise _kernel_error("reading worker theorem parameters: ", e)
        draft._state[].finished = True
        return ForkProof(closed._proof, capture, UInt64(Int(Pointer(to=st))))

    def integrate(mut self, parent: Session, name: String, var result: ForkProof) raises LibError -> Fact:
        """Transfer checked rows and register a theorem on the parent's current theory.

        Siblings must all be joined first. Their proof DAGs contain no new
        declarations, so each result is registered in coordinator order using
        the ordinary checked theorem rule, without running either callback.

        Args:
            parent: Direct parent of this joined fork.
            name: Name to register.
            result: The proof work produced by this fork.

        Returns:
            The parent's new fact.

        Raises:
            LibError: Wrong ownership, a changed theory in the worker, exhausted
                work or refused proof rows. Failure restores the parent.
        """
        ref st = parent._state[]
        ref fs = self._fork._state[]
        _alive(st)
        _alive(fs)
        if fs.fork_of != UInt64(Int(Pointer(to=st))) or result._owner != UInt64(Int(Pointer(to=fs))):
            raise LibError(LibErrorKind.SHAPE, "proof result does not belong to this parent and fork")
        if len(st.scopes) or len(fs.scopes):
            raise LibError(LibErrorKind.SHAPE, "proof integration requires closed transactions")
        try:
            _settle(fs)
            var view = fs.ws[][].view()
            if view.counts_at(view.top())[T_DECL] != fs.fork_decls:
                raise LibError(LibErrorKind.KERNEL, "a proof worker changed its theory")
            _ = view.proof(ProofId(result._proof))
        except e:
            raise _kernel_error("reading the checked worker proof: ", e)
        var snapshot = parent.snapshot()
        _begin(st)
        try:
            var child = _take_workspace(fs)
            fs.merged = True
            var translated = child^.commit(st.ws[][], st.work)
            var proof = translated.index(T_PROOF, result._proof)
            # Row verification is performed by the same public registration path.
            var fact = parent.prove(name, UInt64(proof))
            st.tables.fact_rows[Int(fact._decl)] = _author_conclusion(st, proof, "worker proof conclusion")
            if result._capture:
                var published = st.tables.origin.get(Int(fact._decl)).value().published
                st.tables.origin[Int(fact._decl)] = _TheoremOrigin(published, proof)
                fact._statement = st.ws[][].view().proof(ProofId(proof)).conclusion.index
                fact._captured = True
            return fact
        except e:
            parent.rollback(snapshot)
            raise _kernel_error("integrating a worker proof: ", e)
