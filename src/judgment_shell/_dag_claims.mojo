"""External claims through export over the bank session.

`ClaimTable`, `assume_claim`, `export_claims` and `discharge` work over a `Session`. The session itself keeps a claim's registration on its assume frame (`register_claim`) and a step's
open claims (`Step.claims`). This module adds the exported occurrences: `export_claims` discharges a step out
of its frames (the session's `discharge`) and records which implications of the new binder prefix are claimed
assumptions; `discharge` proves the outer guard and carries the deeper ones. The associations are keyed by the
result's proof row and its generation and are untrusted metadata, never evidence. A row a rollback, checkout or
discard drops takes its association with it, and so does a transaction's commit: a step exported inside a
transaction loses its exported guards when the transaction commits (its row and frames are reissued in the parent).
Export after the commit to keep them; the session's own open claims are carried by the commit.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from std.memory import ArcPointer
from termbank import Budget

from .errors import LibError, LibErrorKind, _kernel_error
from termbank.dag import T_CONTEXT, T_PROOF

from ._ws_state import _DagState, _claim_size, _registered
from ._ws_rows import _same
from ._ws_terms import _live_row
from ._ws_handles import ClaimAttachment, Expr, Frame, Step, _frames_used
from .ws_session import Session


comptime _charge = _charge_work["claim work: ", True]


@fieldwise_init
struct _DagGuard(ImplicitlyCopyable):
    var frame: UInt32
    var depth: Int


struct ClaimSnapshot(Copyable):
    """A step's claim occurrences, as `ClaimSnapshot`: untrusted metadata, not a proof."""

    var statement: Expr
    """The step's statement."""
    var context: List[ClaimAttachment]
    """Open claims among its hypotheses, in frame order (`position`: the hypothesis index)."""
    var guards: List[ClaimAttachment]
    """Exported claims, by increasing depth in its implication/universal prefix (`position`: the depth)."""

    def __init__(out self, statement: Expr, var context: List[ClaimAttachment],
                 var guards: List[ClaimAttachment]):
        """A snapshot.

        Args:
            statement: The step's statement.
            context: Its open claims.
            guards: Its exported claims.
        """
        self.statement = statement
        self.context = context^
        self.guards = guards^


struct ClaimTable(Movable):
    """Track external decider claims on a `Session`."""

    var _state: ArcPointer[_DagState]
    var _exports: Dict[UInt32, Tuple[UInt32, List[_DagGuard]]]

    def __init__(out self, session: Session):
        """Create an empty claim table for `session`.

        Args:
            session: Owning session.
        """
        self._state = session._state.copy()
        self._exports = Dict[UInt32, Tuple[UInt32, List[_DagGuard]]]()

    def register(self, session: Session, frame: Frame, proposition: Expr, query: String, decider: String,
                 version: String, mut budget: Budget) raises LibError:
        """Register an external decider claim at `frame`.

        Args:
            session: Owning session.
            frame: Assumption frame.
            proposition: Claimed proposition.
            query: Decider query text.
            decider: Decider identifier.
            version: Decider version string.
            budget: Work allowance.

        Raises:
            LibError: `WRONG_KERNEL` or `KERNEL` for foreign or stale handles, `SHAPE` for a
                different assumption, `FORMAT` for conflicting metadata, or `LIMIT`.
        """
        _same(self._state, session._state)
        _charge(budget, _claim_size(query, decider, version))
        session.register_claim(frame, proposition, query, decider, version)

    def _attachments(self, d: Session, guard: _DagGuard, mut budget: Budget) raises LibError -> List[ClaimAttachment]:
        # The guard frame's claims, one attachment per decider in the order of the deciders' bytes (D11).
        ref st = d._state[]
        var row = st.tables.frame_rows.get(Int(guard.frame))
        if not row:
            raise LibError(LibErrorKind.FORMAT, "missing external claim registration")
        var out = List[ClaimAttachment]()
        for c in _registered(st.tables.claims, Int(guard.frame)):
            _charge(budget, _claim_size(c.query, c.decider, c.version))
            out.append(ClaimAttachment(guard.frame, st.epoch, guard.depth, Expr(d._state, st.epoch, row.value()),
                                       c.query.copy(), c.decider.copy(), c.version.copy()))
        if len(out) == 0:
            raise LibError(LibErrorKind.FORMAT, "missing external claim registration")
        return out^

    def inspect(self, session: Session, step: Step, mut budget: Budget) raises LibError -> ClaimSnapshot:
        """Inspect claims attached to `step`.

        Args:
            session: Owning session.
            step: Checked step.
            budget: Work allowance.

        Returns:
            Snapshot of claims attached to `step`.

        Raises:
            LibError: `WRONG_KERNEL` for another session; `KERNEL` for a stale step; `LIMIT`.
        """
        _same(self._state, session._state)
        _charge(budget)
        var guards = List[ClaimAttachment]()
        var found = self._guards(session, step, budget)
        if found:
            for guard in found.value():
                _charge(budget)
                guards.extend(self._attachments(session, guard, budget))
        return ClaimSnapshot(step.statement(), step._claims(budget), guards^)

    def _carry(self, d: Session, step: Step, shift: Int, consume: Int,
               mut budget: Budget) raises LibError -> List[_DagGuard]:
        # The step's guards, validated, the first `consume` dropped and the rest shifted.
        var result = List[_DagGuard]()
        var found = self._guards(d, step, budget)
        if found:
            for guard in found.value():
                _charge(budget)
                _ = self._attachments(d, guard, budget)
                if guard.depth >= consume:
                    result.append(_DagGuard(guard.frame, guard.depth + shift - consume))
        return result^

    def _guards(self, d: Session, step: Step, mut budget: Budget) raises LibError -> Optional[List[_DagGuard]]:
        _same(self._state, step._state)
        var proof = step.proof()
        if proof not in self._exports:
            return None
        # A rollback can reuse the proof number. Validate the recorded generation before copying.
        ref record = self._record(proof)
        _charge(budget, UInt64(len(record[1])))
        try:
            if not d._state[].valid(record[0], T_PROOF, proof):
                return None
            # Restore may associate an older proof with a younger frame.
            for guard in record[1]:
                if not d._state[].valid(record[0], T_CONTEXT, guard.frame):
                    return None
        except e:
            raise _kernel_error("reading the session's workspace: ", e)
        return record[1].copy()

    def _record(self, proof: UInt32) raises LibError -> ref[origin_of(self._exports[proof])] Tuple[UInt32, List[_DagGuard]]:
        try:
            return self._exports[proof]
        except:
            raise LibError(LibErrorKind.FORMAT, "missing exported claim associations")

    def _publish(mut self, step: Step, var guards: List[_DagGuard]) raises LibError:
        if len(guards) != 0:
            self._exports[step.proof()] = (self._state[].epoch, guards^)

    def _check_attachment(self, known: ClaimAttachment, item: ClaimAttachment, mut budget: Budget) raises LibError:
        _same(self._state, item.proposition._state)
        _live_row(self._state, item._frame_generation, T_CONTEXT, item.frame)
        _charge(budget, _claim_size(item.query, item.decider, item.version))
        if (known.proposition.node() != item.proposition.node() or known.query != item.query
                or known.decider != item.decider or known.version != item.version):
            raise LibError(LibErrorKind.FORMAT, "conflicting external claim registration")

    def restore(mut self, session: Session, step: Step, snapshot: ClaimSnapshot,
                mut budget: Budget) raises LibError:
        """Restore claim metadata from `snapshot` onto `step`.

        Open claims are the session's own (`Step.claims`) and are only compared. Each guard must name a claimed
        assume frame at an implication of the statement's binder prefix, by increasing depth; a frame's claims are
        one occurrence each, in the order of the deciders' bytes, at one depth, and must be the frame's claims.

        Args:
            session: Owning session.
            step: Checked step.
            snapshot: Previously captured claim snapshot.
            budget: Work allowance.

        Raises:
            LibError: `SHAPE` for another statement, open claims or positions; `FORMAT` for unordered or conflicting
                guards or a frame without a claim; `WRONG_KERNEL`; `KERNEL`; `LIMIT`. Failure leaves the table
                unchanged; the same restoration again is harmless.
        """
        _same(self._state, session._state)
        _charge(budget)
        _same(self._state, step._state)
        _same(self._state, snapshot.statement._state)
        if step.statement().node() != snapshot.statement.node():
            raise LibError(LibErrorKind.SHAPE, "the claim snapshot differs from the step's statement")
        # Validate provenance and liveness of all snapshot attachments before length/shape comparisons (G6).
        for i in range(len(snapshot.context)):
            _same(self._state, snapshot.context[i].proposition._state)
            snapshot.context[i]._check()
            _charge(budget)
        for i in range(len(snapshot.guards)):
            _same(self._state, snapshot.guards[i].proposition._state)
            snapshot.guards[i]._check()
            _charge(budget)
        var open = step._claims(budget)
        if len(open) != len(snapshot.context):
            raise LibError(LibErrorKind.SHAPE, "the snapshot's open claims differ from the step's")
        for i in range(len(open)):
            _charge(budget)
            if open[i].frame != snapshot.context[i].frame or open[i].position != snapshot.context[i].position:
                raise LibError(LibErrorKind.SHAPE, "the snapshot's open claims differ from the step's")
            self._check_attachment(open[i], snapshot.context[i], budget)
        var guards = List[_DagGuard]()
        var previous = -1
        var at = 0
        while at < len(snapshot.guards):
            _charge(budget)
            ref item = snapshot.guards[at]
            if item.position <= previous:
                raise LibError(LibErrorKind.FORMAT, "claim positions must be distinct and increasing")
            previous = item.position
            # One guard per frame: its claims are the occurrences at this position, each checked in order.
            var guard = _DagGuard(item.frame, item.position)
            var known = self._attachments(session, guard, budget)
            if at + len(known) > len(snapshot.guards):
                raise LibError(LibErrorKind.FORMAT, "the snapshot misses a claim of a guard's frame")
            for k in range(len(known)):
                _charge(budget)
                ref occurrence = snapshot.guards[at + k]
                if occurrence.frame != item.frame or occurrence.position != item.position:
                    raise LibError(LibErrorKind.FORMAT, "the snapshot misses a claim of a guard's frame")
                self._check_attachment(known[k], occurrence, budget)
            at += len(known)
            guards.append(guard)
        _guard_positions(session, step.statement(), guards, budget)
        var existing = self._guards(session, step, budget)
        if existing:
            ref old = existing.value()
            var same = len(old) == len(guards)
            for i in range(len(old)):
                _charge(budget)
                same = same and old[i].frame == guards[i].frame and old[i].depth == guards[i].depth
            if not same:
                raise LibError(LibErrorKind.FORMAT, "conflicting exported claim associations")
            return
        self._publish(step, guards^)


def _guard_positions(d: Session, statement: Expr, guards: List[_DagGuard], mut budget: Budget) raises LibError:
    # Each guard's depth names an implication of the authored binder prefix (→ or ∀ per level).
    if len(guards) == 0:
        return
    ref st = d._state[]
    var row = statement._row
    var depth = 0
    var cursor = 0
    while cursor < len(guards):
        _charge(budget)
        ref syntax = st.syntax[row]
        if syntax.form == 2 and syntax.label == "→":
            if guards[cursor].depth == depth:
                cursor += 1
            row = syntax.args[1]
        elif syntax.form == 3:
            if guards[cursor].depth == depth:
                raise LibError(LibErrorKind.SHAPE, "an exported claim position names a universal binder")
            row = syntax.args[0]
        else:
            raise LibError(LibErrorKind.SHAPE, "an exported claim is outside the binder prefix")
        depth += 1


def assume_claim(session: Session, table: ClaimTable, parent: Frame, proposition: Expr, query: String,
                 decider: String, version: String, mut budget: Budget) raises LibError -> Frame:
    """Assume a proposition and record its external decider claim in `table`.

    Args:
        session: Owning session.
        table: Claim table.
        parent: Parent frame.
        proposition: Claimed proposition.
        query: Decider query text.
        decider: Decider identifier.
        version: Decider version string.
        budget: Work allowance.

    Returns:
        Assumption frame carrying the claim.

    Raises:
        LibError: As for assuming and registering. On failure no frame or registration is published.
    """
    _same(table._state, session._state)
    _same(table._state, parent._state)
    _same(table._state, proposition._state)
    _charge(budget, _claim_size(query, decider, version))
    var marks = session._marks()
    var frame = session.assume(parent, proposition)
    try:
        session.register_claim(frame, proposition, query, decider, version)
    except e:
        session._truncate(marks)
        raise e^
    return frame


def export_claims(session: Session, mut table: ClaimTable, step: Step, frames: List[Frame],
                  mut budget: Budget) raises LibError -> Step:
    """Export `step` across claimed assumption `frames`.

    Used assumptions become implications and used variables universals (the session's `discharge`); unused frames
    are skipped. Guards the step already carries move beneath the new prefix.

    Args:
        session: Owning session.
        table: Claim table.
        step: Checked step.
        frames: Claimed assumption frames.
        budget: Work allowance.

    Returns:
        Exported guarded step.

    Raises:
        LibError: What `discharge` raises; `WRONG_KERNEL`; `LIMIT`. Failure records nothing.
    """
    _same(table._state, session._state)
    _same(table._state, step._state)
    _charge(budget, UInt64(len(frames)) + 1)
    var claimed = Dict[UInt32, Bool]()
    for attachment in step._claims(budget):
        _charge(budget)
        claimed[attachment.frame] = True
    # The frames the step uses, as `discharge` reads them: each becomes a binder of the prefix.
    # Compute and budget all guards before mutating the session with `session.discharge` (G9).
    var used = _frames_used(session, step, frames)
    var guards = List[_DagGuard]()
    var depth = 0
    for i in range(len(frames) - 1, -1, -1):
        _charge(budget)
        if not used[i]:
            continue
        var context = frames[i].context()
        if context in claimed:
            guards.append(_DagGuard(context, depth))
        depth += 1
    for guard in table._carry(session, step, depth, 0, budget):
        guards.append(guard)
    var result = session.discharge(step, frames)
    table._publish(result, guards^)
    return result


def discharge(session: Session, mut table: ClaimTable, guarded: Step, proof: Step,
              mut budget: Budget) raises LibError -> Step:
    """Discharge a claimed premise of `guarded` with `proof`.

    Args:
        session: Owning session.
        table: Claim table.
        guarded: Guarded step.
        proof: Checked premise proof.
        budget: Work allowance.

    Returns:
        Discharged step.

    Raises:
        LibError: What `imp_elim` raises; `WRONG_KERNEL`; `LIMIT`. Failure records nothing.
    """
    _same(table._state, session._state)
    _charge(budget)
    var guards = table._carry(session, guarded, 0, 1, budget)
    var result = session.imp_elim(guarded, proof)
    table._publish(result, guards^)
    return result
