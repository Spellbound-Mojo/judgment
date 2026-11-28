"""Bounded support antichains and proof-bearing activation of factored guards over the bank session.

`SupportEntry`, `SupportBucket` and `Activation` (exported) work over a `Session`, its frames, expressions and
steps, with fixed bounds, staging, caller-charged work and error kinds. Records keep their session's state: handles
of another session are `WRONG_KERNEL`, and a stale handle is refused when it is used (`KERNEL`, G6). Term identity is
the canonical bank node (`Expr.node`); obligation sets and retained entries are ordered by the structural term
order (`compare`, T1.6). A witness's context is the frame its step lies at (`_frame_of`); certifying a term in a
context is the scope check `_lies_under`, and weakening is `move_to`.
"""
from .errors import _charge as _charge_work

from std.memory import ArcPointer
from termbank import Budget

from .errors import LibError, LibErrorKind
from ._ws_state import _DagState
from ._ws_rows import _same
from ._ws_handles import Expr, Frame, Step, compare
from .ws_session import Session
from ._dag_builders import Props
from ._dag_derived import _frame_of, _lies_under, move_to
from ._dag_guards import Guard, _cases, _child_terms, _conjoin, _fold, _inject, _meanings
from ._dag_order import _sort_term_indices


comptime _charge = _charge_work["support work: ", True]


struct SupportEntry(Copyable):
    """Retain obligations and a session witness of their conjunction implying C, as `SupportEntry`."""

    var obligations: List[Expr]
    """Propositions treated as a finite set in structural order."""
    var witness: Step
    """The checked implication, validated by insertion into a bucket."""
    var _state: ArcPointer[_DagState]

    def __init__(out self, var obligations: List[Expr], witness: Step):
        """Describe one support for validation by its bucket.

        Args:
            obligations: Proposed obligation set, consumed by construction.
            witness: The session implication that supplies the owning session.
        """
        self.obligations = obligations^
        self.witness = witness
        self._state = witness._state.copy()


def _sorted_terms(d: Session, terms: List[Expr], mut budget: Budget) raises LibError -> List[Expr]:
    # Stable structural order (T1.6), then deduplication by node.
    _charge(budget, UInt64(len(terms)))
    var order = List[Int](capacity=len(terms))
    for i in range(len(terms)):
        order.append(i)
    _sort_term_indices(d, terms, order, budget)
    var result = List[Expr]()
    for i in order:
        _charge(budget)
        var t = terms[i]
        if len(result) == 0 or result[len(result) - 1].node() != t.node():
            result.append(t)
    return result^


def _node_order(d: Session, a: Expr, b: Expr) raises LibError -> Int:
    # The structural order (T1.6), independent of interning history (G1).
    return compare(d, a, b)


def _subset(d: Session, a: List[Expr], b: List[Expr], mut budget: Budget) raises LibError -> Bool:
    # Whether sorted `a` is a subset of sorted `b`.
    var i = 0
    var j = 0
    while i < len(a) and j < len(b):
        _charge(budget)
        var order = _node_order(d, a[i], b[j])
        if order < 0:
            return False
        if order == 0:
            i += 1
        j += 1
    return i == len(a)


def _entry_order(d: Session, a: SupportEntry, b: SupportEntry, mut budget: Budget) raises LibError -> Int:
    # Cardinality first, then the obligations' structural order lexicographically.
    if len(a.obligations) != len(b.obligations):
        return -1 if len(a.obligations) < len(b.obligations) else 1
    for i in range(len(a.obligations)):
        _charge(budget)
        var order = _node_order(d, a.obligations[i], b.obligations[i])
        if order:
            return order
    return 0


def _witness(d: Session, frame: Frame, expected: Expr, evidence: Step,
             mut budget: Budget) raises LibError -> Step:
    # Evidence for exactly `expected`, moved to the frame.
    _same(frame._state, d._state)
    _same(expected._state, d._state)
    _same(evidence._state, d._state)
    _charge(budget)
    _ = evidence.statement().node()
    _lies_under(d, frame, expected)
    var result = move_to(d, evidence, frame)
    if result.statement().node() != expected.node():
        raise LibError(LibErrorKind.SHAPE, "Evidence proves a different proposition")
    return result


struct SupportBucket(Movable):
    """Retain a bounded antichain of independently checked sufficient supports, as `SupportBucket`.

    Entries are sorted by cardinality and then by the obligations' bank node
    ids; eviction removes the last entry. A bound loses opportunities only: it
    never removes an obligation from a retained witness. All handles are valid
    while their rows are; discard or rebuild this bucket after a rollback.
    """

    var _state: ArcPointer[_DagState]
    var _conclusion: Expr
    var _bound: Int
    var _entries: List[SupportEntry]

    def __init__(out self, conclusion: Expr, bound: Int) raises LibError:
        """Create an empty bucket for one fixed conclusion.

        Args:
            conclusion: The proposition, validated at insertion/use.
            bound: Maximum retained entries; zero retains none.

        Raises:
            LibError: `FORMAT` for a negative bound.
        """
        if bound < 0:
            raise LibError(LibErrorKind.FORMAT, "A support bound cannot be negative")
        self._state = conclusion._state.copy()
        self._conclusion = conclusion
        self._bound = bound
        self._entries = List[SupportEntry]()

    def insert(mut self, d: Session, entry: SupportEntry, mut budget: Budget) raises LibError -> Bool:
        """Validate a witness and atomically update the bounded antichain.

        Args:
            d: The owning session.
            entry: Obligations and their implication witness.
            budget: Shared allowance for validation, set comparison, and copies.

        Returns:
            True exactly when the retained applicability sets change.

        Raises:
            LibError: `SHAPE` for a mismatched witness or non-proposition,
                `WRONG_KERNEL`, `KERNEL` for a stale handle or an obligation
                outside the witness's frame, `LIMIT`, or a refused step.
                Failure leaves all retained entries unchanged.
        """
        _same(self._state, d._state)
        _same(entry._state, d._state)
        _same(entry.witness._state, d._state)
        var frame = _frame_of(d, entry.witness)
        var actual = entry.witness.statement()
        _ = self._conclusion.node()
        for t in entry.obligations:
            _charge(budget)
            _same(t._state, d._state)
            _lies_under(d, frame, t)
        var obligations = _sorted_terms(d, entry.obligations, budget)
        var antecedent = _fold(d, obligations, True, budget)
        var p = Props(d)
        var expected = p.imp(antecedent, self._conclusion)
        if actual.node() != expected.node():
            raise LibError(LibErrorKind.SHAPE, "Support witness must prove sorted obligations implying the conclusion")
        for old in self._entries:
            _charge(budget)
            _ = old.witness.statement()
            if _subset(d, old.obligations, obligations, budget):
                return False
        if self._bound == 0:
            return False
        var staged = List[SupportEntry]()
        for old in self._entries:
            _charge(budget)
            if not _subset(d, obligations, old.obligations, budget):
                _charge(budget, UInt64(len(old.obligations)))
                staged.append(old.copy())
        var incoming = SupportEntry(obligations^, entry.witness)
        var at = len(staged)
        for i in range(len(staged)):
            _charge(budget)
            if _entry_order(d, incoming, staged[i], budget) < 0:
                at = i
                break
        if at >= self._bound:
            return False
        # Charge each retained list copy before publishing the staged result.
        var result = List[SupportEntry]()
        for i in range(len(staged) + 1):
            _charge(budget)
            if i == at:
                _charge(budget, UInt64(len(incoming.obligations)))
                result.append(incoming.copy())
            if i < len(staged) and len(result) < self._bound:
                _charge(budget, UInt64(len(staged[i].obligations)))
                result.append(staged[i].copy())
        self._entries = result^
        return True

    def entries(self, mut budget: Budget) raises LibError -> List[SupportEntry]:
        """Copy the retained entries in deterministic applicability order.

        Args:
            budget: Shared allowance charged for each entry and obligation.

        Returns:
            Independent records sharing the same session handles.

        Raises:
            LibError: `LIMIT` on exhaustion.
        """
        _charge(budget, UInt64(len(self._entries)))
        for entry in self._entries:
            _charge(budget, UInt64(len(entry.obligations)))
        return self._entries.copy()

    def disjunction_proof(self, d: Session, frame: Frame, mut budget: Budget) raises LibError -> Step:
        """Prove that the disjunction of retained supports implies the conclusion.

        Args:
            d: The owning session.
            frame: A frame extending every retained witness's frame.
            budget: Shared allowance for traversal and constructive cases.

        Returns:
            A session implication; an empty bucket proves False implies C.

        Raises:
            LibError: `SHAPE` for incompatible witness frames,
                `WRONG_KERNEL`, `KERNEL` for a stale handle or a conclusion
                outside the frame, `LIMIT`, or a refused step.
        """
        _same(self._state, d._state)
        _same(frame._state, d._state)
        frame._check()
        _ = self._conclusion.node()
        _lies_under(d, frame, self._conclusion)
        var terms = List[Expr]()
        var witnesses = List[Step]()
        for entry in self._entries:
            _charge(budget)
            terms.append(_fold(d, entry.obligations, True, budget))
            witnesses.append(move_to(d, entry.witness, frame))
        return _cases(d, frame, terms, witnesses, self._conclusion, budget)


struct Activation(Movable):
    """Track child evidence and expose activation only as a checked step, as `Activation`.

    This record keeps its guard, frame and proofs, valid while their rows
    are. Whole-disjunction evidence suffices without choosing a disjunct (A13).
    """

    var _state: ArcPointer[_DagState]
    var _frame: Frame
    var _guard: Guard
    var _meaning: Expr
    var _children: List[Expr]
    var _proofs: List[Optional[Step]]
    var _whole: Optional[Step]

    def __init__(out self, d: Session, var guard: Guard, frame: Frame, mut budget: Budget) raises LibError:
        """Validate a guard and create a frame-specific evidence record.

        Args:
            d: The owning session.
            guard: The factored guard, consumed by construction.
            frame: Scope for evidence and the activated step.
            budget: Shared allowance for validating the guard and its children.

        Raises:
            LibError: `WRONG_KERNEL`, `SHAPE` for a non-proposition atom,
                `KERNEL` for a stale handle or a guard outside the frame,
                `LIMIT`, or a refused step.
        """
        _same(guard._state, d._state)
        _same(frame._state, d._state)
        frame._check()
        var p = Props(d)
        var values = _meanings(p, guard, budget)
        self._meaning = values[guard._root]
        _lies_under(d, frame, self._meaning)
        self._children = _child_terms(guard, guard._root, values, budget)
        _charge(budget, UInt64(len(self._children)))
        self._proofs = List[Optional[Step]](length=len(self._children), fill=None)
        self._whole = None
        if guard.kind() == Guard.TOP or (guard.kind() == Guard.ALL and len(self._children) == 0):
            self._whole = d.truth(frame)
        self._state = d._state.copy()
        self._frame = frame
        self._guard = guard^

    def evidence(self, d: Session, mut budget: Budget) raises LibError -> Optional[Step]:
        """Read a validated whole-guard proof if activation has completed.

        Args:
            d: The owning session.
            budget: Shared work allowance.

        Returns:
            The checked whole guard, or no step while it is unresolved.

        Raises:
            LibError: `WRONG_KERNEL`, `KERNEL` for a stale handle, `LIMIT`, or a refused step.
        """
        _same(self._state, d._state)
        _charge(budget)
        self._frame._check()
        _ = self._meaning.node()
        if self._whole:
            return _witness(d, self._frame, self._meaning, self._whole.value(), budget)
        return None

    def offer_whole(mut self, d: Session, evidence: Step,
                    mut budget: Budget) raises LibError -> Optional[Step]:
        """Activate directly from a proof of the complete guard.

        Args:
            d: The owning session.
            evidence: A proof at this frame or a frame it extends.
            budget: Shared allowance for validation and weakening.

        Returns:
            A checked proof of the whole guard at the activation frame.

        Raises:
            LibError: `SHAPE` for another proposition or an incompatible frame,
                `WRONG_KERNEL`, `KERNEL` for a stale handle, `LIMIT`, or a refused step.
        """
        _same(self._state, d._state)
        var result = _witness(d, self._frame, self._meaning, evidence, budget)
        self._whole = result
        return result

    def offer(mut self, d: Session, child: Int, evidence: Step,
              mut budget: Budget) raises LibError -> Optional[Step]:
        """Offer evidence for one immediate ALL or ANY child.

        Args:
            d: The owning session.
            child: A zero-based immediate child position.
            evidence: A proof of that exact child's proposition.
            budget: Shared allowance for validation and proof construction.

        Returns:
            A whole-guard proof when all conjunction children, one disjunction
            child, or earlier whole evidence suffice; otherwise no step.

        Raises:
            LibError: `FORMAT` for an invalid child, `SHAPE` for unsuitable
                evidence, `WRONG_KERNEL`, `KERNEL` for a stale handle, `LIMIT`,
                or a refused step. Failure does not publish the proposed child proof.
        """
        _same(self._state, d._state)
        if child < 0 or child >= len(self._children):
            raise LibError(LibErrorKind.FORMAT, "Invalid activation child")
        var offered = _witness(d, self._frame, self._children[child], evidence, budget)
        var whole = self._whole
        if not whole:
            if self._guard.kind() == Guard.ANY:
                whole = _inject(d, self._children, child, offered, budget)
            else:
                var complete = True
                var proofs = List[Step]()
                for i in range(len(self._proofs)):
                    _charge(budget)
                    if i == child:
                        proofs.append(offered)
                    elif self._proofs[i]:
                        proofs.append(self._proofs[i].value())
                    else:
                        complete = False
                if complete:
                    whole = _conjoin(d, self._frame, proofs, budget)
        if whole:
            whole = _witness(d, self._frame, self._meaning, whole.value(), budget)
        self._proofs[child] = offered
        self._whole = whole
        return whole
