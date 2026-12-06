"""Evidence labels over the bank session.

`EvidenceLabel`, `label` and `label_unchecked` work over a `Session`. The classes and sources are the session's own
(`Step.dependencies`, which classifies each declaration from the provenance the session registers on import); the
claims are the step's open ones and the exported guards a claim table tracks. A session's rows are never remapped.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from termbank import Budget

from .errors import LibError, LibErrorKind
from .dependency_class import DEPENDENCY_CLASS_COUNT, DependencyClass, EvidenceLevel
from ._ws_rows import _same
from ._ws_details import Dependency
from ._ws_handles import ClaimAttachment, Step
from .ws_session import Session
from ._dag_claims import ClaimTable


comptime _charge = _charge_work["label work: ", True]


struct EvidenceLabel(Copyable):
    """A description of evidence, never a replacement for it, as `EvidenceLabel`. For an `UNCHECKED` label the empty
    lists mean unknown."""

    var level: EvidenceLevel
    """`CHECKED` for a step; `UNCHECKED` for a recipe."""
    var classes: List[DependencyClass]
    """Distinct classes, in their code order."""
    var declarations: List[Dependency]
    """Distinct declarations, in declaration order."""
    var claims: List[ClaimAttachment]
    """Open claims in frame order, then tracked exported ones by depth."""

    def __init__(out self, level: EvidenceLevel, var classes: List[DependencyClass],
                 var declarations: List[Dependency], var claims: List[ClaimAttachment]):
        """A label.

        Args:
            level: Its level.
            classes: Its classes.
            declarations: Its declarations.
            claims: Its claims.
        """
        self.level = level
        self.classes = classes^
        self.declarations = declarations^
        self.claims = claims^


def label(session: Session, claims: ClaimTable, step: Step, mut budget: Budget) raises LibError -> EvidenceLabel:
    """Compute the evidence label of `step` with respect to `claims`.

    Its claims are the step's open claims, then its exported ones, each listed once by its original frame (and
    decider), in first-occurrence order.

    Args:
        session: Owning session.
        claims: Claim table.
        step: Checked step.
        budget: Work allowance.

    Returns:
        Computed `EvidenceLabel`.

    Raises:
        LibError: `WRONG_KERNEL` for another session's table; `KERNEL` for a stale step; `LIMIT`.
    """
    _same(claims._state, session._state)
    _same(session._state, step._state)
    step._check()
    _charge(budget)
    var declarations = step.dependencies()
    var flags = List[Bool](length=DEPENDENCY_CLASS_COUNT, fill=False)
    for dep in declarations:
        _charge(budget, UInt64(dep.source.byte_length()) + 1)
        flags[Int(dep.cls.code())] = True
    var snapshot = claims.inspect(session, step, budget)
    # The open claims, then the exported ones, each claim once by its original frame (L2.5): a frame open in the
    # context and also exported as a guard is listed at its first occurrence. A frame carries one claim per decider
    # (keyed by frame and decider), so the decider is part of the key and no decider's claim is dropped.
    var found = List[ClaimAttachment]()
    var seen = Dict[String, Bool]()
    for item in snapshot.context:
        _once(found, seen, item, budget)
    for item in snapshot.guards:
        _once(found, seen, item, budget)
    if len(found) > 0:
        flags[Int(DependencyClass.EXTERNAL.code())] = True
    var classes = List[DependencyClass]()
    for code in range(DEPENDENCY_CLASS_COUNT):
        if flags[code]:
            classes.append(DependencyClass(UInt8(code)))
    return EvidenceLabel(EvidenceLevel.CHECKED, classes^, declarations^, found^)


def _once(mut found: List[ClaimAttachment], mut seen: Dict[String, Bool], item: ClaimAttachment,
          mut budget: Budget) raises LibError:
    # Append a claim unless one of its frame and decider is listed; charged by the key's length.
    _charge(budget, UInt64(item.decider.byte_length()) + 1)
    var key = String(item.frame, "|", item.decider)
    if key in seen:
        return
    seen[key] = True
    found.append(item.copy())


def label_unchecked() -> EvidenceLabel:
    """Return an unchecked evidence label marker.

    Returns:
        An unchecked `EvidenceLabel`.
    """
    return EvidenceLabel(EvidenceLevel.UNCHECKED, List[DependencyClass](), List[Dependency](),
                            List[ClaimAttachment]())
