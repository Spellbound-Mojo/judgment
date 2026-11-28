"""Expr-keyed numeric points and filter witnesses (Definition N-1, Proposition N-3, Algorithm N-4).

`ExactPoint` and `FilterVerdict` are public (`scalar`). These adapters only preserve ordered handle/value pairs around
the numeric operations. Point construction deliberately does not validate assignments: every supplied pair, including
an unused one, reaches the evaluator's owner, lifetime, type and duplicate checks. Numeric results are testing
evidence and never proof objects.

The numeric API has no caller Budget. Projection preserves the value-copy contract and validation order; it does not
claim separate APN-copy accounting. After refutation, witness pairing prepays its added list work from the session
allowance, then moves the exact values without copying their APN payloads. The caller supplies the profile's
`_DagProofs` and the atom's parts.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession
from ._dag_filter import _dag_refute
from ._dag_numeric import _dag_decide, _dag_evaluate
from ._dag_proofs import _DagProofs
from ._filter_core import FilterConfig, _INCONCLUSIVE, _PASSED, _REFUTED
from ._numeric_types import ExactValue, GuardDecision, NumericValue


struct ExactPoint(Copyable):
    """An ordered exact assignment, with live session handles checked when a numeric operation consumes it."""

    var assignment: List[Tuple[DagExpr, ExactValue]]
    """Ordered pairs mapping session constant expressions to exact values."""

    def __init__(out self, var assignment: List[Tuple[DagExpr, ExactValue]] = []):
        """Construct an exact assignment from ordered `(Expr, ExactValue)` pairs.

        Args:
            assignment: Ordered constant-to-value pairs.
        """
        self.assignment = assignment^


@fieldwise_init
struct FilterVerdict(Copyable):
    """The unchanged filter result, with its first witness paired with the original variable handles."""

    var kind: UInt8
    """Outcome tag (`PASSED`, `REFUTED`, or `INCONCLUSIVE`)."""
    var points: Int
    """Number of sample points evaluated."""
    var witness: Optional[ExactPoint]
    """First refuting exact assignment paired with the input variables, if refuted."""
    var lhs: Optional[NumericValue]
    """Evaluated left-hand value at the witness point, if refuted."""
    var rhs: Optional[NumericValue]
    """Evaluated right-hand value at the witness point, if refuted."""
    var undecided: Int
    """Count of sampled points whose comparison remained undecided."""
    var total: Int
    """Total sample points attempted across the grid."""
    comptime PASSED = _PASSED
    """No counterexample was found across the sampled points."""
    comptime REFUTED = _REFUTED
    """A finite counterexample witness was found."""
    comptime INCONCLUSIVE = _INCONCLUSIVE
    """Sampling did not separate the expressions decisively."""


def _point_parts(at: ExactPoint) -> Tuple[List[DagExpr], List[ExactValue]]:
    var constants = List[DagExpr]()
    var values = List[ExactValue]()
    for pair in at.assignment:
        constants.append(pair[0])
        values.append(pair[1].copy())
    return (constants^, values^)


def _dag_evaluate_at(d: _DagSession, mut p: _DagProofs, term: DagExpr, at: ExactPoint,
                     precision: Int, max_precision: Int) raises LibError -> NumericValue:
    """Evaluate at an Expr-keyed point, retaining the low-level evaluator's validation and numeric semantics."""
    var parts = _point_parts(at)
    return _dag_evaluate(d, p, term, parts[0], parts[1], precision, max_precision)


def _dag_decide_at(d: _DagSession, mut p: _DagProofs, kind: UInt8, operands: List[DagExpr], relation: UInt8,
                   function: Optional[String], at: ExactPoint, precision: Int,
                   max_precision: Int) raises LibError -> GuardDecision:
    """Decide the existing atom parts at an Expr-keyed point; a decision supplies no proof authority."""
    var parts = _point_parts(at)
    return _dag_decide(d, p, kind, operands, relation, function, parts[0], parts[1], precision, max_precision)


def _witness_point(d: _DagSession, variables: List[DagExpr],
                   var values: List[ExactValue]) raises LibError -> ExactPoint:
    # Internal: the refuter has already validated every variable and supplied exactly one value per variable.
    # Int-sized list lengths ensure 2*n+1 fits UInt64. Pay before any new list growth or value movement.
    d.spend(2 * UInt64(len(variables)) + 1)
    var assignment = List[Tuple[DagExpr, ExactValue]]()
    for i in range(len(variables) - 1, -1, -1):
        assignment.append((variables[i], values.pop()))
    assignment.reverse()
    return ExactPoint(assignment^)


def _dag_refute_at(d: _DagSession, mut p: _DagProofs, lhs: DagExpr, rhs: DagExpr, guard: DagExpr,
                   variables: List[DagExpr], config: FilterConfig) raises LibError -> FilterVerdict:
    """Refute with the existing sampler and retain the first witness in exactly the supplied variable order."""
    var previous_kind = p.rationals
    var result = _dag_refute(d, p, lhs, rhs, guard, variables, config)
    var witness: Optional[ExactPoint] = None
    if result.witness:
        try:
            witness = _witness_point(d, variables, result.witness.take())
        except e:
            # The new packaging refusal must not expose a newly cached kind in the caller's construction.
            # No profile roles, names or proof state were changed by numeric evaluation.
            p.rationals = previous_kind
            e.message = String("pairing the numeric witness: ", e.message)
            raise e^
    var left: Optional[NumericValue] = None
    var right: Optional[NumericValue] = None
    if result.lhs:
        left = result.lhs.take()
    if result.rhs:
        right = result.rhs.take()
    return FilterVerdict(result.kind, result.points, witness^, left^, right^,
                         result.undecided, result.total)


