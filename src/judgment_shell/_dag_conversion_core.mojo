"""Checked conversion results and guard-aware proof composition over the bank session.

`Converted` and `Conversion` (exported) work over a `Session`, its frames, expressions and steps. A result's
proof is validated against the actual input and frame before use: the input's free locals must lie on the frame's
chain, and the proof is moved into the frame (`move_to`) and its statement compared by canonical node with the
advertised guarded equality. An accepted proof is restated (`convert`) as that equality exactly as authored, so later
steps read its implication and equation. Session expressions are canonical by construction, so an input needs no
separate canonicity check.
"""
from .errors import _charge as _charge_work

from termbank import Budget

from .errors import LibError, LibErrorKind
from ._ws_rows import _same
from ._ws_handles import Expr, Frame, Step, implies
from .ws_session import Session
from ._dag_derived import _lies_under, move_to
from ._dag_equalities import Equality, transitive
from ._dag_builders import Props
from ._dag_guards import Guard, _parts, meaning, normalize


comptime _charge = _charge_work["conversion work: ", True]


@fieldwise_init
struct Converted(Movable):
    """An equality conversion's output, guard and step.

    Combinators validate every component against the actual input and frame before using its step.
    """

    var output: Expr
    """The proposed output term."""
    var guard: Guard
    """The equality's condition, or TOP for an unconditional conversion."""
    var proof: Step
    """A step concluding guard implies input equals output, or the bare equality for TOP."""


trait Conversion(Movable, Deinitable):
    """Rewrite a session term with evidence under an explicit guard, as `Conversion`."""

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        """Attempt one conversion in the supplied frame.

        Args:
            d: The session owning all syntax and evidence.
            frame: The frame where the input and result must be usable.
            t: The input term.
            budget: Shared allowance for search, traversal, and construction.

        Returns:
            A checked guarded equality result, or None when inapplicable.

        Raises:
            LibError: Typed ownership, scope, shape, and budget refusals.
        """
        ...


def _scope_input(d: Session, frame: Frame, t: Expr, mut budget: Budget) raises LibError:
    # Ownership, liveness and scope: the term's free locals lie on the frame's chain.
    _same(d._state, frame._state)
    _same(d._state, t._state)
    _charge(budget)
    _ = frame.context()
    _ = t.node()
    _lies_under(d, frame, t)


def _input(d: Session, frame: Frame, t: Expr, mut budget: Budget) raises LibError:
    _scope_input(d, frame, t, budget)
    d.require_expression_signature(frame, t)


def _validate(d: Session, frame: Frame, input: Expr, mut result: Converted,
              mut budget: Budget) raises LibError:
    _input(d, frame, input, budget)
    _input(d, frame, result.output, budget)
    _same(d._state, result.guard._state)
    _same(d._state, result.proof._state)
    var guard = meaning(d, result.guard, budget, frame)
    var equation = d.equal_at(frame, input, result.output)
    var expected = Props(d, frame).imp(guard, equation)
    var proof = move_to(d, result.proof, frame)
    var actual = proof.statement().node()
    var top = result.guard.kind() == Guard.TOP
    if top and actual == equation.node():
        result.proof = d.convert(proof, equation)
        return
    if actual != expected.node():
        raise LibError(LibErrorKind.SHAPE, "Conversion proof does not establish its advertised guarded equality")
    proof = d.convert(proof, expected)
    if top:
        _charge(budget)
        proof = d.convert(d.imp_elim(proof, d.truth(frame)), equation)
    result.proof = proof


def _equation(d: Session, frame: Frame, result: Converted, guard: Step,
              mut budget: Budget) raises LibError -> Step:
    _charge(budget)
    if result.guard.kind() == Guard.TOP:
        return move_to(d, result.proof, frame)
    return d.imp_elim(result.proof, guard)


def _normalized(d: Session, frame: Frame, input: Expr, var result: Converted,
                mut budget: Budget) raises LibError -> Converted:
    _validate(d, frame, input, result, budget)
    if result.guard.kind() == Guard.TOP:
        return result^
    var equivalence = normalize(d, frame, result.guard, budget)
    var guard = meaning(d, equivalence.normalized, budget, frame)
    var proof: Step
    _charge(budget)
    if equivalence.normalized.kind() == Guard.TOP:
        var old_guard = d.imp_elim(equivalence.backward, d.truth(frame))
        proof = _equation(d, frame, result, old_guard, budget)
    else:
        var h = d.assume(frame, guard)
        var old_guard = d.imp_elim(equivalence.backward, d.hypothesis(h))
        proof = d.imp_intro(h, d.imp_elim(result.proof, old_guard))
    var normalized = Guard.top(d)
    swap(normalized, equivalence.normalized)
    var final = Converted(result.output, normalized^, proof)
    _validate(d, frame, input, final, budget)
    return final^


def _identity(d: Session, frame: Frame, t: Expr, mut budget: Budget) raises LibError -> Converted:
    _input(d, frame, t, budget)
    return Converted(t, Guard.top(d), d.eq_refl(frame, t))


def _then(d: Session, frame: Frame, input: Expr, first: Converted, second: Converted,
          mut budget: Budget) raises LibError -> Converted:
    var guard = Guard.all_(d, [first.guard.clone(budget), second.guard.clone(budget)], budget)
    var condition = meaning(d, guard, budget, frame)
    var h = d.assume(frame, condition)
    var parts = _parts(d, d.hypothesis(h), 2, budget)
    var a = _equation(d, h, first, parts[0], budget)
    var b = _equation(d, h, second, parts[1], budget)
    var combined = transitive(d, Equality(input, first.output, a), Equality(first.output, second.output, b))
    var proof = d.imp_intro(h, combined.proof)
    return _normalized(d, frame, input, Converted(second.output, guard^, proof), budget)
