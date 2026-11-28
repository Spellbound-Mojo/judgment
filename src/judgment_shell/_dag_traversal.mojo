"""Iterative proof-producing traversal over the bank session.

`DagEqualityWalker` and `dag_walk_equalities` work over a `Session`, its frames and expressions; `_dag_public` exports the same
`EqualityWalker` contract and forwards `walk_equalities` directly. Terms are read through the session's views
(`_dag_views`) and binders opened at fresh fixed variables. Each distinct (frame, node) is processed once; every
result is validated against its original and moved to its occurrence's frame. A let is refused unless an entry hook
eliminates it.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from termbank import Budget

from .errors import LibError, LibErrorKind
from ._ws_handles import Expr, Frame
from .ws_session import Session
from ._dag_derived import fresh_name
from ._dag_equalities import Equality, dag_equality, reflexivity
from ._dag_views import TermView, open_binder_at, view_at


comptime _charge = _charge_work["traversal work: ", True]


trait EqualityWalker:
    """Policy controlling recursive equality rewriting over a `Session`."""

    def enter(mut self, d: Session, frame: Frame, term: Expr, mut budget: Budget) raises LibError -> Optional[Equality]:
        """Inspect `term` before descending; return an `Equality` to stop descending, or None to recurse.

        Args:
            d: Owning session.
            frame: Current proof frame.
            term: Current sub-expression.
            budget: Work allowance.

        Returns:
            Replacement equality or None.

        Raises:
            LibError: On invalid handles or exhaustion.
        """
        ...

    def application(mut self, d: Session, frame: Frame, original: Expr, function: Equality,
                    arguments: List[Equality], mut budget: Budget) raises LibError -> Equality:
        """Combine equalities for an application's head and arguments.

        Args:
            d: Owning session.
            frame: Current proof frame.
            original: Original application expression.
            function: Function equality.
            arguments: Argument equalities.
            budget: Work allowance.

        Returns:
            Combined equality for the application.

        Raises:
            LibError: On invalid equalities or exhaustion.
        """
        ...

    def abstraction(mut self, d: Session, frame: Frame, inner: Frame, body: Equality,
                    mut budget: Budget) raises LibError -> Equality:
        """Combine an equality derived under a binder into an abstraction equality.

        Args:
            d: Owning session.
            frame: Enclosing proof frame.
            inner: Opened binder frame.
            body: Body equality at `inner`.
            budget: Work allowance.

        Returns:
            Equality between abstractions.

        Raises:
            LibError: On invalid equality or exhaustion.
        """
        ...


comptime DagEqualityWalker = EqualityWalker & Movable
"""Existing internal policies also retain their move conformance; traversal only borrows the shared contract."""

struct _Visit(Copyable):
    var frame: Frame
    var term: Expr
    var phase: Int
    var children: List[Expr]
    var inner: Optional[Frame]

    def __init__(out self, frame: Frame, term: Expr):
        self.frame = frame
        self.term = term
        self.phase = 0
        self.children = List[Expr]()
        self.inner = None


def _key(frame: Frame, term: Expr) raises LibError -> Int:
    # (frame, node) as one integer: both are u32 rows.
    return (Int(frame.context()) << 32) | Int(term.node())


def _result(d: Session, frame: Frame, original: Expr, result: Equality) raises LibError -> Equality:
    # A hook's equality must start at the original and lie at a frame the occurrence's extends; it is validated and
    # moved there.
    if result.left.node() != original.node():
        raise LibError(LibErrorKind.KERNEL, "walker input mismatch: the equality does not start at the original")
    d.require_expression_signature(frame, result.left)
    d.require_expression_signature(frame, result.right)
    var checked = dag_equality(d, original, result.right, d.lift_to(result.proof, frame))
    return checked


def dag_walk_equalities[W: EqualityWalker](
    d: Session, frame: Frame, term: Expr, mut policy: W, mut budget: Budget, functions: Bool = True
) raises LibError -> Equality:
    """Rewrite a term iteratively, opening binders and validating hook evidence, as `walk_equalities`.

    Applications visit children right to left and keep source argument order. Each distinct (frame, node) is
    processed once, with caller-charged work.

    Parameters:
        W: The policy.

    Args:
        d: The session.
        frame: The root frame; its chain fixes the term's locals.
        term: The input.
        policy: The rewrite hooks.
        budget: Shared by traversal, hooks and reconstruction.
        functions: Whether to rewrite application functions as well as arguments.

    Returns:
        A validated equality from the term to the rewritten result.

    Raises:
        LibError: `LIMIT` on exhaustion; `UNSUPPORTED` for a let no hook eliminates; what the hooks and steps raise.
    """
    _ = d.eq_refl(frame, term)
    var done = Dict[Int, Equality]()
    var stack: List[_Visit] = [_Visit(frame, term)]
    while len(stack):
        _charge(budget)
        var visit = stack.pop()
        d.require_expression_signature(visit.frame, visit.term)
        var key = _key(visit.frame, visit.term)
        if key in done:
            done[key] = _result(d, visit.frame, visit.term, done.get(key).value())
            continue
        if visit.phase == 0:
            var replacement = policy.enter(d, visit.frame, visit.term, budget)
            if replacement:
                done[key] = _result(d, visit.frame, visit.term, replacement.value())
                continue
            var inspected = view_at(d, visit.frame, visit.term, budget)
            if inspected.kind() == TermView.LAMBDA:
                var opened = open_binder_at(d, visit.frame, visit.term, fresh_name(d, "rewrite"), budget)
                visit.phase = 2
                visit.inner = opened[0]
                visit.children.append(opened[2])
                var body_visit = _Visit(opened[0], opened[2])
                stack.append(visit^)
                stack.append(body_visit^)
                continue
            if inspected.kind() == TermView.APPLY:
                visit.children.append(inspected.apply()[0])
                for child in inspected.apply()[1]:
                    _charge(budget)
                    visit.children.append(child)
                visit.phase = 1
                _charge(budget, UInt64(len(visit.children)))
                var children = visit.children.copy()
                var here = visit.frame
                stack.append(visit^)
                for i in range(0 if functions else 1, len(children)):
                    _charge(budget)
                    stack.append(_Visit(here, children[i]))
                continue
            if inspected.kind() == TermView.LET:
                raise LibError(LibErrorKind.UNSUPPORTED, "equality traversal requires normalized let terms")
            done[key] = reflexivity(d, visit.frame, visit.term)
            continue
        var result: Equality
        if visit.phase == 2:
            var inner = visit.inner.value()
            var body = done.get(_key(inner, visit.children[0])).value()
            result = policy.abstraction(d, visit.frame, inner, body, budget)
        else:
            var arguments = List[Equality]()
            for i in range(1, len(visit.children)):
                _charge(budget)
                arguments.append(done.get(_key(visit.frame, visit.children[i])).value())
            var function = done.get(_key(visit.frame, visit.children[0])).value() if functions else reflexivity(
                d, visit.frame, visit.children[0]
            )
            result = policy.application(d, visit.frame, visit.term, function, arguments, budget)
        done[key] = _result(d, visit.frame, visit.term, result)
    return done.get(_key(frame, term)).value()
