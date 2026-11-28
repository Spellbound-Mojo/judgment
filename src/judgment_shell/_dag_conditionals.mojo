"""Choice-defined conditionals over the bank session.

`conditional_body` and `conditional_branch` work over a `Session`. The body is an expression with fresh bound variables; the
branch laws are `_dag_derived`'s, here with the caller's allowance.
"""
from .errors import _charge as _charge_work

from termbank import Budget

from .errors import LibError, LibErrorKind
from ._ws_rows import TypeExpr
from ._ws_handles import Expr, Fact, Frame, Step, implies, dag_lambda
from .ws_session import Session
from ._dag_derived import _fresh_var, conditional_branch_fast, fresh_name


comptime _charge = _charge_work["conditional work: ", True]


def conditional_body(session: Session, epsilon: Expr, alpha: TypeExpr) raises LibError -> Expr:
    """Build the standard choice-based `ite` definition body at type `alpha`.

    Args:
        session: Owning session.
        epsilon: Choice constant at `alpha`.
        alpha: Branch type.

    Returns:
        Lambda body for `ite`.

    Raises:
        LibError: `KERNEL` for a stale handle or an ill-typed operator.
    """
    var p = _fresh_var(session, "P", session.prop_type())
    var x = _fresh_var(session, "x", alpha)
    var y = _fresh_var(session, "y", alpha)
    var z = _fresh_var(session, "z", alpha)
    var predicate = dag_lambda(z, implies(p, z == x) & implies(~p, z == y))
    return dag_lambda(p, dag_lambda(x, dag_lambda(y, epsilon(predicate))))


def conditional_branch(session: Session, frame: Frame, ite: Expr, choice: Fact, alpha: TypeExpr,
                       positive: Bool, mut budget: Budget) raises LibError -> Step:
    """Prove `ite True x y = x` (or `ite False x y = y`) using `choice`.

    Args:
        session: Owning session.
        frame: Proof frame.
        ite: Conditional constant at `alpha`.
        choice: Choice axiom/theorem fact.
        alpha: Branch type.
        positive: True for the `True` branch, False for the `False` branch.
        budget: Work allowance.

    Returns:
        Checked branch equation step.

    Raises:
        LibError: `LIMIT` on exhaustion; `KERNEL` for a conditional or law of another form.
    """
    _charge(budget, 50)
    return conditional_branch_fast(session, frame, ite, choice, alpha, positive)
