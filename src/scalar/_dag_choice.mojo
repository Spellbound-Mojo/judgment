"""Checked choice witnesses over a proof-DAG session.

The predicate is its variable and body, the variable fixed on the proof's chain (it is also the existential's
witness), and the caller supplies the body's instance at the chosen term (`_epsilon`'s), which the session reaches by
conversion.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, implies as dag_implies, lambda_ as dag_lambda,
)
from judgment_shell import exists_elim as _exists_elim, move_to as _move_to
from ._dag_proofs import _DagProofs


def _epsilon(d: _DagSession, p: _DagProofs, variable: DagExpr, body: DagExpr) raises LibError -> DagExpr:
    """`ε (λx. φ)`."""
    return d.import_symbol(p.profile.name("epsilon"), [p.s.scalar])(dag_lambda(variable, body))


def _choose(d: _DagSession, p: _DagProofs, fixed: DagFrame, variable: DagExpr, body: DagExpr, exists: DagStep,
            instance: DagExpr) raises LibError -> DagStep:
    """`φ[ε(λx. φ)/x]` from `∃x. φ`.

    Args:
        d: The session.
        p: The adapter.
        fixed: `x`'s fix frame, directly under the frame the result belongs to.
        variable: `x`.
        body: `φ`.
        exists: A step authored as `∃x. φ`.
        instance: `φ` at `_epsilon(d, p, x, φ)`.

    Returns:
        `instance`, under the existence's frame.
    """
    var predicate = dag_lambda(variable, body)
    var h = p.assume(d, fixed, body)
    var law = d.use(h, d.fact(p.profile.name("choice")), [predicate, variable], [p.s.scalar])
    var chosen = d.imp_elim(d.convert(law, dag_implies(body, instance)), d.hypothesis(h))
    return _exists_elim(d, exists, fixed, h, chosen)


def _lift(d: _DagSession, step: DagStep, fixed: DagFrame, closed: DagExpr) raises LibError -> DagStep:
    """A step under a fix frame whose variable it does not mention, moved to the frame's parent: generalized over the
    variable, then instantiated at a closed term of its type (`∀x. φ` gives `φ`, `x` not in `φ`).

    A term whose binders are fixed variables pins every step that mentions it to their chain (one chain of frames per
    expression), so a proof about such a term runs under the deepest binder's frame and is lifted out frame by frame.
    """
    return d.forall_elim(d.forall_intro(fixed, _move_to(d, step, fixed)), closed)
