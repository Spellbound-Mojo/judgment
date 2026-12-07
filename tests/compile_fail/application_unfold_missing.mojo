# expect: missing required argument: 'unfold'
"""Unfolding requires both its target and negation constant."""
from judgment_shell import Expr, Session
from judgment_shell._dag_proof_state import _ApplyUnfold


def incomplete(term: Expr) -> _ApplyUnfold:
    return _ApplyUnfold(term)


def main() raises:
    var session = Session()
    _ = incomplete(session.prop("P"))
