"""Rational literals over a proof-DAG session: the shared construction used by later proof recipes.

The rational literal kind is declared as `scalar.rationals`; later constructions find it by name
(`literal_kind_named`), once, at its first literal, and keeps the handle for the rest of the construction. A
construction runs inside one transaction, so the handle stays live while it is used.
"""
from apn_mojo import Rational
from judgment_core import LiteralValue
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession
from ._dag_proofs import _DagProofs


def _rational_literal(d: _DagSession, mut p: _DagProofs, value: Rational) raises LibError -> DagExpr:
    """`k.mk_lit(theory, kind, LiteralValue(value))`: the rational kind's literal of a value.

    Raises:
        LibError: `NO_MATCH` for a session without the rational kind; what `literal` raises.
    """
    if not p.rationals:
        p.rationals = d.literal_kind_named("scalar.rationals")
    return d.literal(p.rationals.value(), LiteralValue(value))
