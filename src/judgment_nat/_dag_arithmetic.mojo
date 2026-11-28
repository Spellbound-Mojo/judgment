"""Arithmetic on `nat.nat` in a proof-DAG session (Definition NR-7, Theorem NR-7).

`build_arithmetic` declares the arithmetic definitions and laws in one session transaction, after checking that none of their
names is in use: it commits them together, retaining each row's fact (a definition's by its equation), or discards
every one of them on any failure (G9).
"""
from judgment_shell import Fact as DagFact, Session as _DagSession
from termbank import Budget
from ._rows import _arithmetic_names
from .errors import NatError, NatErrorKind
from ._dag_syntax import _abandon_nat
from ._dag_arith_defs import _dag_defs
from ._dag_arith_order import _dag_order_laws
from ._dag_arith_product import _dag_product_laws
from ._dag_arith_sum import _dag_sub_laws, _dag_sum_laws
from ._dag_kit import _DAr
from ._dag_primrec import _declared
from ._dag_theory import NatTheory, _dag_validated
from ._rows import _spend


struct NatArithmetic(Movable):
    """The arithmetic rows, in order, with their names, as `NatArithmetic`."""

    var names: List[String]
    """The rows' names, in order."""
    var facts: List[DagFact]
    """Each row's fact: a definition's equation, a theorem's own."""

    def __init__(out self, var names: List[String], var facts: List[DagFact]):
        """Construct a natural-number arithmetic handle from its declaration names and checked facts.

        Args:
            names: Arithmetic declaration names in their declared order.
            facts: Corresponding checked fact handles.
        """
        self.names = names^
        self.facts = facts^

    def get(self, name: String) raises NatError -> DagFact:
        """A row's fact by name, as `NatArithmetic.get`.

        Raises:
            NatError: `NAME` when no arithmetic row has the name.
        """
        for i in range(len(self.names)):
            if self.names[i] == name:
                return self.facts[i]
        raise NatError(NatErrorKind.NAME, String("no arithmetic declaration ", name))


def _rows(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError -> List[DagFact]:
    # Every row, in the current transaction; the caller owns it.
    _dag_defs(d, ar, budget)
    _dag_sum_laws(d, ar, budget)
    _dag_product_laws(d, ar, budget)
    _dag_sub_laws(d, ar, budget)
    _dag_order_laws(d, ar, budget)
    if ar.names != _arithmetic_names():
        raise NatError(NatErrorKind.KERNEL, "the arithmetic declarations differ from NR1.4")
    var facts = List[DagFact]()
    for name in ar.names:
        facts.append(ar.fact(name))
    return facts^


def build_arithmetic(d: _DagSession, nat: NatTheory, mut budget: Budget) raises NatError -> NatArithmetic:
    """Declare the arithmetic of Definition NR-7 and the laws of Theorem NR-7, as `build_arithmetic`.

    Args:
        d: The session holding the natural numbers.
        nat: The natural numbers, from `build_nat`.
        budget: The caller's allowance.

    Returns:
        The 41 rows, their facts retained in the session.

    Raises:
        NatError: `SHAPE` or `WRONG_KERNEL` for natural numbers that are not this session's rows
            (`_dag_validated`); `NAME` when an arithmetic name is in use; `LIMIT` on exhaustion; `KERNEL` or
            `LIBRARY` for a refusal. On any failure no row of the call survives.
    """
    _dag_validated(d, nat)
    var names = _arithmetic_names()
    _spend(budget, len(names))
    for name in names:
        if _declared(d, name):
            raise NatError(NatErrorKind.NAME, String(name, " is already declared"))
    var ar = _DAr(d, nat)
    var tx = d.transaction()
    var made: List[DagFact]
    try:
        made = _rows(d, ar, budget)
    except error:
        raise _abandon_nat(tx, error^)
    var kept: List[DagFact]
    try:
        kept = tx.commit(facts=made).facts().copy()
    except error:
        # A refused commit discards the scope, or leaves it open when the allowance cannot pay for it.
        raise _abandon_nat(tx, error)
    return NatArithmetic(names^, kept^)
