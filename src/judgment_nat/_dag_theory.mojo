"""Build the natural numbers in a proof-DAG session and name their rows.

`build_nat` declares the 36 rows in one session transaction: it commits them together, retaining each row's fact,
or discards every one of them on any failure (G9). The resulting snapshot retains the proof for each row.
"""
from std.collections import Dict
from judgment_shell import LibErrorKind
from judgment_shell import Fact as DagFact, Session as _DagSession
from judgment_shell import declarations as dag_declarations
from termbank import Budget
from termbank.dag import DECL_SPECIFICATION
from .errors import NatError, NatErrorKind
from ._dag_syntax import _abandon_nat
from ._rows import _ROWS
from ._dag_build import _DagBuild, _DagRow
from ._dag_graph import _graph_rows
from ._dag_inputs import ClassicalInputs
from ._dag_least import _least_rows
from ._dag_nat import _type_rows
from ._dag_rec import _rec_rows
from ._dag_recursor import _recursor_rows
from ._rows import _spend
from ._rows import NatName, _row_names


struct NatTheory(Movable):
    """The natural-number declarations in a session, in order, and the classical principles they use."""

    var rows: List[_DagRow]
    """Each row's name (the specification's by its first constant) and the fact it is used by."""
    var inputs: ClassicalInputs
    """The classical principles the rows use."""

    def __init__(out self, var rows: List[_DagRow], inputs: ClassicalInputs):
        """Construct a natural-number theory handle from its checked rows and classical inputs.

        Args:
            rows: Checked declaration rows in `NatName` order.
            inputs: Recognized classical principles used by the construction.
        """
        self.rows = rows^
        self.inputs = inputs

    def get(self, name: NatName) raises NatError -> _DagRow:
        """One row, as `NatTheory.get`.

        Raises:
            NatError: `SHAPE` for a row outside the list.
        """
        if name.row < 0 or name.row >= len(self.rows):
            raise NatError(NatErrorKind.SHAPE, String("no row ", name.row + 1))
        return self.rows[name.row]


def _owned(d: _DagSession, facts: List[DagFact]) raises NatError:
    """`WRONG_KERNEL` unless every fact is the session's: each is cited in a transaction then discarded, so the
    check leaves no row. `cite` checks the handle's session before anything else, so any other refusal (a generic
    fact cited without types, a statement it cannot author) still shows the fact is the session's."""
    var tx = d.transaction()
    var failure = Optional[NatError]()
    for fact in facts:
        try:
            _ = d.cite(fact)
        except e:
            if e.kind == LibErrorKind.WRONG_KERNEL:
                failure = NatError(NatErrorKind.WRONG_KERNEL, "a fact belongs to another session")
                break
            if e.kind == LibErrorKind.LIMIT:
                failure = NatError(e)
                break
    if failure:
        raise _abandon_nat(tx, failure.take())
    tx.discard()


def _input_facts(inputs: ClassicalInputs) -> List[DagFact]:
    return [inputs.choice, inputs.funext, inputs.infinity]


def _dag_owned_inputs(d: _DagSession, inputs: ClassicalInputs) raises NatError:
    """The classical principles' facts are the session's (`WRONG_KERNEL` otherwise), as `_owned` checks a kernel's."""
    _owned(d, _input_facts(inputs))


def _dag_validated(d: _DagSession, nat: NatTheory) raises NatError:
    """Check that a `NatTheory` lists this session's natural-number declarations, in order:
    `WRONG_KERNEL` for a fact or an input of another session, `KERNEL` for a stale one, and `SHAPE` for another count,
    a row whose fact is not the declaration its name lists, or a row 17 that is not a specification (it is unnamed;
    the row goes by its first constant)."""
    var names = _row_names()
    if len(nat.rows) != len(names):
        raise NatError(NatErrorKind.SHAPE, "the natural numbers must list the 36 rows of NR1.3")
    for i in range(len(names)):
        if names[i].byte_length() > 0 and nat.rows[i].name != names[i]:
            raise NatError(NatErrorKind.SHAPE, String("row ", i + 1, " is not ", names[i]))
        if not nat.rows[i].fact:
            raise NatError(NatErrorKind.SHAPE, String("row ", i + 1, " has no fact"))
    var facts = _input_facts(nat.inputs)
    for row in nat.rows:
        facts.append(row.fact.value())
        if row.other:
            facts.append(row.other.value())
    _owned(d, facts)
    # Stale handles: reading a declaration checks the handle (G6).
    var decls = List[UInt32]()
    for fact in facts:
        decls.append(fact.declaration())
    # Each row is the declaration its name lists in the session; row 17 is a specification.
    var budget = Budget(UInt64.MAX)
    var by_name = Dict[String, UInt32]()
    var kinds = Dict[Int, UInt8]()
    for info in dag_declarations(d, budget):
        if info.name.byte_length() > 0:
            by_name[info.name] = info.decl
        kinds[Int(info.decl)] = info.kind
    var at = len(_input_facts(nat.inputs))
    for i in range(len(names)):
        var decl = decls[at]
        at += 2 if nat.rows[i].other else 1
        if names[i].byte_length() == 0:
            var kind = kinds.get(Int(decl))
            if not kind or kind.value() != DECL_SPECIFICATION:
                raise NatError(NatErrorKind.SHAPE, String("row ", i + 1, " must be the representatives' specification"))
            continue
        var found = by_name.get(names[i])
        if not found or found.value() != decl:
            raise NatError(NatErrorKind.SHAPE, String("row ", i + 1, " is not ", names[i], " of the session"))


def _rows(d: _DagSession, inputs: ClassicalInputs, mut budget: Budget) raises NatError -> List[_DagRow]:
    # Every row, in the current transaction; the caller owns it.
    var b = _DagBuild(d, inputs)
    _least_rows(d, b, budget)
    _graph_rows(d, b, budget)
    _recursor_rows(d, b, budget)
    _type_rows(d, b, budget)
    _rec_rows(d, b, budget)
    if len(b.rows) != _ROWS:
        raise NatError(NatErrorKind.KERNEL, "the declaration list is incomplete")
    return b.rows.copy()


def build_nat(d: _DagSession, inputs: ClassicalInputs, mut budget: Budget) raises NatError -> NatTheory:
    """Extend a classical session with the natural numbers, as `build_nat`.

    Args:
        d: A session holding `inputs`.
        inputs: The classical principles, from `_dag_recognize`.
        budget: The caller's allowance, charged once for the call and once per declaration.

    Returns:
        The 36 rows, their facts retained in the session.

    Raises:
        NatError: `WRONG_KERNEL` for inputs of another session; `LIMIT` on exhaustion; `KERNEL` or `LIBRARY` for a
            refusal. On any failure no row of the call survives.
    """
    _dag_owned_inputs(d, inputs)
    _spend(budget)
    var tx = d.transaction()
    var made: List[_DagRow]
    try:
        made = _rows(d, inputs, budget)
    except error:
        raise _abandon_nat(tx, error^)
    # Retain each row's facts: every other handle made inside the transaction goes stale with it.
    var facts = List[DagFact]()
    for row in made:
        if row.fact:
            facts.append(row.fact.value())
        if row.other:
            facts.append(row.other.value())
    var kept: List[DagFact]
    try:
        kept = tx.commit(facts=facts).facts().copy()
    except error:
        # A refused commit discards the scope, or leaves it open when the allowance cannot pay for it.
        raise _abandon_nat(tx, error)
    var rows = List[_DagRow]()
    var at = 0
    for row in made:
        var fact = Optional[DagFact]()
        var other = Optional[DagFact]()
        if row.fact:
            fact = kept[at]
            at += 1
        if row.other:
            other = kept[at]
            at += 1
        rows.append(_DagRow(row.name, fact, other))
    return NatTheory(rows^, inputs)
