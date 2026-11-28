"""Operation recognition over a proof-DAG session's terms, on the judgment_shell views.

The catalog's tables (`_OpCode`, `_Operation`, `_operation`) are kernel-independent and shared. A term's layer comes
from `dag_view`, never from storage, and an operation's arguments are the view's children. The classification:

- a literal of the profile's literal kind is `LITERAL`;
- a constant without term arguments, or a constant's instance applied to arguments, whose declaration is an operation
  that accepts that many arguments, is that operation;
- anything else (a local, a λ, a let, an application of a non-constant, an unknown declaration, a wrong count) is
  `UNKNOWN`, with its declaration when it has one.
"""
from std.collections import Dict
from termbank import Budget
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Session as _DagSession
from judgment_shell import TermView as DagTermView, core_declarations as dag_core_declarations, view as dag_view

from ._op_codes import _OpCode, _Operation, _operation
from ._dag_classical import _charge


@fieldwise_init
struct _DagRecognized(Copyable):
    """A recognized layer: the operation, its declaration if any, and its arguments when it is an operation."""

    var code: _OpCode
    var declaration: Optional[UInt32]
    """A raw declaration id, valid for the current operation only: a later truncation can reuse it (G6)."""
    var arguments: List[DagExpr]


def _dag_operation_heads(session: _DagSession, operations: Dict[UInt32, String],
                         mut budget: Budget) raises LibError -> Dict[UInt32, _Operation]:
    """The operation table: the profile's operations, declaration to role name, and the core's connectives.

    Args:
        session: The session.
        operations: Each captured operation's declaration and its catalog name (`plus`, `sqrt`, `offcut_log`, …).
        budget: One unit per entry.

    Returns:
        Each declaration's operation. The table is keyed by raw declaration ids: built from declarations below the
        session's snapshot (the profile's prefix, and the core's), it stays valid; one of a declaration the session
        made above it would be reused after a truncation, so the table is built from the prefix only, or the
        generation is checked on lookup.

    Raises:
        LibError: `LIMIT` on exhaustion; `KERNEL` when the core cannot be read.
    """
    var result = Dict[UInt32, _Operation]()
    for entry in operations.items():
        _charge(budget)
        result[entry.key] = _operation(entry.value)
    # The logic core's connectives, by the core's qualified names (K1.4).
    var core = dag_core_declarations(session, budget)
    var names: List[String] = ["core.True", "core.False", "core.not", "core.and", "core.or", "core.imp", "core.eq"]
    var roles: List[String] = ["true", "false", "not", "and", "or", "imp", "eq"]
    for i in range(len(names)):
        _charge(budget)
        var d = core.get(names[i])
        if d:
            result[d.value()] = _operation(roles[i])
    return result^


def _dag_recognize(session: _DagSession, e: DagExpr, heads: Dict[UInt32, _Operation], literal_kind: Optional[UInt32],
                   mut budget: Budget) raises LibError -> _DagRecognized:
    """Classify one layer of a session's term.

    Not read-only: viewing a constant's spine interns its instance `c[τ̄]` (`dag_view`), a charged, atomic session
    operation.

    Args:
        session: The session.
        e: A term of the session.
        heads: The operation table.
        literal_kind: The profile's literal kind, if any.
        budget: One unit, and the view's own charges.

    Returns:
        The operation, its declaration, and its arguments; none for `UNKNOWN` and `LITERAL`.

    Raises:
        LibError: What `dag_view` raises.
    """
    _charge(budget)
    var v = dag_view(session, e, budget)
    var kind = v.kind()
    if kind == DagTermView.LITERAL:
        var lit_kind = v._literal_id()
        if literal_kind and lit_kind == literal_kind.value():
            return _DagRecognized(_OpCode.LITERAL, Optional(lit_kind), List[DagExpr]())
        return _DagRecognized(_OpCode.UNKNOWN, Optional(lit_kind), List[DagExpr]())
    var declaration: Optional[UInt32] = None
    var arguments = List[DagExpr]()
    var primitive = False
    if kind == DagTermView.CONSTANT:
        declaration = v._constant_id()
        primitive = True
    elif kind == DagTermView.APPLY:
        var f = dag_view(session, v.apply()[0], budget)
        if f.kind() == DagTermView.CONSTANT:
            declaration = f._constant_id()
            primitive = True
        elif f.kind() == DagTermView.APPLY:
            # A function that is itself a constant applied to terms: UNKNOWN with that constant's declaration.
            var g = dag_view(session, f.apply()[0], budget)
            if g.kind() == DagTermView.CONSTANT:
                declaration = g._constant_id()
        arguments = v.apply()[1].copy()
    if primitive and declaration:
        var operation = heads.get(declaration.value())
        if operation and operation.value().accepts(len(arguments)):
            return _DagRecognized(operation.value().code, declaration, arguments^)
    return _DagRecognized(_OpCode.UNKNOWN, declaration, List[DagExpr]())
