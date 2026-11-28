"""Law bundle records and session-building schema callbacks over the bank session.

`LawBundle`, `TypePattern`, `StatementPattern` and `BundleSchema` (exported) work over a `Session`. The bundle
captures the session's exact construction-time theory. A constant slot holds the constant itself at its type
arguments (`import_symbol`), not a declaration and separate type arguments; a statement law slot holds a fact (an
axiom or a theorem) and an ACU law slot the ACU operator declaration, in its own list. Every handle is valid while
its row is (G6).
"""
from .errors import _charge as _charge_work

from std.memory import ArcPointer
from termbank import Budget

from .errors import LibError, LibErrorKind
from .ws_session import Session
from ._dag_theory import DagTheory
from ._ws_state import _DagState
from ._ws_rows import TypeExpr, _same
from ._ws_handles import Declaration, Expr, Fact
from .ws_session import Session


comptime _charge = _charge_work["law bundle work: ", True]


def _name_cost(a: String, b: String) -> UInt64:
    return 1 + UInt64(a.byte_length()) + UInt64(b.byte_length())


struct LawBundle(Copyable):
    """Name a session's concrete constants and laws, as `LawBundle`.

    The carrier is inferred from the zero constant's type by the standard
    schemas. Type arguments on statement laws support class-theorem
    instantiation; they are `use`'s, in its order.
    """

    var schema: String
    """The schema name this bundle proposes to fill."""
    var constants: List[Tuple[String, Expr]]
    """Named constant slots, each a constant at its type arguments."""
    var laws: List[Tuple[String, Fact]]
    """Named statement law slots and their facts."""
    var acu_laws: List[Tuple[String, Declaration]]
    """Named ACU law slots and their ACU operator declarations."""
    var law_type_args: List[Tuple[String, List[TypeExpr]]]
    """Optional type instantiations keyed by statement law slot; absent means no arguments."""
    var _theory: DagTheory
    var _state: ArcPointer[_DagState]

    def __init__(out self, d: Session, var schema: String, var constants: List[Tuple[String, Expr]],
                 var laws: List[Tuple[String, Fact]],
                 var acu_laws: List[Tuple[String, Declaration]] = List[Tuple[String, Declaration]](),
                 var law_type_args: List[Tuple[String, List[TypeExpr]]] = List[Tuple[String, List[TypeExpr]]]()):
        """Retain a proposed bundle for explicit validation.

        Args:
            d: The owning session.
            schema: The schema name, consumed by construction.
            constants: Named constant instances, consumed by construction.
            laws: Named statement law facts, consumed by construction.
            acu_laws: Named ACU operator declarations, consumed by construction.
            law_type_args: Type arguments for polymorphic law slots, consumed.
        """
        self._theory = DagTheory(d)
        self._state = d._state.copy()
        self.schema = schema^
        self.constants = constants^
        self.laws = laws^
        self.acu_laws = acu_laws^
        self.law_type_args = law_type_args^

    def _constant_index(self, name: String, mut budget: Budget) raises LibError -> Optional[Int]:
        var result: Optional[Int] = None
        for i in range(len(self.constants)):
            _charge(budget, _name_cost(name, self.constants[i][0]))
            if name == self.constants[i][0]:
                if result:
                    raise LibError(LibErrorKind.FORMAT, String("Duplicate constant slot: ", name))
                result = i
        return result

    def constant(self, d: Session, name: String, mut budget: Budget) raises LibError -> Expr:
        """A named constant instance, checked against the owning `Session`.

        Args:
            d: The owning session.
            name: The constant slot to read.
            budget: Shared allowance for names.

        Returns:
            The slot's constant.

        Raises:
            LibError: `FORMAT` for a missing or duplicate slot; `WRONG_KERNEL` for another session's bundle or slot;
                `KERNEL` for a stale handle; `LIMIT`.
        """
        _same(self._state, d._state)
        var found = self._constant_index(name, budget)
        if not found:
            raise LibError(LibErrorKind.FORMAT, String("Missing constant slot: ", name))
        var e = self.constants[found.value()][1]
        _same(e._state, d._state)
        _ = e.node()
        return e


comptime TypePatternBuilder = def(Session, LawBundle, mut Budget) raises LibError thin -> TypeExpr
"""Build a constant slot's expected type from the bundle's concrete instances."""
comptime StatementPatternBuilder = def(Session, LawBundle, mut Budget) raises LibError thin -> Expr
"""Build a law slot's full expected closed proposition in the session."""


struct TypePattern(Copyable):
    """Describe a constant's expected type and whether the slot is optional, as `TypePattern`."""

    var build: TypePatternBuilder
    """The budgeted session-building callback."""
    var optional: Bool
    """Whether omitting this constant slot is valid."""

    def __init__(out self, build: TypePatternBuilder, optional: Bool = False):
        """Create a type pattern callback.

        Args:
            build: A callback returning the exact type expected.
            optional: Whether the schema permits this slot to be absent.
        """
        self.build = build
        self.optional = optional


struct StatementPattern(Copyable):
    """Describe an exact law proposition or an ACU declaration for a constant, as `StatementPattern`."""

    var build: Optional[StatementPatternBuilder]
    """The proposition builder; absent only for an ACU declaration slot."""
    var requires_domain: Bool
    """Whether the law is required only when a domain slot is present."""
    var acu_operator: String
    """The constant slot whose ACU declaration fills this law slot."""
    var acu_unit: String
    """The constant slot supplying that ACU declaration's required unit."""

    def __init__(out self, build: Optional[StatementPatternBuilder], requires_domain: Bool = False,
                 var acu_operator: String = "", var acu_unit: String = ""):
        """Create a statement callback or an ACU record pattern.

        Args:
            build: A full-statement builder, or None for an ACU record.
            requires_domain: Whether this law is omitted without a domain.
            acu_operator: The operator slot for an ACU record pattern.
            acu_unit: The unit slot for an ACU record pattern.
        """
        self.build = build
        self.requires_domain = requires_domain
        self.acu_operator = acu_operator^
        self.acu_unit = acu_unit^


struct BundleSchema(Copyable):
    """Specify constant types and exact law statements independently of a session, as `BundleSchema`."""

    var name: String
    """The stable schema name."""
    var constants: List[Tuple[String, TypePattern]]
    """Named required or optional constant type patterns."""
    var laws: List[Tuple[String, StatementPattern]]
    """Named statement or ACU declaration patterns."""

    def __init__(out self, var name: String, var constants: List[Tuple[String, TypePattern]],
                 var laws: List[Tuple[String, StatementPattern]]):
        """Create a schema from budgeted session-building patterns.

        Args:
            name: The schema name, consumed by construction.
            constants: Constant slots and expected types, consumed.
            laws: Law slots and expected statements, consumed.
        """
        self.name = name^
        self.constants = constants^
        self.laws = laws^
