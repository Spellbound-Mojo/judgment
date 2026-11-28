"""Definition and axiom headers over the checked session.

Header parameters are fixed locals; completion closes every term parameter and retains the complete ordered type
header. The body is checked against the captured authored scope before canonical erasure can hide an operand.
Declaration publication remains the session's checked operation.
"""
from std.memory import ArcPointer

from .errors import LibError, LibErrorKind
from ._ws_state import _rollback
from ._ws_rows import TypeExpr
from ._ws_handles import Class, Definition, Expr, Fact, forall, dag_lambda, _own
from .ws_session import Session
from ._dag_proof import _DagProof
from ._dag_proof_state import _DagProofState, _in_scope, _term_type


def _builder_header(d: Session, name: String, axiom: Bool) raises LibError -> _DagProof:
    d._state[].fmt_charge(UInt64(name.byte_length()) + 3)
    if name.byte_length() == 0 or name == "Prop" or name in d._state[].tables.names:
        raise LibError(LibErrorKind.SHAPE, "declaration name is empty, reserved, or already registered")
    var marks = d._marks()
    try:
        var frame = d.root()
        var header = ArcPointer(_DagProofState(d._state, frame, None, name, False))
        if axiom:
            header[]._name(name)
        elif header[]._declared(name):
            raise LibError(LibErrorKind.SHAPE, "definition name is already declared")
        header[]._charge(UInt64(name.byte_length()) + 1)
        header[].names[name] = True
        return _DagProof(header^, 0, True)
    except e:
        _rollback(d._state[], marks)
        raise e^


def _builder_body(header: ArcPointer[_DagProofState], body: Expr) raises LibError:
    # The shared guards visit retained authored operands/types and every free local, including opaque compound
    # atoms. Their memoized, charged walks preserve lexical binding and direct library LIMIT failures.
    header[]._header()
    _own(header[].session, body)
    var frame = header[].goals[0].frame
    header[]._visible(frame, body)
    _in_scope(header[].session, frame, body)


def _builder_close(header: ArcPointer[_DagProofState], body: Expr, axiom: Bool) raises LibError -> Expr:
    var closed = body
    for offset in range(len(header[].header)):
        header[]._charge()
        var index = header[].header[len(header[].header) - offset - 1]
        if not header[].entries[index].fixed:
            raise LibError(LibErrorKind.SHAPE, "a declaration header cannot assume a premise")
        var variable = header[].entries[index].expr
        closed = forall(variable, closed) if axiom else dag_lambda(variable, closed)
    return closed


struct DefinitionBuilder(Movable):
    """A captured parameter header for a definition with inferred type and a checked defining equation."""

    var _header: _DagProof
    var _transparent: Bool

    def __init__(out self, var header: _DagProof, transparent: Bool):
        """Internal constructor; use `dag_definition`.

        Args:
            header: The captured proof header.
            transparent: Whether explicit conversion may unfold the declaration.
        """
        self._header = header^
        self._transparent = transparent

    def type_var(mut self, name: String, sort: List[Class] = List[Class]()) raises LibError -> TypeExpr:
        """Declare a rigid type parameter, including one the definition will not use.

        Args:
            name: A fresh header name.
            sort: Explicit class constraints.

        Returns:
            The parameter in its declared header position.

        Raises:
            LibError: For invalid name, owner, lifetime, completed header or exhausted work.
        """
        return self._header.type_var(name, sort)

    def var(mut self, name: String, kind: TypeExpr) raises LibError -> Expr:
        """Declare a term parameter that completion lambda-abstracts even when unused.

        Args:
            name: A fresh header name.
            kind: A type in this header's scope.

        Returns:
            The fixed parameter.

        Raises:
            LibError: For invalid name, type, scope, lifetime, completed header or exhaustion.
        """
        return self._header.var(name, kind)

    def vars(mut self, names: String, kind: TypeExpr) raises LibError -> List[Expr]:
        """Declare a batch of term parameters atomically.

        Args:
            names: Nonempty whitespace-separated unique names.
            kind: Their common type in this header's scope.

        Returns:
            The parameters in input order.

        Raises:
            LibError: For invalid names, type, scope, lifetime, completed header or exhaustion.
        """
        return self._header.vars(names, kind)

    def prop(mut self, name: String) raises LibError -> Expr:
        """Declare a proposition parameter.

        Args:
            name: A fresh header name.

        Returns:
            The fixed proposition parameter.

        Raises:
            LibError: For invalid name, completed or stale header, or exhaustion.
        """
        return self._header.prop(name)

    def props(mut self, names: String) raises LibError -> List[Expr]:
        """Declare proposition parameters atomically.

        Args:
            names: Nonempty whitespace-separated unique names.

        Returns:
            The parameters in input order.

        Raises:
            LibError: For invalid names, completed or stale header, or exhaustion.
        """
        return self._header.props(names)

    def finish(mut self, body: Expr) raises LibError -> Definition:
        """Close the header and publish the checked definition; failed completion remains retryable.

        Args:
            body: An expression in the captured authored scope.

        Returns:
            The original declaration's symbol and checked equation, retaining ordered unused type parameters.

        Raises:
            LibError: For invalid body, scope, lifetime, a used name, hidden body type parameters or exhaustion.
        """
        var header = self._header._state.copy()
        var d = header[]._session()
        var marks = d._marks()
        try:
            _builder_body(header, body)
            var closed = _builder_close(header, body, False)
            header[]._charge(UInt64(len(header[].params)) + 1)
            var parameters = header[].params.copy()
            var result = d.define(header[].name, closed, self._transparent, header_params=Optional(parameters^))
            header[].finished = True
            return result
        except e:
            _rollback(d._state[], marks)
            raise e^


struct AxiomBuilder(Movable):
    """A captured parameter header for an explicit axiom, distinct from a derivation or admission."""

    var _header: _DagProof

    def __init__(out self, var header: _DagProof):
        """Internal constructor; use `dag_axiom`.

        Args:
            header: The captured proof header.
        """
        self._header = header^

    def type_var(mut self, name: String, sort: List[Class] = List[Class]()) raises LibError -> TypeExpr:
        """Declare a rigid type parameter, including an unused one.

        Args:
            name: A fresh header name.
            sort: Explicit class constraints.

        Returns:
            The parameter in its declared header position.

        Raises:
            LibError: For invalid name, owner, lifetime, completed header or exhausted work.
        """
        return self._header.type_var(name, sort)

    def var(mut self, name: String, kind: TypeExpr) raises LibError -> Expr:
        """Declare a term parameter that completion universally quantifies even when unused.

        Args:
            name: A fresh header name.
            kind: A type in this header's scope.

        Returns:
            The fixed parameter.

        Raises:
            LibError: For invalid name, type, scope, lifetime, completed header or exhaustion.
        """
        return self._header.var(name, kind)

    def vars(mut self, names: String, kind: TypeExpr) raises LibError -> List[Expr]:
        """Declare a batch of term parameters atomically.

        Args:
            names: Nonempty whitespace-separated unique names.
            kind: Their common type in this header's scope.

        Returns:
            The parameters in input order.

        Raises:
            LibError: For invalid names, type, scope, lifetime, completed header or exhaustion.
        """
        return self._header.vars(names, kind)

    def prop(mut self, name: String) raises LibError -> Expr:
        """Declare a proposition parameter.

        Args:
            name: A fresh header name.

        Returns:
            The fixed proposition parameter.

        Raises:
            LibError: For invalid name, completed or stale header, or exhaustion.
        """
        return self._header.prop(name)

    def props(mut self, names: String) raises LibError -> List[Expr]:
        """Declare proposition parameters atomically.

        Args:
            names: Nonempty whitespace-separated unique names.

        Returns:
            The parameters in input order.

        Raises:
            LibError: For invalid names, completed or stale header, or exhaustion.
        """
        return self._header.props(names)

    def finish(mut self, proposition: Expr) raises LibError -> Fact:
        """Close the header and declare an explicit axiom; failed completion remains retryable.

        Args:
            proposition: A proposition in the captured authored scope.

        Returns:
            Checked evidence of the declared assumption with its full ordered type header.

        Raises:
            LibError: For invalid proposition, scope, lifetime, a used name, completed header or exhaustion.
        """
        var header = self._header._state.copy()
        var d = header[]._session()
        var marks = d._marks()
        try:
            _builder_body(header, proposition)
            var prop = d._state[].ws[][].verified_view().core().prop
            if _term_type(header[].session, d._state[].syntax[proposition._row].node) != prop:
                raise LibError(LibErrorKind.SHAPE, "an axiom body must be a proposition")
            var closed = _builder_close(header, proposition, True)
            header[]._charge(UInt64(len(header[].params)) + 1)
            var parameters = header[].params.copy()
            var result = d.axiom(header[].name, closed, header_params=Optional(parameters^))
            header[].finished = True
            return result
        except e:
            _rollback(d._state[], marks)
            raise e^


def dag_definition(d: Session, name: String, transparent: Bool = True) raises LibError -> DefinitionBuilder:
    """Start the private counterpart of `Session.definition` without publishing a declaration.

    Args:
        d: The owning session.
        name: A fresh declaration name.
        transparent: Whether explicit conversion may unfold the completed definition.

    Returns:
        A header accepting type and term parameters before finish.

    Raises:
        LibError: For an invalid name, invalid session or exhausted work.
    """
    return DefinitionBuilder(_builder_header(d, name, False), transparent)


def dag_axiom(d: Session, name: String) raises LibError -> AxiomBuilder:
    """Start the private counterpart of `Session.axiom(name)` without admitting a statement yet.

    Args:
        d: The owning session.
        name: A fresh axiom name.

    Returns:
        A header accepting type and term parameters before finish.

    Raises:
        LibError: For an invalid name, invalid session or exhausted work.
    """
    return AxiomBuilder(_builder_header(d, name, True))
