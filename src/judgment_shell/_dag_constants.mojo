"""Generic and overloaded constant headers over the checked session.

The header owns its rigid type parameters. A completed constant retains its declaration's checked view and formal
symbol, so a later declaration with the same name cannot replace its identity. Instances are built through the
existing exact-head constructor and checked before return; header order is independent of stored scheme order.
"""
from std.collections import Dict
from std.memory import ArcPointer
from termbank.dag import DECL_OVERLOADED_CONSTANT

from .errors import LibError, LibErrorKind
from ._ws_state import _begin, _rollback, _failed
from ._ws_rows import TypeExpr, _atom_row, _decl_kind
from ._ws_terms import _first_tvars
from ._ws_handles import Class, Expr, _own
from .ws_session import Session
from ._dag_interpret_port import _rebuild_constant
from ._dag_proof import _DagProof, dag_theorem
from ._dag_proof_state import _DagProofState
from ._dag_views import TermView, TypeView, dag_type_view, dag_view


@fieldwise_init
struct _DagConstantData(Movable):
    var formal: Expr
    var pinned: TermView
    var name: String
    # For each formal argument in stored order, its position in the exposed header.
    var order: List[Int]
    var overloaded: Bool


struct Constant(ImplicitlyCopyable):
    """A declared constant with an ordered type header and a pinned declaration lifetime."""

    var _data: ArcPointer[_DagConstantData]

    def __init__(out self, var data: ArcPointer[_DagConstantData]):
        """Internal constructor; finish a constant builder.

        Args:
            data: The checked formal symbol, pinned declaration and parameter order.
        """
        self._data = data^

    def symbol(self, type_args: List[TypeExpr] = List[TypeExpr]()) raises LibError -> Expr:
        """Instantiate the original declaration at explicit types in header order.

        Args:
            type_args: One live type per header parameter; rigid variables must share one proof scope.

        Returns:
            The checked constant instance, callable when its type is a function.

        Raises:
            LibError: For a stale declaration, wrong count, foreign or stale types, incompatible rigid scopes,
                a refused instance or exhaustion. Failure leaves no rows.
        """
        # Check the original declaration, even if its id or name has since been reused. The formal node alone
        # cannot substitute for the declaration handle's generation check (G6, LG5).
        _ = self._data[].pinned.constant()[0]
        var formal = self._data[].formal
        formal._check()
        var d = Session(_state=formal._state.copy())
        var marks = d._marks()
        try:
            d.validate_type_arguments(type_args)
            if len(type_args) != len(self._data[].order):
                raise LibError(LibErrorKind.SHAPE, "a constant requires every declared type argument")
            d._state[].fmt_charge(UInt64(len(type_args)) + UInt64(self._data[].name.byte_length()) * 2 + 1)
            var arguments = List[UInt64](capacity=len(type_args))
            for i in self._data[].order:
                arguments.append(UInt64(type_args[i].node()))
            _begin(d._state[])
            var made: Expr
            try:
                made = _rebuild_constant(d, d, formal, arguments)
            except e:
                raise _failed(d._state[], e, String("instantiating the constant: ", e))
            var row = _atom_row(d._state[], made.node(), self._data[].name.copy())
            return Expr(d._state, d._state[].epoch, row)
        except e:
            _rollback(d._state[], marks)
            raise e^

    def is_overloaded(self) -> Bool:
        """Report whether the declaration admits checked instance definitions.

        Returns:
            True for an overloaded constant, False for an ordinary generic constant.
        """
        return self._data[].overloaded


def dag_constant_from_formal(d: Session, formal: Expr, header: List[TypeExpr]) raises LibError -> Constant:
    """Adapt a known formal constant to ordered explicit instantiation without declaring anything.

    Args:
        d: The owning session.
        formal: A checked constant whose type arguments are distinct type variables, at its exact declaration part.
        header: Ordered type variables from the producer. Variables absent from this constant are filtered out;
            remaining formal variables follow in stored order.

    Returns:
        A pinned Constant with checked overload metadata. Its display comes from the supplied occurrence;
        instantiation uses that occurrence's exact head, never a later lookup by name.

    Notes:
        This adapter prepays its vectors, maps, comparisons and display-label copy. Its shared `dag_view` and
        `dag_type_view` calls still require the separate type-variable-name byte-charge fix in `_dag_views`;
        the slot allowance alone does not bound those shared name copies.

    Raises:
        LibError: For foreign/stale handles, a nonconstant, nonvariable or repeated parameters, incompatible
            rigid scopes, or exhaustion. Refusal leaves no bank rows or live metadata bindings.
    """
    _own(d._state, formal)
    var marks = d._marks()
    try:
        d.validate_type_arguments(header)
        var allowance_owner = d._state.copy()
        var pinned = dag_view(d, formal, allowance_owner[].budget)
        ref stored = pinned.constant()[1]
        d.validate_type_arguments(stored)
        # The variable/order vectors and stored-node set use three slots per formal; the header set uses one.
        d._state[].fmt_charge(UInt64(len(stored)) * 3 + UInt64(len(header)) + 1)
        var variables = List[UInt32](capacity=len(stored))
        var order = List[Int](capacity=len(stored))
        var seen = Dict[UInt32, Bool]()
        for parameter in stored:
            var inspected = dag_type_view(d, parameter, allowance_owner[].budget)
            if inspected.kind() != TypeView.VARIABLE:
                raise LibError(LibErrorKind.SHAPE, "a formal constant requires distinct type-variable arguments")
            var node = parameter.node()
            if node in seen:
                raise LibError(LibErrorKind.SHAPE, "a formal constant repeats a type parameter")
            seen[node] = True
            variables.append(node)
            order.append(-1)
        var header_seen = Dict[UInt32, Bool]()
        var position = 0
        for parameter in header:
            var inspected = dag_type_view(d, parameter, allowance_owner[].budget)
            if inspected.kind() != TypeView.VARIABLE:
                raise LibError(LibErrorKind.SHAPE, "a constant header requires type variables")
            var node = parameter.node()
            if node in header_seen:
                raise LibError(LibErrorKind.SHAPE, "a constant header repeats a type parameter")
            header_seen[node] = True
            for i in range(len(variables)):
                d._state[].fmt_charge(1)
                if variables[i] == node:
                    order[i] = position
                    position += 1
                    break
        for i in range(len(order)):
            if order[i] < 0:
                order[i] = position
                position += 1
        d._state[].fmt_charge(1)
        var declaration = pinned._constant_id()
        var overloaded: Bool
        try:
            overloaded = _decl_kind(d._state[], declaration) == DECL_OVERLOADED_CONSTANT
        except e:
            raise _failed(d._state[], e, String("reading the constant's declaration kind: ", e))
        # Pay the known occurrence label before formatting copies it; formatting charges its rendered output.
        d._state[].fmt_charge(UInt64(d._state[].syntax[formal._row].label.byte_length()))
        var name = formal.format()
        d._state[].fmt_charge(1)
        # Transfer the formatted name and owned vectors; no additional variable-length copy here.
        return Constant(ArcPointer(_DagConstantData(formal, pinned^, name^, order^, overloaded)))
    except e:
        _rollback(d._state[], marks)
        raise e^


def _constant_parameters(header: ArcPointer[_DagProofState], variables: List[UInt32]) raises LibError -> List[Int]:
    # Require exact coverage, not merely equal counts: an ordinary session type variable cannot stand in for an
    # unused header parameter. Every comparison and copied index is charged before allocation/publication.
    if len(variables) != len(header[].params):
        raise LibError(LibErrorKind.SHAPE, "every type parameter of a constant must occur in its type")
    header[]._charge(UInt64(len(variables)) + 1)
    var order = List[Int](capacity=len(variables))
    for variable in variables:
        var found = -1
        for i in range(len(header[].params)):
            header[]._charge()
            if header[].params[i].node() == variable:
                found = i
                break
        if found < 0:
            raise LibError(LibErrorKind.SHAPE, "constant type contains an undeclared parameter")
        order.append(found)
    return order^


struct ConstantBuilder(Movable):
    """A type-only header for a generic or overloaded constant; every parameter must occur in its type."""

    var _header: _DagProof
    var _overloaded: Bool

    def __init__(out self, var header: _DagProof, overloaded: Bool):
        """Internal constructor; use `dag_constant`.

        Args:
            header: The existing proof header that owns the type parameters.
            overloaded: Whether the declaration admits instance definitions.
        """
        self._header = header^
        self._overloaded = overloaded

    def type_var(mut self, name: String, sort: List[Class] = List[Class]()) raises LibError -> TypeExpr:
        """Declare a type parameter in header order.

        Args:
            name: A fresh header name.
            sort: Explicit class constraints; empty by default.

        Returns:
            This header's rigid type parameter.

        Raises:
            LibError: For an invalid name, a finished or stale header, foreign classes or exhaustion.
        """
        return self._header.type_var(name, sort)

    def finish(mut self, kind: TypeExpr) raises LibError -> Constant:
        """Declare a constant whose type uses exactly this header's type parameters.

        Args:
            kind: A live session type using every header parameter and no other type variables.

        Returns:
            The pinned constant; `symbol` takes its instances in header order.

        Raises:
            LibError: For an unused or foreign parameter, invalid ownership/lifetime, duplicate name, finished
                header, refused declaration or exhaustion. Failure leaves the header open and declares nothing.
        """
        var header = self._header._state.copy()
        var d = header[]._session()
        var marks = d._marks()
        try:
            header[]._header()
            _own(header[].session, kind)
            var node = kind.node()
            header[]._rigid_scope(node)
            var variables: List[UInt32]
            try:
                variables = _first_tvars(d._state[], node)
            except e:
                raise _failed(d._state[], e, String("reading the constant's type parameters: ", e))
            _ = _constant_parameters(header, variables)
            var formal = d.symbol(header[].name, kind, overloaded=self._overloaded)
            # A separate pointer origin still debits the session's original allowance.
            var allowance_owner = d._state.copy()
            var pinned = dag_view(d, formal, allowance_owner[].budget)
            ref stored = pinned.constant()[1]
            header[]._charge(UInt64(len(stored)) + UInt64(header[].name.byte_length()) + 1)
            var scheme = List[UInt32](capacity=len(stored))
            for parameter in stored:
                scheme.append(parameter.node())
            var order = _constant_parameters(header, scheme)
            var result = Constant(ArcPointer(_DagConstantData(formal, pinned^, header[].name.copy(), order^,
                                                                self._overloaded)))
            header[].finished = True
            return result
        except e:
            _rollback(d._state[], marks)
            raise e^


def dag_constant(d: Session, name: String, *, overloaded: Bool = False) raises LibError -> ConstantBuilder:
    """Start the private counterpart of `Session.symbol(name)` or `Session.overloaded(name)`.

    Args:
        d: The owning session.
        name: A fresh declaration name, also reserved within the header.
        overloaded: Whether to admit checked instance definitions.

    Returns:
        A builder accepting only type parameters before `finish(kind)`.

    Raises:
        LibError: For an invalid or used name, an invalid session or exhaustion.
    """
    var marks = d._marks()
    try:
        var header = dag_theorem(d, name)
        header._state[]._name(name)
        header._state[]._charge(UInt64(name.byte_length()) + 1)
        header._state[].names[name] = True
        return ConstantBuilder(header^, overloaded)
    except e:
        _rollback(d._state[], marks)
        raise e^
