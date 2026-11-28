"""Proposition and term builders over the bank session.

`Props` and `Terms` build over a `Session` and its `Expr`/`TypeExpr` handles. Every result is an authored expression of the session, built and checked as
the session's own operations build them (atomic, G6, G9); the folds charge the caller's allowance. Integer and
rational literals retain arbitrary precision and use the session's checked literal kinds.
"""
from .errors import _charge as _charge_work

from apn_mojo import Integer, Rational
from judgment_core import LiteralValue
from termbank import Budget

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import (
    _DagState, _OP_APPLY, _OP_NOT, _OP_AND, _OP_OR, _OP_IMP, _OP_IFF, _OP_EQ, _OP_FORALL, _OP_EXISTS, _begin, _rollback,
    _mark,
)
from ._ws_rows import TypeExpr, _node_type, _same
from ._ws_handles import (
    Class, Declaration, Expr, Frame, _run_expr, dag_exists, forall, dag_iff, implies, dag_lambda, _own,
)
from .ws_session import Session


comptime _charge = _charge_work["builder work: ", True]


struct Props(Movable):
    """Proposition builders over a `Session`."""

    var _session: Session
    var _frame: Optional[Frame]

    def __init__(out self, session: Session, frame: Optional[Frame] = None):
        """Bind proposition builders to `session` and an optional frame.

        Args:
            session: Owning session.
            frame: Optional frame for signature-aware constructors.
        """
        self._session = Session(_state=session._state.copy())
        self._frame = frame

    def _admit(self, term: Expr) raises LibError:
        self._session._operand(term)
        if self._frame:
            self._session.require_expression_signature(self._frame.value(), term)

    def _build(self, operation: Int, first: Expr, arguments: List[Expr], label: String,
               variable: Optional[Expr] = None) raises LibError -> Expr:
        self._admit(first)
        var rows = List[Int]()
        for argument in arguments:
            self._admit(argument)
            rows.append(argument._row)
        var binder = -1
        if variable:
            self._admit(variable.value())
            binder = variable.value()._row
        var signature = self._session._site_signature(self._frame.value()) if self._frame else self._session._state[].engine.sig
        return _run_expr(self._session._state, operation, first._row, rows^, label, binder, signature)

    def _truth(self, value: Bool) raises LibError -> Expr:
        if not self._frame:
            return self._session._truth(value)
        var signature = self._session._site_signature(self._frame.value())
        return self._session._truth(value, signature)

    def true_(self) raises LibError -> Expr:
        """Return `True`.

        Returns:
            Truth proposition.

        Raises:
            LibError: On exhaustion.
        """
        return self._truth(True)

    def false_(self) raises LibError -> Expr:
        """Return `False`.

        Returns:
            Falsehood proposition.

        Raises:
            LibError: On exhaustion.
        """
        return self._truth(False)

    def not_(self, a: Expr) raises LibError -> Expr:
        """Build `¬a`.

        Args:
            a: Proposition.

        Returns:
            Negation.

        Raises:
            LibError: `KERNEL` for an ill-typed or stale operand; `WRONG_KERNEL` across sessions; `LIMIT`.
        """
        return self._build(_OP_NOT, a, [], "¬")

    def and_(self, a: Expr, b: Expr) raises LibError -> Expr:
        """Build `a ∧ b`.

        Args:
            a: Left conjunct.
            b: Right conjunct.

        Returns:
            Conjunction.

        Raises:
            LibError: On non-propositions or exhaustion.
        """
        return self._build(_OP_AND, a, [b], "∧")

    def or_(self, a: Expr, b: Expr) raises LibError -> Expr:
        """Build `a ∨ b`.

        Args:
            a: Left disjunct.
            b: Right disjunct.

        Returns:
            Disjunction.

        Raises:
            LibError: On non-propositions or exhaustion.
        """
        return self._build(_OP_OR, a, [b], "∨")

    def imp(self, a: Expr, b: Expr) raises LibError -> Expr:
        """Build `a → b`.

        Args:
            a: Antecedent.
            b: Consequent.

        Returns:
            Implication.

        Raises:
            LibError: On non-propositions or exhaustion.
        """
        return self._build(_OP_IMP, a, [b], "→")

    def iff(self, a: Expr, b: Expr) raises LibError -> Expr:
        """Build `a ↔ b`.

        Args:
            a: Left proposition.
            b: Right proposition.

        Returns:
            Biconditional.

        Raises:
            LibError: On non-propositions or exhaustion.
        """
        return self._build(_OP_IFF, a, [b], "↔")

    def eq(self, a: Expr, b: Expr) raises LibError -> Expr:
        """Build `a = b`.

        Args:
            a: Left expression.
            b: Right expression.

        Returns:
            Equality proposition.

        Raises:
            LibError: On type mismatch or exhaustion.
        """
        return self._build(_OP_EQ, a, [b], "=")

    def forall_(self, x: Expr, body: Expr) raises LibError -> Expr:
        """Build `∀x. body`.

        Args:
            x: Bound variable.
            body: Quantified proposition.

        Returns:
            Universal proposition.

        Raises:
            LibError: On invalid variable, non-proposition body, or exhaustion.
        """
        return self._build(_OP_FORALL, body, [], "∀", x)

    def exists_(self, x: Expr, body: Expr) raises LibError -> Expr:
        """Build `∃x. body`.

        Args:
            x: Bound variable.
            body: Quantified proposition.

        Returns:
            Existential proposition.

        Raises:
            LibError: On invalid variable, non-proposition body, or exhaustion.
        """
        return self._build(_OP_EXISTS, body, [], "∃", x)

    def _proposition(self, t: Expr) raises LibError -> Expr:
        # A fold's part must be a proposition, even a singleton.
        _same(self._session._state, t._state)
        self._admit(t)
        var holds: Bool
        try:
            holds = _is_prop(self._session, t)
        except e:
            raise _kernel_error("typing a fold's part: ", e)
        if not holds:
            raise LibError(LibErrorKind.SHAPE, "a proposition fold requires terms of type Prop")
        return t

    def _fold(self, parts: List[Expr], conjunction: Bool, mut budget: Budget) raises LibError -> Expr:
        _charge(budget)
        if len(parts) == 0:
            return self.true_() if conjunction else self.false_()
        _charge(budget)
        var result = self._proposition(parts[len(parts) - 1])
        for i in range(len(parts) - 2, -1, -1):
            _charge(budget)
            var part = self._proposition(parts[i])
            result = self.and_(part, result) if conjunction else self.or_(part, result)
        return result

    def all_(self, parts: List[Expr], mut budget: Budget) raises LibError -> Expr:
        """Build a right-associated conjunction of `parts` (or `True` if empty).

        Args:
            parts: Conjunct propositions.
            budget: Work allowance.

        Returns:
            Conjunction proposition.

        Raises:
            LibError: `LIMIT` on exhaustion; `SHAPE` for a non-proposition; as `not_`.
        """
        return self._fold(parts, True, budget)

    def any_(self, parts: List[Expr], mut budget: Budget) raises LibError -> Expr:
        """Build a right-associated disjunction of `parts` (or `False` if empty).

        Args:
            parts: Disjunct propositions.
            budget: Work allowance.

        Returns:
            Disjunction proposition.

        Raises:
            LibError: On non-propositions or exhaustion.
        """
        return self._fold(parts, False, budget)


def _is_prop(d: Session, t: Expr) raises LibError -> Bool:
    # Whether an expression's type is Prop, by the engine's typing of its node: an operation of its own (fresh engine
    # allowance, marks), rolled back after, so typing interns nothing that outlives the question (G9).
    var prop = d.prop_type().node()
    var node = t.node()
    ref st = d._state[]
    _begin(st)
    var top = st.ws[][].view().top()
    var marks = _mark(st)
    var ty: UInt32
    try:
        ty = _node_type(st, node)
    except e:
        _rollback(st, marks)
        raise e^
    # Rolled back only when typing added rows: a truncation that drops nothing would still be recorded, and every
    # later handle check walks the truncations.
    if st.ws[][].view().top() != top:
        _rollback(st, marks)
    return ty == prop


struct Terms(Movable):
    """Term builders over a `Session`."""

    var _session: Session

    def __init__(out self, session: Session):
        """Bind term builders to `session`.

        Args:
            session: Owning session.
        """
        self._session = Session(_state=session._state.copy())

    def tvar(self, name: String, sort: List[Class] = List[Class]()) raises LibError -> TypeExpr:
        """Construct a type variable with optional sort constraints.

        Args:
            name: Type variable name.
            sort: Class constraints.

        Returns:
            Checked type variable.

        Raises:
            LibError: On invalid name/classes or exhaustion.
        """
        return self._session.type_var(name, sort)

    def const(self, name: String, type_args: List[TypeExpr] = List[TypeExpr]()) raises LibError -> Expr:
        """Import a constant at optional type arguments.

        Args:
            name: Qualified constant name.
            type_args: Type instantiations.

        Returns:
            Checked constant expression.

        Raises:
            LibError: On missing constant, bad arity, or exhaustion.
        """
        return self._session.import_symbol(name, type_args)

    def app(self, f: Expr, args: List[Expr]) raises LibError -> Expr:
        """Apply `f` to `args` left-associatively.

        Args:
            f: Function expression.
            args: Argument expressions.

        Returns:
            Checked application expression.

        Raises:
            LibError: `KERNEL` for an ill-typed application or a stale handle; `WRONG_KERNEL` across sessions; `LIMIT`.
        """
        _own(self._session._state, f)
        if len(args) == 0:
            return f
        var rows = List[Int]()
        for a in args:
            _own(f._state, a)
            rows.append(a._row)
        return _run_expr(f._state, _OP_APPLY, f._row, rows^, String(), -1)

    def lam(self, x: Expr, body: Expr) raises LibError -> Expr:
        """Build `λx. body`.

        Args:
            x: Bound variable.
            body: Lambda body.

        Returns:
            Checked lambda expression.

        Raises:
            LibError: On invalid variable or exhaustion.
        """
        return dag_lambda(x, body)

    def integer(self, kind: Declaration, n: Integer) raises LibError -> Expr:
        """Build an integer literal of `kind`.

        Args:
            kind: Registered literal kind declaration.
            n: Integer value.

        Returns:
            Checked literal expression.

        Raises:
            LibError: `WRONG_KERNEL` for another session; `KERNEL` for a stale kind; `SHAPE` for a wrong declaration
                or literal form; `LIMIT` on exhaustion. Failure leaves no authored rows.
        """
        _own(self._session._state, kind)
        self._session._state[].fmt_charge(UInt64(n.magnitude_bit_length()) + 1)
        return self._session.literal(kind, LiteralValue(n))

    def integer(self, kind: String, n: Integer) raises LibError -> Expr:
        """Build an integer literal of the named literal kind.

        Args:
            kind: Registered literal kind name.
            n: Integer value.

        Returns:
            Checked literal expression.

        Raises:
            LibError: `NO_MATCH` for an unknown kind; otherwise as the declaration overload.
        """
        return self.integer(self._session.literal_kind_named(kind), n)

    def integer(self, kind: Declaration, n: Int) raises LibError -> Expr:
        """Build an integer literal of `kind` from `Int`.

        Args:
            kind: Registered literal kind declaration.
            n: Integer value.

        Returns:
            Checked literal expression.

        Raises:
            LibError: As the arbitrary-precision overload.
        """
        return self.integer(kind, Integer(n))

    def integer(self, kind: String, n: Int) raises LibError -> Expr:
        """Build an integer literal of the named literal kind from `Int`.

        Args:
            kind: Registered literal kind name.
            n: Integer value.

        Returns:
            Checked literal expression.

        Raises:
            LibError: As the arbitrary-precision overload.
        """
        return self.integer(kind, Integer(n))

    def rational(self, kind: Declaration, q: Rational) raises LibError -> Expr:
        """Build a rational literal of `kind`.

        Args:
            kind: Registered literal kind declaration.
            q: Exact rational value.

        Returns:
            Checked literal expression.

        Raises:
            LibError: As `integer`; an integer-only kind refuses rational values.
        """
        _own(self._session._state, kind)
        self._session._state[].fmt_charge(UInt64(q.numerator().magnitude_bit_length()) +
                                          UInt64(q.denominator().magnitude_bit_length()) + 1)
        return self._session.literal(kind, LiteralValue(q))

    def rational(self, kind: String, q: Rational) raises LibError -> Expr:
        """Build a rational literal of the named literal kind.

        Args:
            kind: Registered literal kind name.
            q: Exact rational value.

        Returns:
            Checked literal expression.

        Raises:
            LibError: `NO_MATCH` for an unknown kind; otherwise as the declaration overload.
        """
        return self.rational(self._session.literal_kind_named(kind), q)

    def rational(self, kind: Declaration, numerator: Int, denominator: Int) raises LibError -> Expr:
        """Build a rational literal `numerator / denominator` of `kind`.

        Args:
            kind: Registered literal kind declaration.
            numerator: Numerator.
            denominator: Nonzero denominator.

        Returns:
            Checked literal expression.

        Raises:
            LibError: `SHAPE` for a zero denominator; otherwise as the exact-rational overload.
        """
        _own(self._session._state, kind)
        if denominator == 0:
            raise LibError(LibErrorKind.SHAPE, "a rational literal requires a nonzero denominator")
        var value: Rational
        try:
            value = Rational(Integer(numerator), Integer(denominator))
        except e:
            raise LibError(LibErrorKind.SHAPE, String("the rational literal: ", e))
        return self.rational(kind, value)

    def rational(self, kind: String, numerator: Int, denominator: Int) raises LibError -> Expr:
        """Build a rational literal `numerator / denominator` of the named literal kind.

        Args:
            kind: Registered literal kind name.
            numerator: Numerator.
            denominator: Nonzero denominator.

        Returns:
            Checked literal expression.

        Raises:
            LibError: `NO_MATCH` for an unknown kind; otherwise as the declaration overload.
        """
        return self.rational(self._session.literal_kind_named(kind), numerator, denominator)
