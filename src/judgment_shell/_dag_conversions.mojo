"""Equality conversions with constructive guards, bounded repetition, and binders over the bank session.

`Then`, `OrElse`, `Try`, `Repeat`, `UnderHead`, `UnderBinder` and `RewriteWith` (exported) are conversion
combinators over a `Session`, its frames, expressions and steps.

- `RewriteWith` snapshots a record of a `TheoremStore` into a one-record store of its own (the source step's
  exported claim guards copied into its claim table). There is no theory or head-index argument: the session has one
  signature. The fact's type arguments are its statement's type variables in first-occurrence order (`use`'s
  order), each at its matched type or at itself when unmatched; none when the match assigns no type.
- `UnderBinder` re-instantiates the body's guarded equality under the closed guard by ∀-introduction over the opened
  variable and ∀-elimination at a variable fixed under the guard's assumption. Both universals are restated first
  over closed λ-terms applied to the variable, since the opened body is an opaque expression an authored
  instantiation does not reach.
- `UnderHead` reads an application through `dag_view`. The session's ACU operators are binary constants whose spines
  the view reads flattened; a spine longer than the operator's arity is rebuilt, and its congruence proved, as the
  right fold of binary applications, which the kernel flattens back.
"""
from std.collections import Dict
from termbank import Budget

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _fact_key
from ._ws_rows import TypeExpr, _same
from ._ws_terms import _first_tvars
from ._ws_handles import Expr, Fact, Frame, Step, forall, implies, dag_lambda
from .ws_session import Session
from ._dag_builders import Props
from ._dag_claims import ClaimTable
from ._dag_conversion_core import (
    Conversion, Converted, _charge, _equation, _identity, _input, _normalized, _then, _validate,
)
from ._dag_derived import _fresh_fix, fresh_name, move_to, _type_of
from ._dag_equalities import Equality, _apply, expr_type_unchecked, abstract_equality, apply_equalities
from ._dag_guards import Guard, _dag_from_term, _parts, meaning
from ._dag_matching import Match, Pattern, _type_handle, match_terms
from ._dag_store import TheoremStore, _authored, _side
from ._dag_views import TermView, TypeView, open_binder_at, dag_type_view, view_at
from ._theorem_ids import TheoremId


@fieldwise_init
struct Then[A: Conversion, B: Conversion](Conversion):
    """Compose two conversions, requiring both to apply and conjoining guards, as `Then`.

    Parameters:
        A: The first conversion's type.
        B: The second conversion's type.
    """

    var first: Self.A
    """The conversion applied to the input."""
    var second: Self.B
    """The conversion applied to the first result."""

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        """Apply both components and compose their validated equality proofs.

        Args:
            d: The owning session.
            frame: The result frame.
            t: The input term.
            budget: Shared component and proof allowance.

        Returns:
            A guarded composed equality, or None if either component declines.

        Raises:
            LibError: Invalid component results or propagated component refusals.
        """
        _input(d, frame, t, budget)
        var first = self.first.convert(d, frame, t, budget)
        if not first:
            return None
        var a = first.take()
        _validate(d, frame, t, a, budget)
        var second = self.second.convert(d, frame, a.output, budget)
        if not second:
            return None
        var b = second.take()
        _validate(d, frame, a.output, b, budget)
        return Optional(_then(d, frame, t, a, b, budget))


@fieldwise_init
struct OrElse[A: Conversion, B: Conversion](Conversion):
    """Try the second conversion only when the first returns None, as `OrElse`.

    Parameters:
        A: The preferred conversion's type.
        B: The fallback conversion's type.
    """

    var first: Self.A
    """The preferred conversion."""
    var second: Self.B
    """The fallback used only for inapplicability, never for an error."""

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        """Return the first applicable, validated conversion result.

        Args:
            d: The owning session.
            frame: The result frame.
            t: The input term.
            budget: Shared component and validation allowance.

        Returns:
            A component result, or None if both decline.

        Raises:
            LibError: Invalid component results or propagated component refusals.
        """
        _input(d, frame, t, budget)
        var result = self.first.convert(d, frame, t, budget)
        if not result:
            result = self.second.convert(d, frame, t, budget)
        if not result:
            return None
        var converted = result.take()
        _validate(d, frame, t, converted, budget)
        return Optional(converted^)


@fieldwise_init
struct Try[A: Conversion](Conversion):
    """Use reflexivity when the component conversion is inapplicable, as `Try`.

    Parameters:
        A: The component conversion's type.
    """

    var inner: Self.A
    """The conversion to attempt."""

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        """Return a validated component result or unconditional identity.

        Args:
            d: The owning session.
            frame: The result frame.
            t: The input term.
            budget: Shared component and proof allowance.

        Returns:
            A present conversion result, including when the component declines.

        Raises:
            LibError: Invalid component results or propagated component refusals.
        """
        _input(d, frame, t, budget)
        var result = self.inner.convert(d, frame, t, budget)
        if not result:
            return Optional(_identity(d, frame, t, budget))
        var converted = result.take()
        _validate(d, frame, t, converted, budget)
        return Optional(converted^)


@fieldwise_init
struct Repeat[A: Conversion](Conversion):
    """Repeat until inapplicable or unchanged, within a caller-set step limit, as `Repeat`.

    Parameters:
        A: The repeated conversion's type.
    """

    var inner: Self.A
    """The conversion attempted at each step."""
    var max_steps: Int
    """The maximum number of component calls before LIMIT."""

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        """Compose successful steps and stop at a verified fixed point.

        Args:
            d: The owning session.
            frame: The result frame.
            t: The input term.
            budget: One shared allowance for all attempts and proofs.

        Returns:
            A present conversion result on normal termination; identity if the
            first attempt declines or leaves its input unchanged.

        Raises:
            LibError: `FORMAT` for a negative step limit; `LIMIT` if no fixed
                point is reached within either limit;
                invalid component results or propagated component refusals.
                Exhaustion returns no partial conversion.
        """
        if self.max_steps < 0:
            raise LibError(LibErrorKind.FORMAT, "A repetition step limit must be nonnegative")
        var result = _identity(d, frame, t, budget)
        for _ in range(self.max_steps):
            _charge(budget)
            var next = self.inner.convert(d, frame, result.output, budget)
            if not next:
                return Optional(result^)
            var converted = next.take()
            _validate(d, frame, result.output, converted, budget)
            if converted.output.node() == result.output.node():
                return Optional(result^)
            result = _then(d, frame, t, result, converted, budget)
        raise LibError(LibErrorKind.LIMIT, "Conversion repetition reached its step limit")


def _arity(d: Session, function: Expr, mut budget: Budget) raises LibError -> Int:
    # The number of arguments the function's type takes: its arrows.
    var kind = expr_type_unchecked(d, function)
    var count = 0
    while True:
        var v = dag_type_view(d, kind, budget)
        if v.kind() != TypeView.ARROW:
            return count
        count += 1
        kind = v.arrow()[1]


def _spine(d: Session, frame: Frame, function: Expr, arity: Int, arguments: List[Expr], mut budget: Budget) raises LibError -> Expr:
    # The application, as authored for the function's type: a flattened ACU spine longer than its binary operator's
    # arity is folded to the right, the form the kernel flattens back.
    if len(arguments) <= arity:
        return d.apply_at(frame, function, arguments)
    var result = arguments[len(arguments) - 1]
    for i in range(len(arguments) - 2, -1, -1):
        _charge(budget)
        result = d.apply_at(frame, function, [arguments[i], result])
    return result


def _congruence(d: Session, frame: Frame, function: Equality, arity: Int, arguments: List[Equality],
                mut budget: Budget) raises LibError -> Equality:
    # `apply_equalities`, or for a flattened ACU spine longer than the operator's arity, one binary congruence per
    # level of its right fold.
    if len(arguments) <= arity:
        return apply_equalities(d, frame, function, arguments, budget)
    var result = arguments[len(arguments) - 1]
    for i in range(len(arguments) - 2, -1, -1):
        _charge(budget)
        result = apply_equalities(d, frame, function, [arguments[i], result], budget)
    return result


@fieldwise_init
struct UnderHead[A: Conversion](Conversion):
    """Apply a conversion to each argument of an application spine, as `UnderHead`.

    Parameters:
        A: The argument conversion's type.
    """

    var inner: Self.A
    """The conversion attempted on arguments in the view's spine order."""

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        """Lift argument equalities through the unchanged application head.

        Args:
            d: The owning session.
            frame: The result frame.
            t: The input term.
            budget: Shared traversal, component, and proof allowance.

        Returns:
            A guarded congruence result, or None for a non-application or when
            every argument conversion declines. Outputs are session-rebuilt.

        Raises:
            LibError: Invalid component results or propagated typed refusals.
        """
        _input(d, frame, t, budget)
        var v = view_at(d, frame, t, budget)
        if v.kind() != TermView.APPLY:
            return None
        ref application = v.apply()
        var results = List[Converted]()
        var outputs = List[Expr]()
        var guards = List[Guard]()
        var applied = False
        for argument in application[1]:
            _charge(budget)
            var result = self.inner.convert(d, frame, argument, budget)
            applied = applied or Bool(result)
            var converted = result.take() if result else _identity(d, frame, argument, budget)
            _validate(d, frame, argument, converted, budget)
            outputs.append(converted.output)
            guards.append(converted.guard.clone(budget))
            results.append(converted^)
        if not applied:
            return None
        var guard = Guard.all_(d, guards^, budget)
        var condition = meaning(d, guard, budget, frame)
        var function = application[0]
        var arity = _arity(d, function, budget)
        var output = _spine(d, frame, function, arity, outputs, budget)
        var h = d.assume(frame, condition)
        var head = Equality(function, function, d.eq_refl(h, function))
        var parts = _parts(d, d.hypothesis(h), len(results), budget)
        var equations = List[Equality]()
        for i in range(len(results)):
            _charge(budget)
            equations.append(Equality(application[1][i], results[i].output,
                                         _equation(d, h, results[i], parts[i], budget)))
        var combined = _congruence(d, h, head, arity, equations, budget)
        var proof = d.imp_intro(h, combined.proof)
        return Optional(_normalized(d, frame, t, Converted(output, guard^, proof), budget))


@fieldwise_init
struct UnderBinder[A: Conversion](Conversion):
    """Rewrite a lambda body and universally close its guard over the binder, as `UnderBinder`.

    Parameters:
        A: The body conversion's type.
    """

    var inner: Self.A
    """The conversion attempted with a fresh, scoped body variable."""

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        """Lift a body equality while preventing free guard variables from escaping.

        Args:
            d: The owning session.
            frame: The result frame, outside the lambda.
            t: A lambda term.
            budget: Shared opening, conversion, instantiation, and proof allowance.

        Returns:
            A lambda equality with a universally closed guard, or None for a
            non-lambda or an inapplicable body conversion. TOP stays TOP.

        Raises:
            LibError: Invalid component results, `LIMIT`, or session refusals.
        """
        _input(d, frame, t, budget)
        var v = view_at(d, frame, t, budget)
        if v.kind() != TermView.LAMBDA:
            return None
        var opened = open_binder_at(d, frame, t, fresh_name(d, "x"), budget)
        var candidate = self.inner.convert(d, opened[0], opened[2], budget)
        if not candidate:
            return None
        var converted = _normalized(d, opened[0], opened[2], candidate.take(), budget)
        var output = d.lambda_at(opened[0], opened[1], converted.output)
        var guard = Guard.top(d)
        var proof: Step
        _charge(budget)
        if converted.guard.kind() == Guard.TOP:
            proof = abstract_equality(d, opened[0], Equality(opened[2], converted.output, converted.proof)).proof
        else:
            var body_guard = meaning(d, converted.guard, budget, opened[0])
            var p = Props(d, opened[0])
            var whole_guard = p.forall_(opened[1], body_guard)
            guard = Guard.atom(whole_guard)
            # The body's guarded equality, generalized over the opened variable, then instantiated at a variable
            # fixed under the closed guard's assumption. Both universals are first restated over closed λ-terms
            # applied to the variable (β-equal, so `convert` accepts them): the opened body is an opaque expression
            # that mentions the variable, which an authored instantiation would not reach.
            var y = opened[1]
            var condition = d.lambda_at(opened[0], y, body_guard)
            var general = d.convert(d.forall_intro(opened[0], converted.proof),
                                    p.forall_(y, p.imp(d.apply_at(opened[0], condition, [y]),
                                        d.equal_at(opened[0], d.apply_at(opened[0], t, [y]), d.apply_at(opened[0], output, [y])))))
            var h = d.assume(frame, whole_guard)
            var held = Dict[Int, Int]()
            var x = _fresh_fix(d, h, "x", _type_of(y), held)
            var assumed = d.convert(d.hypothesis(h, x[0]), p.forall_(y, d.apply_at(opened[0], condition, [y])))
            var evidence = d.forall_elim(assumed, x[1])
            var instance = d.forall_elim(move_to(d, general, x[0]), x[1])
            var equation = d.imp_elim(instance, evidence)
            var closed = abstract_equality(d, x[0], Equality(d.apply_at(x[0], t, [x[1]]), d.apply_at(x[0], output, [x[1]]), equation))
            proof = d.imp_intro(h, closed.proof)
        return Optional(_normalized(d, frame, t, Converted(output, guard^, proof), budget))


def _type_arguments(d: Session, fact: Fact, matched: Match,
                    mut budget: Budget) raises LibError -> List[TypeExpr]:
    # The fact's type arguments in `use`'s order (its statement's type variables by first occurrence), each at its
    # matched type or at itself; none when the match assigns no type.
    var result = List[TypeExpr]()
    if len(matched.type_assignment) == 0:
        return result^
    ref st = d._state[]
    var row = st.tables.fact_rows.get(_fact_key(fact._decl, fact._part))
    if not row:
        raise LibError(LibErrorKind.UNSUPPORTED, "using a fact with no authored statement")
    var alphas: List[UInt32]
    try:
        alphas = _first_tvars(st, st.syntax[row.value()].node)
    except e:
        raise _kernel_error("reading the fact's type variables: ", e)
    for alpha in alphas:
        _charge(budget)
        var actual: Optional[TypeExpr] = None
        for assignment in matched.type_assignment:
            _charge(budget)
            if assignment[0].node() == alpha:
                actual = assignment[1]
                break
        result.append(actual.value() if actual else _type_handle(d, alpha))
    return result^


struct RewriteWith(Conversion):
    """Match a snapshot of one stored equation and retain its instantiated guard, as `RewriteWith`.

    Construction makes an independent one-record store, so several
    conversions from the same source store compose without mutable aliasing.
    """

    var _store: TheoremStore
    var _id: TheoremId

    def __init__(out self, d: Session, store: TheoremStore, id: TheoremId, mut budget: Budget) raises LibError:
        """Snapshot a selected forward equation and its source's exported claim guards.

        Args:
            d: The owning session.
            store: The source theorem store, read without changing it.
            id: The source store's theorem to match from left to right.
            budget: Shared allowance for the independent snapshot.

        Raises:
            LibError: Invalid ids, ownership, budget, or session refusals.
        """
        _same(d._state, store._claims._state)
        var record = store.get(id, budget)
        var claims = ClaimTable(d)
        if record._source:
            var guards = store._claims._carry(d, record._source.value(), 0, 0, budget)
            claims._publish(record._source.value(), guards^)
        var snapshot = TheoremStore(d, claims^)
        var own = snapshot.register(d, record.fact, record._source, budget)
        self._store = snapshot^
        self._id = own

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        """Instantiate the first verified root match and read its actual equation.

        Args:
            d: The owning session.
            frame: The target frame.
            t: The input term.
            budget: Shared lookup, matching, instantiation, and validation work.

        Returns:
            The instantiated right side and guard; None for a non-equation,
            no match, or a match that leaves a term parameter undetermined.

        Raises:
            LibError: Store or matching refusals, or invalid reconstructed equalities (`SHAPE`).
        """
        _input(d, frame, t, budget)
        var record = self._store._at_frame(d, self._id, frame, budget)
        if not _authored(record.conclusion, 2, "="):
            return None
        _charge(budget, UInt64(len(record.variables)))
        var matches = match_terms(d, Pattern(_side(record.conclusion, 0), record.variables.copy()), t, budget, frame=frame)
        if len(matches) == 0:
            return None
        ref matched = matches[0]
        var terms = List[Expr]()
        for variable in record.variables:
            _charge(budget)
            var found: Optional[Expr] = None
            for assignment in matched.assignment:
                _charge(budget)
                if variable.node() == assignment[0].node():
                    found = assignment[1]
                    break
            if not found:
                return None
            terms.append(found.value())
        var types = _type_arguments(d, record.fact, matched, budget)
        var proof = self._store.instantiate(d, self._id, frame, types, terms, budget)
        var statement = proof.statement()
        var guard = Guard.top(d)
        if record.guarded:
            if not _authored(statement, 2, "→"):
                raise LibError(LibErrorKind.SHAPE, "The instantiated theorem is not an implication")
            guard = _dag_from_term(d, _side(statement, 0), budget)
            statement = _side(statement, 1)
        if not _authored(statement, 2, "="):
            raise LibError(LibErrorKind.SHAPE, "The instantiated theorem is not an equation")
        if _side(statement, 0).node() != t.node():
            raise LibError(LibErrorKind.SHAPE, "The instantiated equation differs from the verified match")
        var result = Converted(_side(statement, 1), guard^, proof)
        _validate(d, frame, t, result, budget)
        return Optional(result^)
