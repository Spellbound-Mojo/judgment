"""Definition transport and scoped eta contraction over the bank session.

`unfold_definition` and `replace_definitions` work over a `Session`. Constants are named by expressions (a constant, at any type
arguments), so a stale or foreign one is refused by its handle (G6); the evidence is the caller's facts, used under
the occurrence's frame. The walk is `dag_walk_equalities`, which validates every result against its original.
"""
from .errors import _charge as _charge_work

from termbank import Budget
from termbank.dag import NONE

from .errors import LibError, LibErrorKind
from ._ws_rows import TypeExpr
from ._ws_handles import Definition, Expr, Fact, Frame, dag_lambda
from .ws_session import Session
from ._dag_derived import _deepest_local_except, funext_of, _type_of
from ._dag_equalities import (
    Equality, _apply, expr_type_unchecked, abstract_equality, apply_equalities, dag_equality, read_equality, reflexivity,
    transitive,
)
from ._dag_traversal import DagEqualityWalker, dag_walk_equalities
from ._dag_views import TermView, dag_view, view_at


comptime _charge = _charge_work["transport work: ", True]


def _constant(d: Session, e: Expr, mut budget: Budget) raises LibError -> UInt32:
    # The declaration of an expression that is a constant (at any type arguments).
    var inspected = dag_view(d, e, budget)
    if inspected.kind() != TermView.CONSTANT:
        raise LibError(LibErrorKind.SHAPE, "transport names constants by constant expressions")
    return inspected._constant_id()


def unfold_definition(session: Session, frame: Frame, term: Expr, definition: Definition,
                      mut budget: Budget) raises LibError -> Equality:
    """Unfold all occurrences of `definition` in `term` with a checked equality proof.

    Arguments and the resulting body are not rewritten.

    Args:
        session: Owning session.
        frame: Proof frame.
        term: Target expression.
        definition: Definition to unfold.
        budget: Work allowance.

    Returns:
        Checked `Equality`.

    Raises:
        LibError: `SHAPE` for another head; `LIMIT` on exhaustion; `KERNEL` for a stale handle or a refused row.
    """
    _charge(budget)
    var equation = definition.equation()
    var inspected = view_at(session, frame, term, budget)
    var head = term
    var arguments = List[Expr]()
    if inspected.kind() == TermView.APPLY:
        _charge(budget, UInt64(len(inspected.apply()[1])))
        head = inspected.apply()[0]
        arguments = inspected.apply()[1].copy()
    var function = view_at(session, frame, head, budget)
    if function.kind() != TermView.CONSTANT or function._constant_id() != equation.declaration():
        raise LibError(LibErrorKind.SHAPE, "the term is not headed by the selected definition")
    _charge(budget, UInt64(len(function.constant()[1])))
    var parameters = function.constant()[1].copy()
    var result = read_equality(session.use(frame, equation, type_args=parameters))
    if len(arguments):
        var premises = List[Equality]()
        for argument in arguments:
            _charge(budget)
            premises.append(reflexivity(session, frame, argument))
        result = apply_equalities(session, frame, result, premises, budget)
    return dag_equality(session, term, result.right, result.proof)


def _eta_step(d: Session, inner: Frame, body: Expr, extensionality: Fact,
              mut budget: Budget) raises LibError -> Optional[Equality]:
    # (λx. f(a…, x)) = f(a…) when f(a…) does not mention x, by the extensionality fact at the binder's and the body's
    # types; none when the body is not such an application.
    var inspected = view_at(d, inner, body, budget)
    if inspected.kind() != TermView.APPLY or len(inspected.apply()[1]) == 0:
        return None
    _charge(budget, UInt64(len(inspected.apply()[1])))
    var function = inspected.apply()[0]
    var arguments = inspected.apply()[1].copy()
    var variable = Expr(inner._state, inner._generation, inner._row)
    if arguments.pop().node() != variable.node():
        return None
    var candidate = d.apply_at(inner, function, arguments)
    # The variable's frame is the deepest of the body's chain: the candidate escapes it unless a free local lies there.
    if _deepest_local_except(d, candidate._row, NONE) == inner.context():
        return None
    var abstraction = d.lambda_at(inner, variable, body)
    var types: List[TypeExpr] = [_type_of(variable), expr_type_unchecked(d, body)]
    var proof = funext_of(d, extensionality, types, abstraction, candidate, inner, d.eq_refl(inner, body))
    return dag_equality(d, abstraction, candidate, proof)


struct _Replacement(DagEqualityWalker):
    var keys: List[UInt32]
    var facts: List[Fact]
    var extensionality: Optional[Fact]
    var binary: List[UInt32]
    var monomorphic: Bool

    def __init__(out self, var keys: List[UInt32], var facts: List[Fact], extensionality: Optional[Fact],
                 var binary: List[UInt32], monomorphic: Bool):
        self.keys = keys^
        self.facts = facts^
        self.extensionality = extensionality
        self.binary = binary^
        self.monomorphic = monomorphic

    def enter(mut self, d: Session, frame: Frame, term: Expr, mut budget: Budget) raises LibError -> Optional[
        Equality
    ]:
        var inspected = view_at(d, frame, term, budget)
        if inspected.kind() != TermView.CONSTANT:
            return None
        var decl = inspected._constant_id()
        for i in range(len(self.keys)):
            _charge(budget)
            if self.keys[i] == decl:
                var parameters = List[TypeExpr]()
                if not self.monomorphic:
                    for parameter in inspected.constant()[1]:
                        _charge(budget)
                        parameters.append(parameter)
                return read_equality(d.use(frame, self.facts[i], type_args=parameters))
        return reflexivity(d, frame, term)

    def application(mut self, d: Session, frame: Frame, original: Expr, function: Equality,
                    arguments: List[Equality], mut budget: Budget) raises LibError -> Equality:
        var fold = False
        if len(arguments) > 2:
            var head = view_at(d, frame, function.left, budget)
            if head.kind() == TermView.CONSTANT:
                for operator in self.binary:
                    _charge(budget)
                    fold = fold or operator == head._constant_id()
        if fold:
            var result = arguments[len(arguments) - 1]
            for i in range(len(arguments) - 2, -1, -1):
                result = apply_equalities(d, frame, function, [arguments[i], result], budget)
            return result
        return apply_equalities(d, frame, function, arguments, budget)

    def abstraction(mut self, d: Session, frame: Frame, inner: Frame, body: Equality,
                    mut budget: Budget) raises LibError -> Equality:
        var result = abstract_equality(d, inner, body)
        if self.extensionality:
            var contraction = _eta_step(d, inner, body.right, self.extensionality.value(), budget)
            if contraction:
                result = transitive(d, result, contraction.value())
        return result


def replace_definitions(session: Session, frame: Frame, term: Expr, equations: List[Tuple[Expr, Fact]],
                        mut budget: Budget, extensionality: Optional[Fact] = None,
                        binary: List[Expr] = List[Expr](), monomorphic: Bool = False) raises LibError -> Equality:
    """Rewrite occurrences of constants in `term` using checked `equations`.

    Replacements apply once to the original constants' occurrences; replacement bodies are not rewritten. Every
    reconstructed equality is checked. No declaration is found by name and no axiom is introduced.

    Args:
        session: Owning session.
        frame: Proof frame.
        term: Expression to rewrite.
        equations: Constant-to-equation-fact pairs.
        budget: Work allowance.
        extensionality: Optional function extensionality fact.
        binary: Optional binary operator hints.
        monomorphic: Whether equations are monomorphic.

    Returns:
        Checked `Equality`.

    Raises:
        LibError: `KERNEL` for a stale handle or unusable evidence; `SHAPE` for a key that is not a constant;
            `LIMIT` on exhaustion.
    """
    _charge(budget, UInt64(len(equations)) + UInt64(len(binary)))
    var keys = List[UInt32]()
    var facts = List[Fact]()
    for pair in equations:
        keys.append(_constant(session, pair[0], budget))
        _ = pair[1].declaration()
        facts.append(pair[1])
    var operators = List[UInt32]()
    for operator in binary:
        operators.append(_constant(session, operator, budget))
    if extensionality:
        _ = extensionality.value().declaration()
    var policy = _Replacement(keys^, facts^, extensionality, operators^, monomorphic)
    return dag_walk_equalities(session, frame, term, policy, budget)
