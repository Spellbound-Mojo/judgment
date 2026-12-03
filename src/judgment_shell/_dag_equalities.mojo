"""Validated equality composition over the bank session.

`Equality` and this module's functions work over a `Session`, its frames, expressions and steps;
`_dag_public`'s `equality` builds one. An equation may be canonical as `True` (a literal equation the
kernel evaluates) or `False`; keeping the endpoints lets the algorithms compose such proofs without recovering erased
syntax. A premise is moved into the deeper of two frames by ∧-introduction with `True` there, as `move_to` does. The
session's ACU operators are binary constants whose spines the kernel flattens, so an application has as many
arguments as the function's type takes.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from termbank import Budget

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _DagTypeSyntax, _OP_APPLY, _failed, _rollback, _start
from ._ws_rows import TypeExpr, _node_type, _settle
from ._dag_views import _child_type, _rollback_if_dirty
from ._ws_handles import Expr, Frame, Step, _run_expr
from .ws_session import Session
from ._dag_derived import _fresh_fix, _frame_of, fresh_name, _instance


comptime _charge = _charge_work["equality work: ", True]


struct Equality(ImplicitlyCopyable):
    """An equality's endpoints and evidence."""

    var left: Expr
    """The original term."""
    var right: Expr
    """The resulting term."""
    var proof: Step
    """Evidence: a step concluding `left = right`, or its canonical form (`True`, or `False` for an absurd one)."""

    def __init__(out self, left: Expr, right: Expr, proof: Step):
        """Endpoints and evidence, unvalidated: `dag_equality` validates.

        Args:
            left: The original term.
            right: The resulting term.
            proof: The evidence.
        """
        self.left = left
        self.right = right
        self.proof = proof


def expr_type_unchecked(session: Session, e: Expr) raises LibError -> TypeExpr:
    """Read the checked type of `e` in `session` charging the session directly.

    Args:
        session: Owning session.
        e: Checked expression.

    Returns:
        Checked type expression.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    # An expression's type as a session type: the engine's typing of its node, an operation of its own (G9); the
    # type prints as its node's head only (a derivation's own variable's type, never shown as authored text).
    var node = e.node()
    ref st = session._state[]
    var marks = _start(st)
    var types = len(st.types)
    var row: Int
    try:
        var ty = _node_type(st, node)
        _settle(st)
        row = _child_type(st, st.ws[][].view(), ty)
    except e2:
        _rollback_if_dirty(st, marks, types, len(st.syntax))
        raise _failed(st, e2, String("typing an endpoint: ", e2))
    return TypeExpr(session._state, st.epoch, row)


def _is(d: Session, q: Equality, truth: Bool) raises LibError -> Bool:
    # Whether the evidence's conclusion is canonically True (erased) or False (absurd): the core's nodes, read from
    # the bank, so a test authors nothing.
    var node = q.proof.statement().node()
    var core = d._state[].engine.w[].view().core()
    return node == (core.true_ if truth else core.false_)


def dag_equality(d: Session, left: Expr, right: Expr, proof: Step) raises LibError -> Equality:
    """Validate evidence against both endpoints: restated as `left = right` by conversion.

    Args:
        d: The session.
        left: The original term.
        right: The resulting term.
        proof: Evidence convertible to `left = right`.

    Returns:
        The endpoints and the converted evidence.

    Raises:
        LibError: `KERNEL` for evidence that does not convert, a stale handle or a refused row.
    """
    return Equality(left, right, d.convert(proof, d.equal_at(_frame_of(d, proof), left, right)))


def _join(d: Session, frame: Frame, proof: Step) raises LibError -> Frame:
    # The deeper of a frame and a step's frame (their chains must meet).
    return _frame_of(d, d.and_intro(d.truth(frame), proof))


def _in_frame(d: Session, frame: Frame, q: Equality) raises LibError -> Equality:
    # The equality's evidence moved into a frame and revalidated.
    return dag_equality(d, q.left, q.right, d.lift_to(q.proof, frame))


def _from_false(d: Session, left: Expr, right: Expr, absurd: Step) raises LibError -> Equality:
    return Equality(left, right, d.false_elim(absurd, d.equal_at(_frame_of(d, absurd), left, right)))


def reflexivity(session: Session, frame: Frame, term: Expr) raises LibError -> Equality:
    """Prove `term = term` at `frame` as an `Equality`.

    Args:
        session: Owning session.
        frame: Proof frame.
        term: Expression.

    Returns:
        Reflexive `Equality`.

    Raises:
        LibError: `KERNEL` for a stale handle or a refused row.
    """
    return Equality(term, term, session.eq_refl(frame, term))


def symmetric(session: Session, equation: Equality) raises LibError -> Equality:
    """Reverse an `Equality`.

    Args:
        session: Owning session.
        equation: Checked equality.

    Returns:
        Reversed `Equality`.

    Raises:
        LibError: `KERNEL` for invalid evidence or a refused row.
    """
    var frame = _frame_of(session, equation.proof)
    var q = _in_frame(session, frame, equation)
    if _is(session, q, False):
        return _from_false(session, q.right, q.left, q.proof)
    if _is(session, q, True) or q.left.node() == q.right.node():
        return Equality(q.right, q.left, q.proof)
    return Equality(q.right, q.left, session.eq_sym(q.proof))


def transitive(session: Session, first: Equality, second: Equality) raises LibError -> Equality:
    """Chain two `Equality` values.

    Args:
        session: Owning session.
        first: Equality `a = b`.
        second: Equality `b = c`.

    Returns:
        Chained `Equality` `a = c`.

    Raises:
        LibError: `SHAPE` for different middle terms; `KERNEL` for invalid evidence or a refused row.
    """
    var frame = _join(session, _frame_of(session, first.proof), second.proof)
    var a = _in_frame(session, frame, first)
    var b = _in_frame(session, frame, second)
    if a.right.node() != b.left.node():
        raise LibError(LibErrorKind.SHAPE, "equality chain has different middle terms")
    var false_a = _is(session, a, False)
    if false_a or _is(session, b, False):
        var absurd = session.and_left(session.and_intro(a.proof, b.proof)) if false_a else session.and_left(session.and_intro(b.proof, a.proof))
        return _from_false(session, a.left, b.right, absurd)
    var proof: Step
    if _is(session, a, True) or a.left.node() == a.right.node():
        proof = session.and_left(session.and_intro(b.proof, a.proof))
    elif _is(session, b, True) or b.left.node() == b.right.node():
        proof = session.and_left(session.and_intro(a.proof, b.proof))
    else:
        proof = session.eq_trans(a.proof, b.proof)
    return dag_equality(session, a.left, b.right, proof)


def substitute(session: Session, motive: Expr, equation: Equality, fact: Step) raises LibError -> Step:
    """Substitute along `equation` in `fact` using `motive`.

    Args:
        session: Owning session.
        motive: Lambda predicate `λx. P x`.
        equation: Checked equality `a = b`.
        fact: Proof of `P a`.

    Returns:
        Checked step concluding `P b`.

    Raises:
        LibError: `KERNEL` for mismatched premises or a refused row.
    """
    var frame = _join(session, _frame_of(session, fact), equation.proof)
    var q = _in_frame(session, frame, equation)
    var falsehood = _is(session, q, False)
    var target = _instance_of(session, frame, motive, q.right)
    if _is(session, q, True) or falsehood or q.left.node() == q.right.node():
        var premise = session.convert(session.and_left(session.and_intro(fact, session.truth(frame))), _instance_of(session, frame, motive, q.left))
        if falsehood:
            premise = session.false_elim(session.and_left(session.and_intro(q.proof, premise)), target)
        else:
            premise = session.convert(premise, target)
        return session.and_left(session.and_intro(premise, q.proof))
    # The rule's statement is the motive applied; a λ motive's instance is restated β-reduced.
    return session.convert(session.eq_subst(motive, q.proof, fact), target)


def _instance_of(d: Session, frame: Frame, motive: Expr, term: Expr) raises LibError -> Expr:
    # The motive at a term: a λ's body with its variable replaced (β, authored), else the application. Both operands
    # are checked here and the application is built directly: through `Expr.__call__`'s variadic pack this call
    # was refused WRONG_KERNEL with every handle of this session (Scalar's rational closure; a try around the call made
    # it pass), so the pack is not used. The row is read by value, no reference held across the build.
    d.require_expression_signature(frame, motive)
    d.require_expression_signature(frame, term)
    var form = motive._state[].syntax[motive._row].form
    if form == 4:
        var binder = motive._state[].syntax[motive._row].binder
        var body_row = motive._state[].syntax[motive._row].args[0]
        var variable = Expr(motive._state, motive._generation, binder)
        var body = Expr(motive._state, motive._generation, body_row)
        return _instance(d, body, variable, term._row, d._site_signature(frame))
    return d.apply_at(frame, motive, [term])


def apply_equalities(session: Session, frame: Frame, function: Equality, arguments: List[Equality],
                     mut budget: Budget) raises LibError -> Equality:
    """Combine function and argument equalities by congruence.

    Args:
        session: Owning session.
        frame: Proof frame.
        function: Function equality.
        arguments: Argument equalities.
        budget: Work allowance.

    Returns:
        Combined application `Equality`.

    Raises:
        LibError: `LIMIT` on exhaustion; `KERNEL` for invalid evidence or a refused row.
    """
    _charge(budget)
    var here = _join(session, frame, function.proof)
    for argument in arguments:
        _charge(budget)
        here = _join(session, here, argument.proof)
    return _application(session, here, function, arguments, budget)


def _apply(f: Expr, args: List[Expr]) raises LibError -> Expr:
    # f applied to the arguments, as one authored application (`Terms.app`).
    if len(args) == 0:
        return f
    var rows = List[Int]()
    for a in args:
        rows.append(a._row)
    return _run_expr(f._state, _OP_APPLY, f._row, rows^, String(), -1)


def _application(d: Session, frame: Frame, function: Equality, arguments: List[Equality],
                 mut budget: Budget) raises LibError -> Equality:
    _charge(budget)
    var f = _in_frame(d, frame, function)
    var checked = List[Equality]()
    var args = List[Expr]()
    var proofs = List[Step]()
    var held = Dict[Int, Int]()
    var absurd = Optional[Step](None)
    if _is(d, f, False):
        absurd = f.proof
    # Every premise an equation as authored (not erased): the congruence rule applies directly.
    var shaped = not _is(d, f, True) and not _is(d, f, False)
    for argument in arguments:
        _charge(budget)
        var q = _in_frame(d, frame, argument)
        checked.append(q)
        if _is(d, q, False):
            absurd = q.proof
        args.append(q.left)
        proofs.append(q.proof)
        shaped = shaped and not _is(d, q, True) and not _is(d, q, False)
    var left = d.apply_at(frame, f.left, args)
    if absurd:
        var evidence = absurd.value()
        var targets = List[Expr]()
        for q in checked:
            _charge(budget)
            targets.append(q.right)
            evidence = d.and_left(d.and_intro(evidence, q.proof))
        evidence = d.and_left(d.and_intro(evidence, f.proof))
        return _from_false(d, left, d.apply_at(frame, f.right, targets), evidence)
    var proof: Step
    if shaped:
        proof = d.and_left(d.and_intro(d.congruence(f.proof, proofs), d.truth(frame)))
        for i in range(len(checked)):
            _charge(budget)
            args[i] = checked[i].right
        return dag_equality(d, left, d.apply_at(frame, f.right, args), proof)
    # One input at a time, through a motive over a fixed variable: also when an unchanged literal's equality is
    # canonically True.
    proof = d.eq_refl(frame, left)
    var head = f.left
    for i in range(-1, len(checked)):
        _charge(budget)
        var q = f if i < 0 else checked[i]
        if _is(d, q, True) or q.left.node() == q.right.node():
            proof = d.and_left(d.and_intro(proof, q.proof))
        else:
            var x = _fresh_fix(d, frame, "rewrite", expr_type_unchecked(d, q.left), held)[1]
            var motive_args = args.copy()
            var motive_head = head
            if i < 0:
                motive_head = x
            else:
                motive_args[i] = x
            var motive = d.lambda_at(frame, x, d.equal_at(frame, left, d.apply_at(frame, motive_head, motive_args)))
            proof = d.eq_subst(motive, q.proof, proof)
        if i < 0:
            head = f.right
        else:
            args[i] = q.right
    return dag_equality(d, left, d.apply_at(frame, head, args), proof)


def abstract_equality(session: Session, binder: Frame, equation: Equality) raises LibError -> Equality:
    """Abstract a fix frame `binder` over both sides of `equation`.

    Args:
        session: Owning session.
        binder: Fix frame.
        equation: Body equality.

    Returns:
        Abstracted `Equality`.

    Raises:
        LibError: `KERNEL` for invalid evidence, an escaping variable or a refused row (absurd evidence included).
    """
    var inner = _join(session, binder, equation.proof)
    var q = _in_frame(session, inner, equation)
    var variable = Expr(binder._state, binder._generation, binder._row)
    var left = session.lambda_at(binder, variable, q.left)
    var right = session.lambda_at(binder, variable, q.right)
    var proof: Step
    if _is(session, q, True):
        var outer = _frame_of(session, session.forall_intro(binder, q.proof))
        proof = session.and_left(session.and_intro(session.eq_refl(outer, left), session.forall_intro(binder, q.proof)))
    else:
        proof = session.eq_abstract(binder, q.proof)
    return dag_equality(session, left, right, proof)


def read_equality(proof: Step) raises LibError -> Equality:
    """Read an equality step `Γ ⊢ l = r` into an `Equality` record.

    Args:
        proof: Checked equality step.

    Returns:
        Checked `Equality`.

    Raises:
        LibError: `SHAPE` for a statement not authored as an equation; `KERNEL` for a stale step.
    """
    proof._check()
    ref row = proof._state[].syntax[proof._row]
    if row.form != 2 or row.label != "=":
        raise LibError(LibErrorKind.SHAPE, "the step's statement is not authored as an equation")
    var left = Expr(proof._state, proof._generation, row.args[0])
    var right = Expr(proof._state, proof._generation, row.args[1])
    return Equality(left, right, proof)
