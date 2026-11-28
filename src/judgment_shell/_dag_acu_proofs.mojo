"""Iterative ACU equality proofs from an operator's laws over the bank session.

`AcuLaws` and the `acu_*` functions (`acu_merge`, `acu_right`, …) work over a `Session`. They serve an operator the kernel does not normalize: one whose laws are stated but
that has no `acu_operator` declaration, or a class-level operator at a function type, where the declaration does not
apply (Definition Y-15). Every equation is built from the laws by the session's checked steps (`use`, `eq_refl`,
`eq_sym`, `eq_trans`, `congruence`); nothing here is trusted.

Insertion and merge walk a chain with an explicit frame stack and unwind it, and normalization is a postorder walk of
the operand DAG with an explicit stack and a memo of completed nodes, left before right; the stacks and the memo are
in-memory lists and maps. Keys are canonical node ids, used only for identity; the atom order is the structural order
`compare` gives (T1.6), marked atoms first.

Each public operation is atomic (G9): on failure the session is truncated to its state at entry, so a refused or
exhausted proof leaves no rows. The caller's budget is charged, `LIMIT` on exhaustion (G3).
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from termbank import Budget
from termbank.dag import NodeId

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _DagState, _rollback
from ._ws_rows import TypeExpr, _same
from ._ws_handles import Expr, Fact, Frame, Step, compare
from .ws_session import Session
from ._dag_views import _child_term
from ._dag_derived import step_part


comptime _charge = _charge_work["ACU proof work: ", True]


struct AcuLaws(Copyable):
    """An associative, commutative operator with its laws, applied by proof where the kernel does not normalize it."""

    var operator: Expr
    """The operator instance `c[τ̄]`."""
    var types: List[TypeExpr]
    """The type arguments its laws are used at, in `use`'s order; none for monomorphic laws."""
    var unit: Optional[Expr]
    """Its unit at those types, if any."""
    var associativity: Fact
    """Its associativity law, `∀a b c. c(c(a, b), c) = c(a, c(b, c))`."""
    var commutativity: Fact
    """Its commutativity law, `∀a b. c(a, b) = c(b, a)`."""
    var unit_law: Optional[Fact]
    """Its unit law, `∀a. c(e, a) = a`, with the unit."""

    def __init__(out self, operator: Expr, var types: List[TypeExpr], unit: Optional[Expr],
                 associativity: Fact, commutativity: Fact, unit_law: Optional[Fact]):
        """Collect an operator and its laws.

        Args:
            operator: The operator instance.
            types: The laws' type arguments, in `use`'s order.
            unit: The unit, if any.
            associativity: The associativity law.
            commutativity: The commutativity law.
            unit_law: The unit law, exactly when there is a unit.
        """
        self.operator = operator
        self.types = types^
        self.unit = unit
        self.associativity = associativity
        self.commutativity = commutativity
        self.unit_law = unit_law


def acu_right(session: Session, proof: Step) raises LibError -> Expr:
    """Read the right-hand side of an equality step.

    Args:
        session: Owning session.
        proof: Checked equality step.

    Returns:
        Right-hand expression.

    Raises:
        LibError: `SHAPE` for a step not authored as an equation; `WRONG_KERNEL` for another session's step;
            `KERNEL` for a stale handle.
    """
    _same(session._state, proof._state)
    session._premise(proof)
    session._equation(proof)
    return step_part(proof, 1)


def acu_law(session: Session, frame: Frame, law: Fact, acu: AcuLaws, terms: List[Expr],
            mut budget: Budget) raises LibError -> Step:
    """Instantiate an ACU law at `frame` and `terms`.

    Args:
        session: Owning session.
        frame: Proof frame.
        law: ACU law fact.
        acu: ACU law bundle.
        terms: Term arguments.
        budget: Work allowance.

    Returns:
        Instantiated equality step.

    Raises:
        LibError: What `use` raises; `LIMIT`.
    """
    _charge(budget, UInt64(len(terms) + len(acu.types) + 1))
    return session.use(frame, law, terms, acu.types)


def dag_acu_application(acu: AcuLaws, left: Expr, right: Expr, mut budget: Budget) raises LibError -> Expr:
    """Apply the operator to two terms.

    Args:
        acu: The operator.
        left: Its first operand.
        right: Its second operand.
        budget: Charged.

    Returns:
        The application.

    Raises:
        LibError: What the application raises (an ill-typed operand); `LIMIT`.
    """
    _charge(budget)
    return acu.operator(left, right)


def acu_congruence(session: Session, frame: Frame, acu: AcuLaws, left: Step, right: Step,
                   mut budget: Budget) raises LibError -> Step:
    """Apply congruence for an ACU operator to `left` and `right` equalities.

    Args:
        session: Owning session.
        frame: Proof frame.
        acu: ACU law bundle.
        left: Left operand equality.
        right: Right operand equality.
        budget: Work allowance.

    Returns:
        Combined equality step.

    Raises:
        LibError: What the equality steps raise; `LIMIT`.
    """
    _charge(budget, 2)
    return session.congruence(session.eq_refl(frame, acu.operator), [left, right])


def _prefix(st: _DagState, node: UInt32, op: UInt32) raises LibError -> Int:
    # The operator's own children (its type arguments) when the term is its binary application; -1 otherwise.
    var view = st.ws[][].view()
    var o = view.node(NodeId(op))
    var t = view.node(NodeId(node))
    if t.head.index != o.head.index or Int(t.arity) != Int(o.arity) + 2:
        return -1
    return Int(o.arity)


def _operands(mut st: _DagState, node: UInt32, op: UInt32, prefix: Int) raises LibError -> Tuple[Int, Int]:
    # The two operands as authored atoms, when the term's prefix is the operator's; (-1, -1) otherwise.
    var view = st.ws[][].view()
    for i in range(prefix):
        if view.child(NodeId(node), i).index != view.child(NodeId(op), i).index:
            return (-1, -1)
    var left = _child_term(st, view, view.child(NodeId(node), prefix).index)
    var right = _child_term(st, view, view.child(NodeId(node), prefix + 1).index)
    return (left, right)


def acu_split(session: Session, acu: AcuLaws, term: Expr, mut budget: Budget,
              atoms: Dict[UInt32, Bool] = Dict[UInt32, Bool]()) raises LibError -> Optional[Tuple[Expr, Expr]]:
    """Split a binary application of `acu.operator` unless treated as atomic.

    Args:
        session: Owning session.
        acu: ACU law bundle.
        term: Candidate term.
        budget: Work allowance.
        atoms: Optional opaque atom node set.

    Returns:
        `(lhs, rhs)` pair or None.

    Raises:
        LibError: `KERNEL` for a stale handle or an unreadable node; `LIMIT`.
    """
    _charge(budget)
    var node = term.node()
    if node in atoms:
        return None
    var op = acu.operator.node()
    ref st = session._state[]
    var prefix: Int
    try:
        prefix = _prefix(st, node, op)
    except e:
        raise _kernel_error("reading the bank: ", e)
    if prefix < 0:
        return None
    # The prefix (the instance's type arguments) is compared one child at a time, each charged.
    _charge(budget, UInt64(prefix))
    var rows: Tuple[Int, Int]
    try:
        rows = _operands(st, node, op, prefix)
    except e:
        raise _kernel_error("reading the bank: ", e)
    if rows[0] < 0:
        return None
    var left = rows[0]
    var right = rows[1]
    return (Expr(session._state, st.epoch, left), Expr(session._state, st.epoch, right))


def dag_acu_atom_less(d: Session, a: Expr, b: Expr, atoms: Dict[UInt32, Bool],
                      mut budget: Budget) raises LibError -> Bool:
    """Order two atoms: marked atoms first, then the structural order (T1.6).

    Args:
        d: The session.
        a: An atom.
        b: An atom.
        atoms: Canonical nodes of terms that count as atoms.
        budget: Charged.

    Returns:
        Whether `a` comes first.

    Raises:
        LibError: `KERNEL` for a stale handle; `LIMIT`.
    """
    _charge(budget)
    var a_atom = a.node() in atoms
    var b_atom = b.node() in atoms
    if a_atom != b_atom:
        return a_atom
    return compare(d, a, b) < 0


def _insert(d: Session, frame: Frame, acu: AcuLaws, atom: Expr, chain: Expr, mut budget: Budget,
            atoms: Dict[UInt32, Bool]) raises LibError -> Step:
    # Each frame proves c(a,c(b,r)) = c(b,c(a,r)); unwinding lifts the insertion below b. No recursive call is driven
    # by the spine length.
    _charge(budget)
    var frames = List[Tuple[Expr, Step]]()
    var tail = chain
    var result: Step
    while True:
        _charge(budget)
        var parts = acu_split(d, acu, tail, budget, atoms)
        if not parts:
            if dag_acu_atom_less(d, tail, atom, atoms, budget):
                result = acu_law(d, frame, acu.commutativity, acu, [atom, tail], budget)
            else:
                result = d.eq_refl(frame, dag_acu_application(acu, atom, tail, budget))
            break
        var first = parts.value()[0]
        var rest = parts.value()[1]
        if not dag_acu_atom_less(d, first, atom, atoms, budget):
            result = d.eq_refl(frame, dag_acu_application(acu, atom, tail, budget))
            break
        var p1 = d.eq_sym(acu_law(d, frame, acu.associativity, acu, [atom, first, rest], budget))
        var p2 = acu_congruence(d, frame, acu, acu_law(d, frame, acu.commutativity, acu, [atom, first], budget),
                                    d.eq_refl(frame, rest), budget)
        var p3 = acu_law(d, frame, acu.associativity, acu, [first, atom, rest], budget)
        _charge(budget, 3)
        _charge(budget, 2)
        frames.append((first, d.eq_trans(d.eq_trans(p1, p2), p3)))
        tail = rest
    while len(frames):
        _charge(budget, 2)
        _charge(budget, 2)
        var top = frames.pop()
        result = d.eq_trans(top[1], acu_congruence(d, frame, acu, d.eq_refl(frame, top[0]), result, budget))
    return result


def _merge(d: Session, frame: Frame, acu: AcuLaws, left: Expr, right: Expr, mut budget: Budget,
           atoms: Dict[UInt32, Bool]) raises LibError -> Step:
    _charge(budget)
    var frames = List[Tuple[Expr, Step]]()
    var tail = left
    var result: Step
    while True:
        _charge(budget)
        if acu.unit and tail.node() == acu.unit.value().node():
            result = acu_law(d, frame, acu.unit_law.value(), acu, [right], budget)
            break
        if acu.unit and right.node() == acu.unit.value().node():
            result = d.eq_trans(acu_law(d, frame, acu.commutativity, acu, [tail, right], budget),
                                acu_law(d, frame, acu.unit_law.value(), acu, [tail], budget))
            break
        var parts = acu_split(d, acu, tail, budget, atoms)
        if not parts:
            result = _insert(d, frame, acu, tail, right, budget, atoms)
            break
        var first = parts.value()[0]
        var rest = parts.value()[1]
        var equality = acu_law(d, frame, acu.associativity, acu, [first, rest, right], budget)
        _charge(budget, 2)
        frames.append((first, equality))
        tail = rest
    while len(frames):
        _charge(budget, 3)
        _charge(budget, 2)
        var top = frames.pop()
        var congruence = acu_congruence(d, frame, acu, d.eq_refl(frame, top[0]), result, budget)
        var insertion = _insert(d, frame, acu, top[0], step_part(result, 1), budget, atoms)
        result = d.eq_trans(d.eq_trans(top[1], congruence), insertion)
    return result


def _normalize(d: Session, frame: Frame, acu: AcuLaws, term: Expr, mut budget: Budget,
               atoms: Dict[UInt32, Bool]) raises LibError -> Step:
    # Normalizes one operator. Other heads are atoms, including binders; the outer equality walker normalizes those
    # atoms in their own scopes.
    _charge(budget)
    var stack = List[Tuple[Expr, Bool]]()
    var memo = Dict[UInt32, Step]()
    _charge(budget, 2)
    stack.append((term, False))
    while len(stack):
        _charge(budget)
        _charge(budget, 2)
        var top = stack.pop()
        var node = top[0].node()
        _charge(budget, 2)
        if node in memo:
            continue
        var parts = acu_split(d, acu, top[0], budget, atoms)
        if not parts:
            _charge(budget, 2)
            memo[node] = d.eq_refl(frame, top[0])
            continue
        var left = parts.value()[0]
        var right = parts.value()[1]
        if not top[1]:
            _charge(budget, 6)
            stack.append((top[0], True))
            stack.append((right, False))
            stack.append((left, False))
            continue
        _charge(budget, 4)
        var p = memo.get(left.node())
        var q = memo.get(right.node())
        if not p or not q:
            raise LibError(LibErrorKind.KERNEL, "an ACU operand without its normal form")
        var children = acu_congruence(d, frame, acu, p.value(), q.value(), budget)
        var merged = _merge(d, frame, acu, step_part(p.value(), 1), step_part(q.value(), 1), budget, atoms)
        _charge(budget, 2)
        memo[node] = d.eq_trans(children, merged)
    var result = memo.get(term.node())
    if not result:
        raise LibError(LibErrorKind.KERNEL, "the ACU normal form is missing")
    return result.value()


def _atomic[mode: Int](d: Session, frame: Frame, acu: AcuLaws, first: Expr, second: Expr,
                       mut budget: Budget, atoms: Dict[UInt32, Bool]) raises LibError -> Step:
    # One public operation, atomic (G9): every row it made is truncated when it fails.
    _same(d._state, frame._state)
    var marks = d._marks()
    try:
        comptime if mode == 0:
            return _insert(d, frame, acu, first, second, budget, atoms)
        elif mode == 1:
            return _merge(d, frame, acu, first, second, budget, atoms)
        else:
            return _normalize(d, frame, acu, first, budget, atoms)
    except e:
        _rollback(d._state[], marks)
        raise e^


def acu_merge(session: Session, frame: Frame, acu: AcuLaws, left: Expr, right: Expr, mut budget: Budget,
              atoms: Dict[UInt32, Bool] = Dict[UInt32, Bool]()) raises LibError -> Step:
    """Merge two ACU-normalized expressions into one normalized expression with proof.

    Args:
        session: Owning session.
        frame: Proof frame.
        acu: ACU law bundle.
        left: Left normalized expression.
        right: Right normalized expression.
        budget: Work allowance.
        atoms: Optional opaque atom node set.

    Returns:
        Checked equality step.

    Raises:
        LibError: What the laws' steps raise; `LIMIT`. A failure leaves no rows (G9).
    """
    return _atomic[1](session, frame, acu, left, right, budget, atoms)


def acu_normalize(session: Session, frame: Frame, acu: AcuLaws, term: Expr, mut budget: Budget,
                  atoms: Dict[UInt32, Bool] = Dict[UInt32, Bool]()) raises LibError -> Step:
    """Prove `term = NF_ACU(term)` using only `acu`'s checked laws.

    The traversal descends the finite operand DAG and memoizes completed nodes, processing left before right. The
    budget bounds traversal and proof work.

    Args:
        session: Owning session.
        frame: Proof frame.
        acu: ACU law bundle.
        term: Expression to normalize.
        budget: Work allowance.
        atoms: Optional opaque atom node set.

    Returns:
        Checked equality step.

    Raises:
        LibError: What the laws' steps raise; `LIMIT`. A failure leaves no rows (G9).
    """
    return _atomic[2](session, frame, acu, term, term, budget, atoms)
