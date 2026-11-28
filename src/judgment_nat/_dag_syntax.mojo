"""Term construction and small derived steps over a proof-DAG session.

A context is a `DagFrame` (an assumption's frame is also its hypothesis), a judgment a `DagStep`, a local a `DagExpr`.
The helpers only call the session's operations and judgment_shell's derived rules; they never build a step themselves.
`_Fresh.fix` fixes a local under a fresh name, `_call` applies a declared constant by name, and `_at`, `_discharge` and
`_generalize` work over frames.

Every session name is unique: `_Fresh` numbers labels under a prefix. Its locals take reserved names (D10): a fixed
local is named `variant(F, τ, ·prefix.hint, H(F))`, `H(F)` the locals the `_Fresh` has fixed over `F` in its life,
and a bound variable is the engine's variable of `variant_e(τ, ·prefix.hint)`, a new local. Names change no
statement's identity (statements are compared up to their binders).
"""
from std.collections import Dict
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, Transaction as DagTransaction, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow, exists as dag_exists, forall as dag_forall, implies as dag_implies, lambda_ as dag_lambda,
)
from judgment_shell import move_to as _move_to
from judgment_shell import Equality as DagEquality, equality as dag_equality, read_equality, substitute
from judgment_shell import TermView as DagTermView, view as dag_view
from termbank import Budget
from .errors import NatError


comptime _RETRIES = 4096
"""The names a `_Fresh` tries for one variable before it refuses (`LIMIT`): a session refuses only a used name, and
each try is charged to the session's own allowance (the name's bytes), so the bound keeps a hint that the session has
filled from looping (G3)."""


struct _Fresh(Copyable, Movable):
    """Fresh session labels under one prefix, `prefix.hint.n`, and the locals fixed under them."""

    var prefix: String
    var count: Int
    """The labels taken, for the next label's number."""
    var held: Dict[Int, Int]
    """`H(F)` over every frame: each local this object has fixed (D10)."""

    def __init__(out self, prefix: String):
        self.prefix = prefix
        self.count = 0
        self.held = Dict[Int, Int]()

    def name(mut self, hint: String) -> String:
        self.count += 1
        return String(self.prefix, ".", hint, ".", self.count)

    def fix(mut self, d: _DagSession, frame: DagFrame, kind: DagType, hint: String) raises LibError -> Tuple[DagFrame, DagExpr]:
        """`k.fix`: a variable fixed over a frame under the reserved name `variant(F, τ, ·prefix.hint, H(F))`,
        labelled with a fresh label, skipping labels the session has used (`_RETRIES` at most)."""
        var local_name = String("·", self.prefix, ".", hint)
        for _ in range(_RETRIES):
            var label = self.name(hint)
            try:
                return d._fix_internal(frame, label, local_name, kind, self.held)
            except e:
                # The internal entry refuses SHAPE only for a used label.
                if e.kind != LibErrorKind.SHAPE:
                    raise e^
        raise LibError(LibErrorKind.LIMIT, String("no fresh name for ", hint, " within ", _RETRIES, " tries"))

    def var_(mut self, d: _DagSession, kind: DagType, hint: String) raises LibError -> DagExpr:
        """A fresh bound variable, for a binder built at no frame (`_RETRIES` labels at most): the engine's variable of
        `variant_e(τ, ·prefix.hint)`, a new local."""
        var local_name = String("·", self.prefix, ".", hint)
        for _ in range(_RETRIES):
            var label = self.name(hint)
            try:
                return d._bound_var_internal(label, local_name, kind)
            except e:
                if e.kind != LibErrorKind.SHAPE:
                    raise e^
        raise LibError(LibErrorKind.LIMIT, String("no fresh name for ", hint, " within ", _RETRIES, " tries"))


def _charge(mut budget: Budget, n: Int) raises LibError:
    """Charge the caller's allowance `n` units, as `LIMIT` when it cannot pay."""
    try:
        budget.charge(UInt64(n))
    except e:
        raise LibError(LibErrorKind.LIMIT, String(e))


def _abandon(tx: DagTransaction, var failure: LibError) -> LibError:
    """Discard a transaction a construction or its commit failed in, unless the commit's refusal closed it, and
    return the error to raise: the construction's own, which a failing discard extends rather than replaces (as
    Scalar's `_abandon`). No transaction is open inside `tx` (the constructions open none), so `discard`'s `SHAPE`
    means only that the commit's refusal closed it."""
    try:
        tx.discard()
    except e:
        if e.kind != LibErrorKind.SHAPE:
            return LibError(failure.kind, String(failure.message, "; discarding the transaction failed too: ",
                                                 e.message), failure.kernel_kind)
    return failure^


def _abandon_nat(tx: DagTransaction, var failure: NatError) -> NatError:
    """`_abandon` for a construction that raises `NatError`."""
    try:
        tx.discard()
    except e:
        if e.kind != LibErrorKind.SHAPE:
            return NatError(failure.kind, String(failure.message, "; discarding the transaction failed too: ",
                                                 e.message), failure.kernel_kind)
    return failure^


def _type_of(d: _DagSession, e: DagExpr, mut budget: Budget) raises LibError -> DagType:
    """The type of a term, read from `e = e` (its `=` instance): the session has no reader of a term's type. The
    equality's rows stay unless the caller's transaction discards them."""
    var eq = dag_view(d, e == e, budget)
    var head = dag_view(d, eq.apply()[0], budget)
    return head.constant()[1][0]


def _arrows(args: List[DagType], result: DagType) raises LibError -> DagType:
    var t = result
    for i in range(len(args)):
        t = dag_arrow(args[len(args) - 1 - i], t)
    return t


def _app(f: DagExpr, args: List[DagExpr]) raises LibError -> DagExpr:
    if not len(args):
        return f
    return f.apply(args)


def _call(d: _DagSession, name: String, types: List[DagType], args: List[DagExpr]) raises LibError -> DagExpr:
    """`s.call`: a constant by name at type arguments, applied."""
    return _app(d.import_symbol(name, types), args)


def _lams(xs: List[DagExpr], body: DagExpr) raises LibError -> DagExpr:
    var t = body
    for i in range(len(xs)):
        t = dag_lambda(xs[len(xs) - 1 - i], t)
    return t


def _all(xs: List[DagExpr], body: DagExpr) raises LibError -> DagExpr:
    var t = body
    for i in range(len(xs)):
        t = dag_forall(xs[len(xs) - 1 - i], t)
    return t


def _ex(xs: List[DagExpr], body: DagExpr) raises LibError -> DagExpr:
    var t = body
    for i in range(len(xs)):
        t = dag_exists(xs[len(xs) - 1 - i], t)
    return t


def _imps(premises: List[DagExpr], conclusion: DagExpr) raises LibError -> DagExpr:
    var t = conclusion
    for i in range(len(premises)):
        t = dag_implies(premises[len(premises) - 1 - i], t)
    return t


def _at(d: _DagSession, p: DagStep, frame: DagFrame) raises LibError -> DagStep:
    """Weaken a step to an extending frame (`move_to`)."""
    return _move_to(d, p, frame)


def _discharge(d: _DagSession, p: DagStep, h: DagFrame) raises LibError -> DagStep:
    """Discharge the hypothesis that `h` assumes, even when `p` does not use it."""
    return d.imp_intro(h, _at(d, p, h))


def _generalize(d: _DagSession, p: DagStep, x: DagFrame) raises LibError -> DagStep:
    """Generalize the variable that `x` fixes, even when `p` does not mention it."""
    return d.forall_intro(x, _at(d, p, x))


def _inst(d: _DagSession, p: DagStep, terms: List[DagExpr]) raises LibError -> DagStep:
    """Instantiate leading quantifiers in order."""
    var q = p
    for t in terms:
        q = d.forall_elim(q, t)
    return q


def _mp(d: _DagSession, p: DagStep, premises: List[DagStep]) raises LibError -> DagStep:
    """Discharge leading implications in order."""
    var q = p
    for a in premises:
        q = d.imp_elim(q, a)
    return q


def _equation(d: _DagSession, eq: DagStep) raises LibError -> DagEquality:
    """A step authored as `a = b` with its two sides, read from its authored row (`read_equality`, no view)."""
    return read_equality(eq)


def _rewrite(d: _DagSession, eq: DagStep, x: DagExpr, motive_body: DagExpr, proof: DagStep) raises LibError -> DagStep:
    """From `a = b` and `P a`, prove `P b`, where `P` is `λx. motive_body`; the conclusion authored β-reduced
    (`substitute`)."""
    return substitute(d, dag_lambda(x, motive_body), _equation(d, eq), proof)


def _by_eq(d: _DagSession, mut fresh: _Fresh, eq: DagStep, proof: DagStep) raises LibError -> DagStep:
    """From `A = B` (propositions) and `A`, prove `B`, authored as `B`."""
    var p = fresh.var_(d, d.prop_type(), "X")
    return substitute(d, dag_lambda(p, p), _equation(d, eq), proof)


def _unfold_eq(d: _DagSession, frame: DagFrame, equation: DagFact, types: List[DagType],
               args: List[DagExpr]) raises LibError -> DagStep:
    """A definition's equation applied to arguments: `c ā = body ā`, β-reduced."""
    var eqn = d.use(frame, equation, List[DagExpr](), types)
    if not len(args):
        return eqn
    var refls = List[DagStep]()
    for a in args:
        refls.append(d.eq_refl(frame, a))
    return d.congruence(eqn, refls)
