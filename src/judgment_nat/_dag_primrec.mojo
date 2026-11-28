"""Primitive recursive definitions in a proof-DAG session (Definition NR-6).

`define_primrec` declares `c := rec[β] a f` (opaque) and its equations `c.zero` and `c.suc` in one session
transaction: all three or none (G9). It refuses with `SHAPE` for an open base or step, a step not of type
`nat → β → β`, or a type variable of either that `β` lacks (Theorem M-5), and with `NAME` for a name in use. The
session has no reader of a term's type: `β` is read from the equality `a = a` (its `=` instance), inside the
declaring transaction; type variables by walking the terms with `dag_view`, opening each binder at the base frame in a
transaction that is then discarded, so the walk leaves nothing behind.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, Transaction as DagTransaction, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow,
)
from judgment_shell import (
    TermView as DagTermView, TypeView as DagTypeView, open_binder_at as dag_open_binder_at, type_view as dag_type_view, view as dag_view,
)
from termbank import Budget
from .errors import NatError, NatErrorKind
from ._dag_syntax import _Fresh, _abandon, _app, _charge, _generalize, _type_of, _unfold_eq
from ._dag_theory import NatTheory, _dag_validated
from ._rows import _spend
from ._rows import NatName


@fieldwise_init
struct Primrec(Copyable, Movable):
    """A primitive recursive definition and its two equations, as `Primrec`."""

    var constant: DagFact
    """The definition's equation `c = rec[β] a f`."""
    var zero_eq: DagFact
    """The theorem `c zero = a`."""
    var suc_eq: DagFact
    """The theorem `∀n. c (suc n) = f n (c n)`."""


def _lib(e: LibError) -> NatError:
    # LIMIT and WRONG_KERNEL keep their kinds; any other library refusal is LIBRARY.
    if e.kind == LibErrorKind.LIMIT:
        return NatError(NatErrorKind.LIMIT, String(e))
    if e.kind == LibErrorKind.WRONG_KERNEL:
        return NatError(NatErrorKind.WRONG_KERNEL, String(e))
    return NatError(NatErrorKind.LIBRARY, String(e))


def _type_vars(d: _DagSession, t: DagType, mut out: List[DagType], mut budget: Budget) raises LibError:
    var seen = Dict[UInt32, Bool]()
    # This wrapper also supports an existing collector without duplicating its variables.
    for item in out:
        _charge(budget, 1)
        seen[item.node()] = True
    _collect_type_vars(d, t, out, seen, budget)


def _collect_type_vars(d: _DagSession, t: DagType, mut out: List[DagType],
                       mut seen: Dict[UInt32, Bool], mut budget: Budget) raises LibError:
    # Preorder, first occurrence, each distinct type node once (NR-6, G2/G3).
    _ = dag_type_view(d, t, budget)
    var work: List[DagType] = [t]
    while len(work):
        _charge(budget, 1)
        var current = work.pop()
        var node = current.node()
        if node in seen:
            continue
        seen[node] = True
        var v = dag_type_view(d, current, budget)
        if v.kind() == DagTypeView.VARIABLE:
            out.append(current)
        elif v.kind() == DagTypeView.ARROW:
            var arrow = v.arrow().copy()
            _charge(budget, 2)
            work.append(arrow[1])
            work.append(arrow[0])
        else:
            ref args = v.constructor()[1]
            _charge(budget, len(args))
            for i in range(len(args) - 1, -1, -1):
                work.append(args[i])


def _term_type_vars(d: _DagSession, frame: DagFrame, e: DagExpr, mut fresh: _Fresh,
                    mut opened: Dict[UInt32, Bool], mut out: List[DagType],
                    mut seen: Dict[Tuple[UInt32, UInt32], Bool], mut types: Dict[UInt32, Bool],
                    mut budget: Budget) raises LibError:
    # A local is accepted only if this validation opened its binder. Frames distinguish the scope of reused nodes;
    # fresh locals cannot occur in earlier inputs, so the opened set and successful visits grow monotonically.
    _ = dag_view(d, e, budget)
    var work: List[Tuple[DagFrame, DagExpr]] = [(frame, e)]
    while len(work):
        _charge(budget, 1)
        var task = work.pop()
        var key = (task[0].context(), task[1].node())
        if key in seen:
            continue
        seen[key] = True
        var v = dag_view(d, task[1], budget)
        var k = v.kind()
        if k == DagTermView.CONSTANT:
            for t in v.constant()[1]:
                _charge(budget, 1)
                _collect_type_vars(d, t, out, types, budget)
        elif k == DagTermView.APPLY:
            ref app = v.apply()
            _charge(budget, len(app[1]) + 1)
            for i in range(len(app[1]) - 1, -1, -1):
                work.append((task[0], app[1][i]))
            work.append((task[0], app[0]))
        elif k == DagTermView.LAMBDA:
            _collect_type_vars(d, v.lambda_()[0], out, types, budget)
            var o = dag_open_binder_at(d, task[0], task[1], fresh.name("x"), budget, internal=True)
            var local = dag_view(d, o[1], budget)._local_id()
            opened[local] = True
            work.append((o[0], o[2]))
        elif k == DagTermView.LOCAL:
            if v._local_id() not in opened:
                raise LibError(LibErrorKind.SHAPE, "the term is open")
        elif k == DagTermView.LET:
            raise LibError(LibErrorKind.UNSUPPORTED, "a let in a primitive recursive definition")


def _checked(d: _DagSession, nat: DagType, name: String, a: DagExpr, f: DagExpr,
             mut budget: Budget) raises NatError -> DagType:
    # The shape checks, and β. The caller discards what the walk made.
    var beta: DagType
    var step: DagType
    var target: DagType
    var used = List[DagType]()
    var allowed = List[DagType]()
    try:
        var fresh = _Fresh(String(name, ".check"))
        var opened = Dict[UInt32, Bool]()
        var seen = Dict[Tuple[UInt32, UInt32], Bool]()
        var types = Dict[UInt32, Bool]()
        _term_type_vars(d, d.base(), a, fresh, opened, used, seen, types, budget)
        _term_type_vars(d, d.base(), f, fresh, opened, used, seen, types, budget)
        beta = _type_of(d, a, budget)
        step = _type_of(d, f, budget)
        target = dag_arrow(nat, dag_arrow(beta, beta))
        _type_vars(d, beta, allowed, budget)
    except e:
        if e.kind == LibErrorKind.SHAPE:
            raise NatError(NatErrorKind.SHAPE, String(name, ": the base and step must be closed, well-formed terms"))
        raise _lib(e)
    var same: Bool
    try:
        same = step.node() == target.node()
    except e:
        raise _lib(e)
    if not same:
        raise NatError(NatErrorKind.SHAPE, String(name, ": the step must have type nat -> b -> b for the base's type b"))
    _spend(budget, len(used) * (len(allowed) + 1))
    for v in used:
        var found = False
        for w in allowed:
            try:
                found = found or v.node() == w.node()
            except e:
                raise _lib(e)
        if not found:
            raise NatError(NatErrorKind.SHAPE,
                           String(name, ": a type variable of the base or step does not occur in its type"))
    return beta


def _check(d: _DagSession, nat: DagType, name: String, a: DagExpr, f: DagExpr, mut budget: Budget) raises NatError:
    # `_checked` in a transaction discarded afterwards: the walk's frames do not stay, nor any handle it made.
    var tx: DagTransaction
    try:
        tx = d.transaction()
    except e:
        raise _lib(e)
    var failure = Optional[NatError]()
    try:
        _ = _checked(d, nat, name, a, f, budget)
    except e:
        failure = e^
    try:
        tx.discard()
    except e:
        if not failure:
            raise _lib(e)
        var first = failure.take()
        raise NatError(first.kind, String(first.message, "; discarding the check's transaction failed too: ",
                                          e.message), first.kernel_kind)
    if failure:
        raise failure.take()


def _declared(d: _DagSession, name: String) raises NatError -> Bool:
    # Whether a constant, a fact or a type goes by the name: NO_MATCH is
    # free, a found one taken, UNSUPPORTED a polymorphic constant (taken), and a type operator of arguments taken
    # (`import_type`'s KERNEL for one); any other refusal is raised.
    for which in range(3):
        try:
            if which == 0:
                _ = d.import_symbol(name)
            elif which == 1:
                # The session's own facts and the snapshot's (`import_fact` reads the snapshot's alone).
                _ = d.fact(name)
            else:
                _ = d.import_type(name)
            return True
        except e:
            if e.kind == LibErrorKind.NO_MATCH:
                continue
            if e.kind == LibErrorKind.UNSUPPORTED and which == 0:
                return True
            if e.kind == LibErrorKind.KERNEL and which == 2:
                return True
            raise _lib(e)
    return False


@fieldwise_init
struct _Uses(Copyable, Movable):
    # The rows a definition uses: rec, zero and suc by name, rec's equations by their facts.
    var rec: String
    var zero: String
    var suc: String
    var rec_zero: DagFact
    var rec_suc: DagFact


def _declare(d: _DagSession, u: _Uses, nat_type: DagType, name: String, a: DagExpr, f: DagExpr,
             beta: DagType, mut budget: Budget) raises LibError -> List[DagFact]:
    # The three declarations of Definition NR-6, in the caller's transaction.
    var rec = d.import_symbol(u.rec, [beta])
    var c = d.define(name, _app(rec, [a, f]), False)
    var eqn = c.equation()
    var params = List[DagType]()
    _type_vars(d, beta, params, budget)
    var zero = d.import_symbol(u.zero)
    var suc = d.import_symbol(u.suc)
    var rec_zero = u.rec_zero
    var rec_suc = u.rec_suc
    var root = d.base()
    var proof = d.eq_trans(_unfold_eq(d, root, eqn, params, [zero]), d.use(root, rec_zero, [a, f], [beta]))
    var zero_eq = d.prove_step(String(name, ".zero"), proof)
    root = d.base()
    var fresh = _Fresh(name)
    var x = fresh.fix(d, root, nat_type, "n")
    var xv = x[1]
    var sx = _app(suc, [xv])
    var e1 = _unfold_eq(d, x[0], eqn, params, [sx])
    var e2 = d.use(x[0], rec_suc, [a, f, xv], [beta])
    var e3 = d.congruence(d.eq_refl(x[0], _app(f, [xv])), [d.eq_sym(_unfold_eq(d, x[0], eqn, params, [xv]))])
    proof = _generalize(d, d.eq_trans(d.eq_trans(e1, e2), e3), x[0])
    var suc_eq = d.prove_step(String(name, ".suc"), proof)
    return [eqn, zero_eq, suc_eq]


def define_primrec(d: _DagSession, nat: NatTheory, name: String, a: DagExpr, f: DagExpr,
                        mut budget: Budget) raises NatError -> Primrec:
    """Define `name := rec[β] a f` with its recursion equations (Definition NR-6), as `define_primrec`.

    Args:
        d: The session holding the natural numbers.
        nat: The natural numbers, from `build_nat`.
        name: The new constant's qualified name; `name.zero` and `name.suc` name its equations.
        a: A closed base `a: β`.
        f: A closed step `f: nat → β → β`; the type variables of `a` and `f` occur in `β`.
        budget: The caller's allowance.

    Returns:
        The definition's equation and both equations, retained in the session.

    Raises:
        NatError: `SHAPE` for an open term, mismatched types, a type variable absent from `β`, or natural numbers
            that are not this session's rows (`_dag_validated`); `NAME` for a name in use; `WRONG_KERNEL` for a term
            or row of another session; `LIMIT`; `LIBRARY` for another refusal. Nothing is declared on failure.
    """
    _dag_validated(d, nat)
    # Charges: three for the call, one per declaration (the type variables' comparisons in `_checked`).
    _spend(budget, 6)
    var u = _Uses(nat.get(NatName.REC).name, nat.get(NatName.ZERO).name, nat.get(NatName.SUC).name,
                  nat.get(NatName.REC_ZERO).fact.value(), nat.get(NatName.REC_SUC).fact.value())
    var nat_name = nat.get(NatName.NAT).name
    var nat_type: DagType
    try:
        nat_type = d.import_type(nat_name)
    except e:
        raise _lib(e)
    _check(d, nat_type, name, a, f, budget)
    for suffix in ["", ".zero", ".suc"]:
        if _declared(d, String(name, suffix)):
            raise NatError(NatErrorKind.NAME, String(name, suffix, " is already declared"))
    var kept: List[DagFact]
    try:
        kept = _committed(d, u, nat_type, name, a, f, budget)
    except e:
        raise _lib(e)
    return Primrec(kept[0], kept[1], kept[2])


def _committed(d: _DagSession, u: _Uses, nat_type: DagType, name: String, a: DagExpr, f: DagExpr,
               mut budget: Budget) raises LibError -> List[DagFact]:
    # `_declare` in its own transaction, committed retaining the three facts or discarded (`_abandon`). β is read
    # inside it, so its `a = a` goes with a discard.
    var tx = d.transaction()
    var made: List[DagFact]
    try:
        made = _declare(d, u, nat_type, name, a, f, _type_of(d, a, budget), budget)
    except e:
        raise _abandon(tx, e^)
    try:
        return tx.commit(facts=made).facts().copy()
    except e:
        # A refused commit discards the scope, or leaves it open when the allowance cannot pay for it.
        raise _abandon(tx, e^)
