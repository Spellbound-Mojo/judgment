"""A checked bijection between `nat.nat` and another structure with induction in a proof-DAG session (Theorem NR-5,
Corollary NR-5a).

`nat_bridge` declares the bridge definitions and theorems in one session transaction, all or none. It refuses with `SHAPE`
for an open or ill-typed zero or successor, a polymorphic structure, or a premise that is not a monomorphic axiom or
theorem of exactly the expected statement, and with `NAME` for a name in use. The terms are checked as
`define_primrec` checks its own (in a transaction then discarded). The session's authored statements call for
`convert` at induction's conclusion and for `substitute` (`_rewrite`) to rewrite.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, Transaction as DagTransaction, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow,
)
from judgment_shell import exists_elim as _exists_elim
from judgment_shell import type_view as dag_type_view
from termbank import Budget
from .errors import NatError, NatErrorKind
from ._dag_least import _export
from ._dag_primrec import _declared, _lib, _term_type_vars
from ._dag_syntax import (
    _Fresh, _abandon_nat, _all, _app, _at, _call, _discharge, _generalize, _imps, _inst, _lams, _mp, _rewrite, _type_of,
    _unfold_eq,
)
from ._dag_theory import NatTheory, _dag_validated
from ._rows import _spend
from ._rows import NatName


@fieldwise_init
struct NatBridge(Copyable, Movable):
    """The two maps of a bridge and their laws, as `NatBridge`: each definition by its equation."""

    var to: DagFact
    """`name.to = rec z (λn y. s y)`, opaque: `nat.nat → τ`."""
    var from_: DagFact
    """`name.from = λx. ε (λn. name.to n = x)`, opaque: `τ → nat.nat`."""
    var to_zero: DagFact
    """`name.to zero = z`."""
    var to_suc: DagFact
    """`∀n. name.to (suc n) = s (name.to n)`."""
    var from_to: DagFact
    """`∀n. name.from (name.to n) = n`."""
    var to_from: DagFact
    """`∀x. name.to (name.from x) = x`."""
    var from_zero: DagFact
    """`name.from z = zero`."""
    var from_suc: DagFact
    """`∀x. name.from (s x) = suc (name.from x)`."""


def _checked_terms(d: _DagSession, ty: DagType, z: DagExpr, sc: DagExpr, mut budget: Budget) raises NatError:
    # Closed, of types t and t → t, and without type variables; the caller discards what the walk made.
    var used = List[DagType]()
    var same: Bool
    try:
        var fresh = _Fresh("nat.bridge.check")
        var opened = Dict[UInt32, Bool]()
        var seen = Dict[Tuple[UInt32, UInt32], Bool]()
        var types = Dict[UInt32, Bool]()
        _term_type_vars(d, d.base(), z, fresh, opened, used, seen, types, budget)
        _term_type_vars(d, d.base(), sc, fresh, opened, used, seen, types, budget)
        same = _type_of(d, z, budget).node() == ty.node() and _type_of(d, sc, budget).node() == dag_arrow(ty, ty).node()
    except e:
        if e.kind == LibErrorKind.SHAPE:
            same = False
        else:
            raise _lib(e)
    if not same:
        raise NatError(NatErrorKind.SHAPE, "the zero and successor must be closed terms of types t and t -> t")
    if len(used):
        raise NatError(NatErrorKind.SHAPE, "the bridged structure must be monomorphic")


def _check_terms(d: _DagSession, ty: DagType, z: DagExpr, sc: DagExpr, mut budget: Budget) raises NatError:
    var tx: DagTransaction
    try:
        tx = d.transaction()
    except e:
        raise _lib(e)
    try:
        _checked_terms(d, ty, z, sc, budget)
    except e:
        raise _abandon_nat(tx, e^)
    try:
        tx.discard()
    except e:
        raise _lib(e)


def _premise(d: _DagSession, fact: DagFact, expected: DagExpr, what: String) raises NatError:
    # A monomorphic axiom or theorem whose statement is `expected`'s.
    var node: UInt32
    try:
        node = d.use(d.base(), fact).statement().node()
    except e:
        if e.kind == LibErrorKind.LIMIT or e.kind == LibErrorKind.WRONG_KERNEL:
            raise _lib(e)
        raise NatError(NatErrorKind.SHAPE, String(what, " must be a monomorphic axiom or theorem"))
    var want: UInt32
    try:
        want = expected.node()
    except e:
        raise _lib(e)
    if node != want:
        raise NatError(NatErrorKind.SHAPE, String(what, " does not have the expected statement"))


@fieldwise_init
struct _Rows(Copyable, Movable):
    # The rows of NR1.3 the bridge uses.
    var nat: String
    var zero: String
    var suc: String
    var rec: String
    var least: String
    var least_zero: DagFact
    var least_suc: DagFact
    var rec_zero: DagFact
    var rec_suc: DagFact
    var embed_onto: DagFact
    var embed_inject: DagFact
    var epsilon: String
    var choice: DagFact


def _declare(d: _DagSession, r: _Rows, name: String, ty: DagType, z: DagExpr, sc: DagExpr, inject: DagFact,
             distinct: DagFact, induct: DagFact, mut budget: Budget) raises NatError -> List[DagFact]:
    # The eight rows of NR1.6, in the caller's transaction.
    var fresh = _Fresh(name)
    var nt = d.import_type(r.nat)
    var zero = d.import_symbol(r.zero)
    var suc = d.import_symbol(r.suc)
    var none = List[DagType]()
    # to := rec z (λn y. s y); from := λx. ε (λn. to n = x).
    var m = fresh.var_(d, nt, "n")
    var w = fresh.var_(d, ty, "y")
    var step = _lams([m, w], _app(sc, [w]))
    var phi = _call(d, r.rec, [ty], [z, step])
    _spend(budget)
    var to = d.define(String(name, ".to"), phi, False).equation()
    var tot = d.import_symbol(String(name, ".to"))
    var xb = fresh.var_(d, ty, "x")
    var mb = fresh.var_(d, nt, "n")
    var pick = _lams([mb], _app(tot, [mb]) == xb)
    var from_body = _lams([xb], _app(d.import_symbol(r.epsilon, [nt]), [pick]))
    _spend(budget)
    var from_ = d.define(String(name, ".from"), from_body, False).equation()
    var fromt = d.import_symbol(String(name, ".from"))
    var root = d.base()
    # Premises in the generic shapes of rows 36, and `least z s` everywhere.
    var x = fresh.fix(d, root, ty, "x")
    var y = fresh.fix(d, x[0], ty, "y")
    var l1 = d.assume(y[0], _call(d, r.least, [ty], [z, sc, x[1]]))
    var l2 = d.assume(l1, _call(d, r.least, [ty], [z, sc, y[1]]))
    var he = d.assume(l2, _app(sc, [x[1]]) == _app(sc, [y[1]]))
    var g_inj = _mp(d, d.use(he, inject, [x[1], y[1]]), [d.hypothesis(he, he)])
    # Each assumption discharged, used or not (`_discharge`): `_export` keeps only those the step uses.
    g_inj = _discharge(d, _discharge(d, _discharge(d, g_inj, he), l2), l1)
    g_inj = _generalize(d, _generalize(d, g_inj, y[0]), x[0])
    x = fresh.fix(d, root, ty, "x")
    l1 = d.assume(x[0], _call(d, r.least, [ty], [z, sc, x[1]]))
    var g_fresh = _generalize(d, _discharge(d, d.use(l1, distinct, [x[1]]), l1), x[0])
    var u = fresh.var_(d, ty, "u")
    var lmotive = _lams([u], _call(d, r.least, [ty], [z, sc, u]))
    var lzero = d.use(root, r.least_zero, [z, sc], [ty])
    x = fresh.fix(d, root, ty, "n")
    var lstep = _generalize(d, d.use(x[0], r.least_suc, [z, sc, x[1]], [ty]), x[0])
    var everywhere = _mp(d, d.use(root, induct, [lmotive]), [lzero, lstep])
    var nb = fresh.var_(d, ty, "n")
    everywhere = d.convert(everywhere, _all([nb], _call(d, r.least, [ty], [z, sc, nb])))
    # to zero = z, and to (suc n) = s (to n).
    var proof = d.eq_trans(_unfold_eq(d, root, to, none, [zero]), d.use(root, r.rec_zero, [z, step], [ty]))
    _spend(budget)
    var to_zero = d.prove_step(String(name, ".to_zero"), proof)
    var nv = fresh.fix(d, d.base(), nt, "n")
    var c = nv[0]
    var nn = nv[1]
    var e1 = _unfold_eq(d, c, to, none, [_app(suc, [nn])])
    var e2 = d.use(c, r.rec_suc, [z, step, nn], [ty])
    var e3 = d.congruence(d.eq_refl(c, sc), [d.eq_sym(_unfold_eq(d, c, to, none, [nn]))])
    _spend(budget)
    var to_suc = d.prove_step(String(name, ".to_suc"), _generalize(d, d.eq_trans(d.eq_trans(e1, e2), e3), c))
    # to (from x) = x, by choice and row 35.
    x = fresh.fix(d, d.base(), ty, "x")
    c = x[0]
    var xv = x[1]
    var reach = _mp(d, d.use(c, r.embed_onto, [z, sc, xv], [ty]), [_at(d, _inst(d, everywhere, [xv]), c)])
    var hn_n = fresh.fix(d, c, nt, "n")
    var hnv = hn_n[1]
    var hn = d.assume(hn_n[0], _app(phi, [hnv]) == xv)
    var dd = hn
    var as_to = d.eq_trans(_unfold_eq(d, dd, to, none, [hnv]), d.hypothesis(hn, dd))
    var mx = fresh.var_(d, nt, "n")
    var pick_x = _lams([mx], _app(tot, [mx]) == xv)
    var chosen = _mp(d, d.use(dd, r.choice, [pick_x, hnv], [nt]), [as_to])
    var from_x = _unfold_eq(d, dd, from_, none, [xv])
    var hole = fresh.var_(d, nt, "m")
    var back = _rewrite(d, d.eq_sym(from_x), hole, _app(tot, [hole]) == xv, chosen)
    # Authored as `to (from x) = x`: the substitution's value is the kernel's side of `from x = ε …`.
    back = d.convert(back, _app(tot, [_app(fromt, [xv])]) == xv)
    var to_from_proof = _exists_elim(d, reach, hn_n[0], hn, back)
    _spend(budget)
    var to_from = d.prove_step(String(name, ".to_from"), _generalize(d, to_from_proof, c))
    # from (to n) = n, by injectivity of to (row 36).
    nv = fresh.fix(d, d.base(), nt, "n")
    c = nv[0]
    nn = nv[1]
    var tn = _app(tot, [nn])
    var ftn = _app(fromt, [tn])
    var same_to = d.use(c, to_from, [tn])
    var as_phi = d.eq_trans(d.eq_sym(_unfold_eq(d, c, to, none, [ftn])),
                            d.eq_trans(same_to, _unfold_eq(d, c, to, none, [nn])))
    var inject_phi = _mp(d, d.use(c, r.embed_inject, [z, sc], [ty]), [_at(d, g_inj, c), _at(d, g_fresh, c)])
    proof = _mp(d, _inst(d, inject_phi, [ftn, nn]), [as_phi])
    _spend(budget)
    var from_to = d.prove_step(String(name, ".from_to"), _generalize(d, proof, c))
    root = d.base()
    # from z = zero.
    var fz = d.congruence(d.eq_refl(root, fromt), [d.eq_sym(d.use(root, to_zero))])
    _spend(budget)
    var from_zero = d.prove_step(String(name, ".from_zero"), d.eq_trans(fz, d.use(root, from_to, [zero])))
    # from (s x) = suc (from x).
    x = fresh.fix(d, d.base(), ty, "x")
    c = x[0]
    xv = x[1]
    var fx_ = _app(fromt, [xv])
    var moved = d.congruence(d.eq_refl(c, sc), [d.eq_sym(d.use(c, to_from, [xv]))])
    var as_suc = d.eq_trans(moved, d.eq_sym(d.use(c, to_suc, [fx_])))
    var applied = d.congruence(d.eq_refl(c, fromt), [as_suc])
    proof = d.eq_trans(applied, d.use(c, from_to, [_app(suc, [fx_])]))
    _spend(budget)
    var from_suc = d.prove_step(String(name, ".from_suc"), _generalize(d, proof, c))
    return [to, from_, to_zero, to_suc, from_to, to_from, from_zero, from_suc]


def nat_bridge(d: _DagSession, nat: NatTheory, name: String, ty: DagType, zero: DagExpr,
                    successor: DagExpr, inject: DagFact, distinct: DagFact, induct: DagFact,
                    mut budget: Budget) raises NatError -> NatBridge:
    """Relate `nat.nat` to a structure with zero, successor, and induction by checked inverse maps, as
    `nat_bridge`.

    Args:
        d: The session holding the natural numbers and the premises.
        nat: The natural numbers, from `build_nat`.
        name: The prefix of the eight declarations.
        ty: The structure's monomorphic type `t`.
        zero: Its closed zero `z: t`.
        successor: Its closed successor `s: t → t`.
        inject: An axiom or theorem stating exactly `∀x y. s x = s y → x = y`.
        distinct: An axiom or theorem stating exactly `∀x. ¬ s x = z`.
        induct: An axiom or theorem stating exactly `∀P. P z → (∀n. P n → P (s n)) → ∀n. P n`.
        budget: The caller's allowance.

    Returns:
        The two maps and their six laws, retained in the session. `to_zero` and `to_suc` rest on no premise,
        `to_from` on induction, the other three on all three.

    Raises:
        NatError: `SHAPE` for a premise with another statement, ill-typed terms, or natural numbers that are not
            this session's rows (`_dag_validated`); `NAME`; `WRONG_KERNEL` for a type, term, premise or row of
            another session; `LIMIT`; `KERNEL` or `LIBRARY` for a refusal. Nothing is declared on failure.
    """
    _dag_validated(d, nat)
    try:
        var probe = Budget(UInt64.MAX)
        _ = dag_type_view(d, ty, probe)
    except e:
        raise _lib(e)
    _spend(budget, 8)
    _check_terms(d, ty, zero, successor, budget)
    # The premises, by statement.
    var fresh = _Fresh(String(name, ".premise"))
    var x = fresh.var_(d, ty, "x")
    var y = fresh.var_(d, ty, "y")
    _premise(d, inject, _all([x, y], _imps([_app(successor, [x]) == _app(successor, [y])], x == y)), "injectivity")
    _premise(d, distinct, _all([x], ~(_app(successor, [x]) == zero)), "distinctness")
    var pp = fresh.var_(d, dag_arrow(ty, d.prop_type()), "P")
    var n1 = fresh.var_(d, ty, "n")
    var n2 = fresh.var_(d, ty, "n")
    var step = _all([n1], _imps([_app(pp, [n1])], _app(pp, [_app(successor, [n1])])))
    var ind = _all([pp], _imps([_app(pp, [zero]), step], _all([n2], _app(pp, [n2]))))
    _premise(d, induct, ind, "induction")
    for suffix in [".to", ".from", ".to_zero", ".to_suc", ".from_to", ".to_from", ".from_zero", ".from_suc"]:
        if _declared(d, String(name, suffix)):
            raise NatError(NatErrorKind.NAME, String(name, suffix, " is already declared"))
    var r = _Rows(nat.get(NatName.NAT).name, nat.get(NatName.ZERO).name, nat.get(NatName.SUC).name,
                  nat.get(NatName.REC).name, nat.get(NatName.LEAST).name, nat.get(NatName.LEAST_ZERO).fact.value(),
                  nat.get(NatName.LEAST_SUC).fact.value(), nat.get(NatName.REC_ZERO).fact.value(),
                  nat.get(NatName.REC_SUC).fact.value(), nat.get(NatName.EMBED_ONTO).fact.value(),
                  nat.get(NatName.EMBED_INJECT).fact.value(), nat.inputs.epsilon, nat.inputs.choice)
    var tx = d.transaction()
    var made: List[DagFact]
    try:
        made = _declare(d, r, name, ty, zero, successor, inject, distinct, induct, budget)
    except error:
        raise _abandon_nat(tx, error^)
    var kept: List[DagFact]
    try:
        kept = tx.commit(facts=made).facts().copy()
    except error:
        # A refused commit discards the scope, or leaves it open when the allowance cannot pay for it.
        raise _abandon_nat(tx, error)
    return NatBridge(kept[0], kept[1], kept[2], kept[3], kept[4], kept[5], kept[6], kept[7])
