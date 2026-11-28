"""Theorem NR-7(1) and (3) over a proof-DAG session: the laws of addition and truncated subtraction.

An induction's hypothesis and goal come from `_DAr.induct`.
"""
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import cases as _cases, contradiction as _contradiction, exists_elim as _exists_elim
from termbank import Budget
from .errors import NatError
from ._dag_kit import _Body, _DAr
from ._dag_least import _export
from ._dag_syntax import _all, _ex, _imps, _inst, _mp
from ._rows import NatName


def _add(d: _DagSession, ar: _DAr, x: DagExpr, y: DagExpr) raises NatError -> DagExpr:
    return ar.op(d, "nat.add", [x, y])


def _dag_sum_laws(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    _add_zero_right(d, ar, budget)
    _add_suc_right(d, ar, budget)
    _add_comm(d, ar, budget)
    _add_assoc(d, ar, budget)
    _add_cancel(d, ar, budget)
    _add_eq_zero(d, ar, budget)


def _add_zero_right(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    """∀n. add n zero = n."""
    var root = d.base()
    var z = ar.zero(d)
    var ind = ar.induct(d, root, _AddZeroRight(), "n")
    var c = ind.ih
    var y = ind.y[1]
    var step = d.eq_trans(ar.law(d, c, "nat.add_suc_left", [y, z]), ar.cong(d, c, ar.suc_const(d), d.hypothesis(c, c)))
    var all = ar.close(d, ind, ar.law(d, root, "nat.add_zero_left", [z]), step)
    _ = ar.prove(d, "nat.add_zero_right", all, budget)


def _add_suc_right(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    """∀n m. add n (suc m) = suc (add n m), by induction on n."""
    var root = d.base()
    var suc = ar.suc_const(d)
    var m = ar.v(d, root, "m")
    var e1 = ar.law(d, m[0], "nat.add_zero_left", [ar.suc(d, m[1])])
    var e2 = ar.cong(d, m[0], suc, ar.law(d, m[0], "nat.add_zero_left", [m[1]]))
    var base = ar.gen(d, d.eq_trans(e1, d.eq_sym(e2)), m[0])
    var ind = ar.induct(d, root, _AddSucRight(ar.bv(d, "m")), "n")
    var y = ind.y[1]
    m = ar.v(d, ind.ih, "m")
    var c = m[0]
    var step = ar.chain(d, [
        ar.law(d, c, "nat.add_suc_left", [y, ar.suc(d, m[1])]),
        ar.cong(d, c, suc, _inst(d, d.hypothesis(ind.ih, c), [m[1]])),
        ar.cong(d, c, suc, d.eq_sym(ar.law(d, c, "nat.add_suc_left", [y, m[1]]))),
    ])
    _ = ar.prove(d, "nat.add_suc_right", ar.close(d, ind, base, ar.gen(d, step, m[0])), budget)


def _add_comm(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    """∀m n. add m n = add n m, by induction on m."""
    var root = d.base()
    var suc = ar.suc_const(d)
    var x = ar.v(d, root, "n")
    var base = ar.gen(d, d.eq_trans(ar.law(d, x[0], "nat.add_zero_left", [x[1]]),
                                    d.eq_sym(ar.law(d, x[0], "nat.add_zero_right", [x[1]]))), x[0])
    var ind = ar.induct(d, root, _AddComm(ar.bv(d, "n")), "m")
    var y = ind.y[1]
    x = ar.v(d, ind.ih, "n")
    var c = x[0]
    var step = ar.chain(d, [
        ar.law(d, c, "nat.add_suc_left", [y, x[1]]),
        ar.cong(d, c, suc, _inst(d, d.hypothesis(ind.ih, c), [x[1]])),
        d.eq_sym(ar.law(d, c, "nat.add_suc_right", [x[1], y])),
    ])
    _ = ar.prove(d, "nat.add_comm", ar.close(d, ind, base, ar.gen(d, step, x[0])), budget)


def _add_assoc(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    """∀k m n. add (add k m) n = add k (add m n), by induction on k."""
    var root = d.base()
    var suc = ar.suc_const(d)
    var m = ar.v(d, root, "m")
    var n = ar.v(d, m[0], "n")
    var c = n[0]
    var hole = ar.bv(d, "x")
    var e1 = ar.under(d, c, hole, _add(d, ar, hole, n[1]), ar.law(d, c, "nat.add_zero_left", [m[1]]))
    var e2 = ar.law(d, c, "nat.add_zero_left", [_add(d, ar, m[1], n[1])])
    var base = _export(d, d.eq_trans(e1, d.eq_sym(e2)), [n[0], m[0]])
    var ind = ar.induct(d, root, _AddAssoc(ar.bv(d, "m"), ar.bv(d, "n")), "k")
    var y = ind.y[1]
    m = ar.v(d, ind.ih, "m")
    n = ar.v(d, m[0], "n")
    c = n[0]
    hole = ar.bv(d, "x")
    var step = ar.chain(d, [
        ar.under(d, c, hole, _add(d, ar, hole, n[1]), ar.law(d, c, "nat.add_suc_left", [y, m[1]])),
        ar.law(d, c, "nat.add_suc_left", [_add(d, ar, y, m[1]), n[1]]),
        ar.cong(d, c, suc, _inst(d, d.hypothesis(ind.ih, c), [m[1], n[1]])),
        d.eq_sym(ar.law(d, c, "nat.add_suc_left", [y, _add(d, ar, m[1], n[1])])),
    ])
    step = ar.gen(d, ar.gen(d, step, n[0]), m[0])
    _ = ar.prove(d, "nat.add_assoc", ar.close(d, ind, base, step), budget)


def _add_cancel(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    """∀k m n. add k m = add k n → m = n, by induction on k."""
    var root = d.base()
    var z = ar.zero(d)
    var m = ar.v(d, root, "m")
    var n = ar.v(d, m[0], "n")
    var e = ar.h(d, n[0], _add(d, ar, z, m[1]) == _add(d, ar, z, n[1]))
    var c = e
    var base = ar.chain(d, [d.eq_sym(ar.law(d, c, "nat.add_zero_left", [m[1]])), d.hypothesis(e, c),
                            ar.law(d, c, "nat.add_zero_left", [n[1]])])
    base = _export(d, base, [e, n[0], m[0]])
    var ind = ar.induct(d, root, _AddCancel(ar.bv(d, "m"), ar.bv(d, "n")), "k")
    var y = ind.y[1]
    m = ar.v(d, ind.ih, "m")
    n = ar.v(d, m[0], "n")
    var sy = ar.suc(d, y)
    e = ar.h(d, n[0], _add(d, ar, sy, m[1]) == _add(d, ar, sy, n[1]))
    c = e
    var sucs = ar.chain(d, [d.eq_sym(ar.law(d, c, "nat.add_suc_left", [y, m[1]])), d.hypothesis(e, c),
                            ar.law(d, c, "nat.add_suc_left", [y, n[1]])])
    var inner = _mp(d, ar.nat_row(d, c, NatName.SUC_INJECT, [_add(d, ar, y, m[1]), _add(d, ar, y, n[1])]), [sucs])
    var step = _mp(d, _inst(d, d.hypothesis(ind.ih, c), [m[1], n[1]]), [inner])
    step = ar.gen(d, ar.gen(d, ar.dis(d, step, e), n[0]), m[0])
    _ = ar.prove(d, "nat.add_cancel", ar.close(d, ind, base, step), budget)


def _add_eq_zero(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    """∀m n. add m n = zero → m = zero, by cases on m."""
    var root = d.base()
    var z = ar.zero(d)
    var m = ar.v(d, root, "m")
    var n = ar.v(d, m[0], "n")
    var e = ar.h(d, n[0], _add(d, ar, m[1], n[1]) == z)
    var c = e
    var split = ar.nat_row(d, c, NatName.CASES, [m[1]])
    var hl = ar.h(d, c, m[1] == z)
    var left = d.hypothesis(hl, hl)
    var kk = ar.bv(d, "k")
    var hr = ar.h(d, c, _ex([kk], m[1] == ar.suc(d, kk)))
    var j = ar.v(d, hr, "k")
    var hk = ar.h(d, j[0], m[1] == ar.suc(d, j[1]))
    var dd = hk
    var hole = ar.bv(d, "x")
    var to_suc = d.eq_trans(ar.under(d, dd, hole, _add(d, ar, hole, n[1]), d.hypothesis(hk, dd)),
                            ar.law(d, dd, "nat.add_suc_left", [j[1], n[1]]))
    var bad = d.eq_trans(d.eq_sym(to_suc), d.hypothesis(e, dd))
    var absurd = _contradiction(d, ar.nat_row(d, dd, NatName.SUC_NE_ZERO, [_add(d, ar, j[1], n[1])]), bad)
    var right = _exists_elim(d, d.hypothesis(hr, hr), j[0], hk, d.false_elim(absurd, m[1] == z))
    var proof = _cases(d, split, hl, left, hr, right)
    _ = ar.prove(d, "nat.add_eq_zero", _export(d, proof, [e, n[0], m[0]]), budget)


def _dag_sub_laws(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    var root = d.base()
    var z = ar.zero(d)
    var pred = ar.const(d, "nat.pred")
    # sub_add: ∀m n. sub (add m n) n = m, from ∀n m by induction on n.
    var m = ar.v(d, root, "m")
    var c = m[0]
    var base = d.eq_trans(ar.law(d, c, "nat.sub.zero", [_add(d, ar, m[1], z)]),
                          ar.law(d, c, "nat.add_zero_right", [m[1]]))
    base = ar.gen(d, base, m[0])
    var ind = ar.induct(d, root, _SubAdd(ar.bv(d, "m")), "n")
    var y = ind.y[1]
    m = ar.v(d, ind.ih, "m")
    c = m[0]
    var sy = ar.suc(d, y)
    var moved = d.eq_trans(ar.law(d, c, "nat.add_suc_right", [m[1], y]),
                           d.eq_sym(ar.law(d, c, "nat.add_suc_left", [m[1], y])))
    var hole = ar.bv(d, "x")
    var step = ar.chain(d, [
        ar.law(d, c, "nat.sub.suc", [_add(d, ar, m[1], sy), y]),
        ar.under(d, c, hole, _app1(pred, ar.op(d, "nat.sub", [hole, y])), moved),
        ar.cong(d, c, pred, _inst(d, d.hypothesis(ind.ih, c), [ar.suc(d, m[1])])),
        ar.law(d, c, "nat.pred.suc", [m[1]]),
    ])
    var all = ar.close(d, ind, base, ar.gen(d, step, m[0]))
    m = ar.v(d, root, "m")
    var n = ar.v(d, m[0], "n")
    _ = ar.prove(d, "nat.sub_add", _export(d, _inst(d, all, [n[1], m[1]]), [n[0], m[0]]), budget)
    # sub_self: ∀n. sub n n = zero.
    root = d.base()
    n = ar.v(d, root, "n")
    c = n[0]
    hole = ar.bv(d, "x")
    var shift = ar.under(d, c, hole, ar.op(d, "nat.sub", [hole, n[1]]), ar.law(d, c, "nat.add_zero_left", [n[1]]))
    var proof = d.eq_trans(d.eq_sym(shift), ar.law(d, c, "nat.sub_add", [z, n[1]]))
    _ = ar.prove(d, "nat.sub_self", ar.gen(d, proof, n[0]), budget)
    # zero_sub: ∀n. sub zero n = zero, by induction.
    root = d.base()
    var indz = ar.induct(d, root, _ZeroSub(), "n")
    c = indz.ih
    var stepz = ar.chain(d, [
        ar.law(d, c, "nat.sub.suc", [z, indz.y[1]]),
        ar.cong(d, c, pred, d.hypothesis(c, c)),
        ar.law(d, c, "nat.pred.zero", []),
    ])
    var basez = ar.law(d, root, "nat.sub.zero", [z])
    _ = ar.prove(d, "nat.zero_sub", ar.close(d, indz, basez, stepz), budget)


def _app1(f: DagExpr, x: DagExpr) raises NatError -> DagExpr:
    return f(x)


@fieldwise_init
struct _AddZeroRight(_Body):
    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        return _add(d, ar, w, ar.zero(d)) == w


@fieldwise_init
struct _AddSucRight(_Body):
    var m: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        return _all([self.m], _add(d, ar, w, ar.suc(d, self.m)) == ar.suc(d, _add(d, ar, w, self.m)))


@fieldwise_init
struct _AddComm(_Body):
    var n: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        return _all([self.n], _add(d, ar, w, self.n) == _add(d, ar, self.n, w))


@fieldwise_init
struct _AddAssoc(_Body):
    var m: DagExpr
    var n: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        var lhs = _add(d, ar, _add(d, ar, w, self.m), self.n)
        return _all([self.m, self.n], lhs == _add(d, ar, w, _add(d, ar, self.m, self.n)))


@fieldwise_init
struct _AddCancel(_Body):
    var m: DagExpr
    var n: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        return _all([self.m, self.n], _imps([_add(d, ar, w, self.m) == _add(d, ar, w, self.n)], self.m == self.n))


@fieldwise_init
struct _SubAdd(_Body):
    var m: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        return _all([self.m], ar.op(d, "nat.sub", [_add(d, ar, self.m, w), w]) == self.m)


@fieldwise_init
struct _ZeroSub(_Body):
    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        var z = ar.zero(d)
        return ar.op(d, "nat.sub", [z, w]) == z
