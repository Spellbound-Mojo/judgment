"""Theorem NR-7(2) over a proof-DAG session: the laws of multiplication.

An induction's hypothesis comes from `_DAr.induct` at the row's `_Body`.
"""
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from termbank import Budget
from .errors import NatError
from ._dag_kit import _Body, _DAr
from ._dag_least import _export
from ._dag_syntax import _all, _inst


def _add(d: _DagSession, ar: _DAr, x: DagExpr, y: DagExpr) raises NatError -> DagExpr:
    return ar.op(d, "nat.add", [x, y])


def _mul(d: _DagSession, ar: _DAr, x: DagExpr, y: DagExpr) raises NatError -> DagExpr:
    return ar.op(d, "nat.mult", [x, y])


def _swap4(d: _DagSession, ar: _DAr, c: DagFrame, hole: DagExpr, a: DagExpr, b: DagExpr, x: DagExpr,
           e: DagExpr) raises NatError -> DagStep:
    """`add (add a b) (add x e) = add (add a x) (add b e)`."""
    return ar.chain(d, [
        ar.law(d, c, "nat.add_assoc", [a, b, _add(d, ar, x, e)]),
        ar.under(d, c, hole, _add(d, ar, a, hole), d.eq_sym(ar.law(d, c, "nat.add_assoc", [b, x, e]))),
        ar.under(d, c, hole, _add(d, ar, a, _add(d, ar, hole, e)), ar.law(d, c, "nat.add_comm", [b, x])),
        ar.under(d, c, hole, _add(d, ar, a, hole), ar.law(d, c, "nat.add_assoc", [x, b, e])),
        d.eq_sym(ar.law(d, c, "nat.add_assoc", [a, x, _add(d, ar, b, e)])),
    ])


def _right_dist(d: _DagSession, ar: _DAr, c: DagFrame, hole: DagExpr, a: DagExpr, b: DagExpr,
                n: DagExpr) raises NatError -> DagStep:
    """`mult (add a b) n = add (mult a n) (mult b n)`."""
    return ar.chain(d, [
        ar.law(d, c, "nat.mult_comm", [_add(d, ar, a, b), n]),
        ar.law(d, c, "nat.mult_add", [n, a, b]),
        ar.under(d, c, hole, _add(d, ar, hole, _mul(d, ar, n, b)), ar.law(d, c, "nat.mult_comm", [n, a])),
        ar.under(d, c, hole, _add(d, ar, _mul(d, ar, a, n), hole), ar.law(d, c, "nat.mult_comm", [n, b])),
    ])


def _dag_product_laws(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    var root = d.base()
    var z = ar.zero(d)
    # mult_zero_right: ∀n. mult n zero = zero.
    var ind = ar.induct(d, root, _MultZeroRight(), "n")
    var y = ind.y[1]
    var c = ind.ih
    var step = ar.chain(d, [
        ar.law(d, c, "nat.mult_suc_left", [y, z]),
        ar.law(d, c, "nat.add_zero_right", [_mul(d, ar, y, z)]),
        d.hypothesis(c, c),
    ])
    _ = ar.prove(d, "nat.mult_zero_right", ar.close(d, ind, ar.law(d, root, "nat.mult_zero_left", [z]), step), budget)
    # mult_suc_right: ∀n m. mult n (suc m) = add (mult n m) n.
    root = d.base()
    var m = ar.v(d, root, "m")
    c = m[0]
    var rhs = d.eq_trans(ar.law(d, c, "nat.add_zero_right", [_mul(d, ar, z, m[1])]),
                         ar.law(d, c, "nat.mult_zero_left", [m[1]]))
    var base = ar.gen(d, d.eq_trans(ar.law(d, c, "nat.mult_zero_left", [ar.suc(d, m[1])]), d.eq_sym(rhs)), m[0])
    ind = ar.induct(d, root, _MultSucRight(ar.bv(d, "m")), "n")
    y = ind.y[1]
    m = ar.v(d, ind.ih, "m")
    c = m[0]
    var sy = ar.suc(d, y)
    var sm = ar.suc(d, m[1])
    var ym = _mul(d, ar, y, m[1])
    var hole = ar.bv(d, "h")
    var left = ar.chain(d, [
        ar.law(d, c, "nat.mult_suc_left", [y, sm]),
        ar.under(d, c, hole, _add(d, ar, hole, sm), _inst(d, d.hypothesis(ind.ih, c), [m[1]])),
        ar.law(d, c, "nat.add_assoc", [ym, y, sm]),
        ar.under(d, c, hole, _add(d, ar, ym, hole), ar.law(d, c, "nat.add_suc_right", [y, m[1]])),
        ar.under(d, c, hole, _add(d, ar, ym, ar.suc(d, hole)), ar.law(d, c, "nat.add_comm", [y, m[1]])),
    ])
    var right = ar.chain(d, [
        ar.under(d, c, hole, _add(d, ar, hole, sy), ar.law(d, c, "nat.mult_suc_left", [y, m[1]])),
        ar.law(d, c, "nat.add_assoc", [ym, m[1], sy]),
        ar.under(d, c, hole, _add(d, ar, ym, hole), ar.law(d, c, "nat.add_suc_right", [m[1], y])),
    ])
    step = ar.gen(d, d.eq_trans(left, d.eq_sym(right)), m[0])
    _ = ar.prove(d, "nat.mult_suc_right", ar.close(d, ind, base, step), budget)
    # mult_comm: ∀m n. mult m n = mult n m.
    root = d.base()
    var n = ar.v(d, root, "n")
    c = n[0]
    base = ar.gen(d, d.eq_trans(ar.law(d, c, "nat.mult_zero_left", [n[1]]),
                                d.eq_sym(ar.law(d, c, "nat.mult_zero_right", [n[1]]))), n[0])
    ind = ar.induct(d, root, _MultComm(ar.bv(d, "n")), "m")
    y = ind.y[1]
    n = ar.v(d, ind.ih, "n")
    c = n[0]
    hole = ar.bv(d, "h")
    step = ar.chain(d, [
        ar.law(d, c, "nat.mult_suc_left", [y, n[1]]),
        ar.under(d, c, hole, _add(d, ar, hole, n[1]), _inst(d, d.hypothesis(ind.ih, c), [n[1]])),
        d.eq_sym(ar.law(d, c, "nat.mult_suc_right", [n[1], y])),
    ])
    _ = ar.prove(d, "nat.mult_comm", ar.close(d, ind, base, ar.gen(d, step, n[0])), budget)
    # mult_add: ∀k m n. mult k (add m n) = add (mult k m) (mult k n).
    root = d.base()
    m = ar.v(d, root, "m")
    n = ar.v(d, m[0], "n")
    c = n[0]
    hole = ar.bv(d, "h")
    rhs = ar.chain(d, [
        ar.under(d, c, hole, _add(d, ar, hole, _mul(d, ar, z, n[1])), ar.law(d, c, "nat.mult_zero_left", [m[1]])),
        ar.law(d, c, "nat.add_zero_left", [_mul(d, ar, z, n[1])]),
        ar.law(d, c, "nat.mult_zero_left", [n[1]]),
    ])
    base = _export(d, d.eq_trans(ar.law(d, c, "nat.mult_zero_left", [_add(d, ar, m[1], n[1])]), d.eq_sym(rhs)),
                   [n[0], m[0]])
    ind = ar.induct(d, root, _MultAdd(ar.bv(d, "m"), ar.bv(d, "n")), "k")
    y = ind.y[1]
    m = ar.v(d, ind.ih, "m")
    n = ar.v(d, m[0], "n")
    c = n[0]
    hole = ar.bv(d, "h")
    sy = ar.suc(d, y)
    var mn = _add(d, ar, m[1], n[1])
    left = ar.chain(d, [
        ar.law(d, c, "nat.mult_suc_left", [y, mn]),
        ar.under(d, c, hole, _add(d, ar, hole, mn), _inst(d, d.hypothesis(ind.ih, c), [m[1], n[1]])),
        _swap4(d, ar, c, hole, _mul(d, ar, y, m[1]), _mul(d, ar, y, n[1]), m[1], n[1]),
    ])
    right = ar.chain(d, [
        ar.under(d, c, hole, _add(d, ar, hole, _mul(d, ar, sy, n[1])), ar.law(d, c, "nat.mult_suc_left", [y, m[1]])),
        ar.under(d, c, hole, _add(d, ar, _add(d, ar, _mul(d, ar, y, m[1]), m[1]), hole),
                 ar.law(d, c, "nat.mult_suc_left", [y, n[1]])),
    ])
    step = ar.gen(d, ar.gen(d, d.eq_trans(left, d.eq_sym(right)), n[0]), m[0])
    _ = ar.prove(d, "nat.mult_add", ar.close(d, ind, base, step), budget)
    # mult_assoc: ∀k m n. mult (mult k m) n = mult k (mult m n).
    root = d.base()
    m = ar.v(d, root, "m")
    n = ar.v(d, m[0], "n")
    c = n[0]
    hole = ar.bv(d, "h")
    var lz = d.eq_trans(ar.under(d, c, hole, _mul(d, ar, hole, n[1]), ar.law(d, c, "nat.mult_zero_left", [m[1]])),
                        ar.law(d, c, "nat.mult_zero_left", [n[1]]))
    base = _export(d, d.eq_trans(lz, d.eq_sym(ar.law(d, c, "nat.mult_zero_left", [_mul(d, ar, m[1], n[1])]))),
                   [n[0], m[0]])
    ind = ar.induct(d, root, _MultAssoc(ar.bv(d, "m"), ar.bv(d, "n")), "k")
    y = ind.y[1]
    m = ar.v(d, ind.ih, "m")
    n = ar.v(d, m[0], "n")
    c = n[0]
    hole = ar.bv(d, "h")
    var mn2 = _mul(d, ar, m[1], n[1])
    step = ar.chain(d, [
        ar.under(d, c, hole, _mul(d, ar, hole, n[1]), ar.law(d, c, "nat.mult_suc_left", [y, m[1]])),
        _right_dist(d, ar, c, hole, _mul(d, ar, y, m[1]), m[1], n[1]),
        ar.under(d, c, hole, _add(d, ar, hole, mn2), _inst(d, d.hypothesis(ind.ih, c), [m[1], n[1]])),
        d.eq_sym(ar.law(d, c, "nat.mult_suc_left", [y, mn2])),
    ])
    step = ar.gen(d, ar.gen(d, step, n[0]), m[0])
    _ = ar.prove(d, "nat.mult_assoc", ar.close(d, ind, base, step), budget)


@fieldwise_init
struct _MultZeroRight(_Body):
    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        var z = ar.zero(d)
        return _mul(d, ar, w, z) == z


@fieldwise_init
struct _MultSucRight(_Body):
    var m: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        return _all([self.m], _mul(d, ar, w, ar.suc(d, self.m)) == _add(d, ar, _mul(d, ar, w, self.m), w))


@fieldwise_init
struct _MultComm(_Body):
    var n: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        return _all([self.n], _mul(d, ar, w, self.n) == _mul(d, ar, self.n, w))


@fieldwise_init
struct _MultAdd(_Body):
    var m: DagExpr
    var n: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        var rhs = _add(d, ar, _mul(d, ar, w, self.m), _mul(d, ar, w, self.n))
        return _all([self.m, self.n], _mul(d, ar, w, _add(d, ar, self.m, self.n)) == rhs)


@fieldwise_init
struct _MultAssoc(_Body):
    var m: DagExpr
    var n: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        var lhs = _mul(d, ar, _mul(d, ar, w, self.m), self.n)
        return _all([self.m, self.n], lhs == _mul(d, ar, w, _mul(d, ar, self.m, self.n)))
