"""Theorem NR-7(4) and (5) over a proof-DAG session: the order laws.

`_open` and `_fold` convert between `le x y` (or `lt x y`) and its unfolding authored, by the session's `convert`
unfolding the transparent definitions. Each step's frame is passed explicitly.
"""
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import (
    cases as _cases, contradiction as _contradiction, exists_elim as _exists_elim, exists_intro as _exists_intro, iff_intro as _iff_intro, not_intro as _not_intro,
)
from termbank import Budget
from .errors import NatError
from ._dag_kit import _Body, _DAr
from ._dag_least import _export
from ._dag_syntax import _all, _at, _ex, _inst, _mp
from ._rows import NatName


def _add(d: _DagSession, ar: _DAr, x: DagExpr, y: DagExpr) raises NatError -> DagExpr:
    return ar.op(d, "nat.add", [x, y])


def _le(d: _DagSession, ar: _DAr, x: DagExpr, y: DagExpr) raises NatError -> DagExpr:
    return ar.op(d, "nat.le", [x, y])


def _lt(d: _DagSession, ar: _DAr, x: DagExpr, y: DagExpr) raises NatError -> DagExpr:
    return ar.op(d, "nat.lt", [x, y])


def _open_le(d: _DagSession, mut ar: _DAr, x: DagExpr, y: DagExpr, p: DagStep) raises NatError -> DagStep:
    """From `le x y`, `∃k. y = add x k`."""
    var k = ar.bv(d, "k")
    return d.convert(p, _ex([k], y == _add(d, ar, x, k)), [ar.const(d, "nat.le")])


def _open_lt(d: _DagSession, ar: _DAr, x: DagExpr, y: DagExpr, p: DagStep) raises NatError -> DagStep:
    """From `lt x y`, `le (suc x) y`."""
    return d.convert(p, _le(d, ar, ar.suc(d, x), y), [ar.const(d, "nat.lt")])


def _fold_le(d: _DagSession, ar: _DAr, x: DagExpr, y: DagExpr, p: DagStep) raises NatError -> DagStep:
    return d.convert(p, _le(d, ar, x, y), [ar.const(d, "nat.le")])


def _fold_lt(d: _DagSession, ar: _DAr, x: DagExpr, y: DagExpr, p: DagStep) raises NatError -> DagStep:
    return d.convert(p, _lt(d, ar, x, y), [ar.const(d, "nat.lt")])


def _le_intro(d: _DagSession, mut ar: _DAr, frame: DagFrame, x: DagExpr, y: DagExpr, w: DagExpr,
              p: DagStep) raises NatError -> DagStep:
    """`le x y` from `y = add x w`, at `frame`."""
    var j = ar.bv(d, "k")
    var found = _exists_intro(d, frame, j, y == _add(d, ar, x, j), w, p)
    return _fold_le(d, ar, x, y, found)


def _witness(d: _DagSession, mut ar: _DAr, frame: DagFrame, x: DagExpr,
             y: DagExpr) raises NatError -> Tuple[Tuple[DagFrame, DagExpr], DagFrame]:
    """A variable `w` and the hypothesis `y = add x w`, for eliminating `le x y`."""
    var w = ar.v(d, frame, "w")
    var h = ar.h(d, w[0], y == _add(d, ar, x, w[1]))
    return (w, h)


def _zero_le(d: _DagSession, mut ar: _DAr, frame: DagFrame, n: DagExpr) raises NatError -> DagStep:
    return _le_intro(d, ar, frame, ar.zero(d), n, n, d.eq_sym(ar.law(d, frame, "nat.add_zero_left", [n])))


def _le_suc(d: _DagSession, mut ar: _DAr, frame: DagFrame, x: DagExpr, y: DagExpr,
            p: DagStep) raises NatError -> DagStep:
    """`le (suc x) (suc y)` from `le x y`, at `frame`."""
    var e = _witness(d, ar, frame, x, y)
    var c = e[1]
    var moved = d.eq_trans(ar.cong(d, c, ar.suc_const(d), d.hypothesis(c, c)),
                           d.eq_sym(ar.law(d, c, "nat.add_suc_left", [x, e[0][1]])))
    var found = _le_intro(d, ar, c, ar.suc(d, x), ar.suc(d, y), e[0][1], moved)
    return _exists_elim(d, _open_le(d, ar, x, y, p), e[0][0], e[1], found)


def _dag_order_laws(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    var root = d.base()
    var z = ar.zero(d)
    # le_refl: ∀n. le n n.
    var n = ar.v(d, root, "n")
    var proof = _le_intro(d, ar, n[0], n[1], n[1], z, d.eq_sym(ar.law(d, n[0], "nat.add_zero_right", [n[1]])))
    _ = ar.prove(d, "nat.le_refl", ar.gen(d, proof, n[0]), budget)
    # le_trans: ∀k m n. le k m → le m n → le k n.
    root = d.base()
    var a = ar.v(d, root, "k")
    var m = ar.v(d, a[0], "m")
    n = ar.v(d, m[0], "n")
    var h1 = ar.h(d, n[0], _le(d, ar, a[1], m[1]))
    var h2 = ar.h(d, h1, _le(d, ar, m[1], n[1]))
    var e1 = _witness(d, ar, h2, a[1], m[1])
    var e2 = _witness(d, ar, e1[1], m[1], n[1])
    var c = e2[1]
    var hole = ar.bv(d, "h")
    var reach = ar.chain(d, [
        d.hypothesis(e2[1], c),
        ar.under(d, c, hole, _add(d, ar, hole, e2[0][1]), d.hypothesis(e1[1], c)),
        ar.law(d, c, "nat.add_assoc", [a[1], e1[0][1], e2[0][1]]),
    ])
    proof = _le_intro(d, ar, c, a[1], n[1], _add(d, ar, e1[0][1], e2[0][1]), reach)
    proof = _exists_elim(d, _open_le(d, ar, m[1], n[1], d.hypothesis(h2, e1[1])), e2[0][0], e2[1], proof)
    proof = _exists_elim(d, _open_le(d, ar, a[1], m[1], d.hypothesis(h1, h2)), e1[0][0], e1[1], proof)
    _ = ar.prove(d, "nat.le_trans", _export(d, proof, [h2, h1, n[0], m[0], a[0]]), budget)
    # le_antisym: ∀m n. le m n → le n m → m = n.
    root = d.base()
    m = ar.v(d, root, "m")
    n = ar.v(d, m[0], "n")
    h1 = ar.h(d, n[0], _le(d, ar, m[1], n[1]))
    h2 = ar.h(d, h1, _le(d, ar, n[1], m[1]))
    e1 = _witness(d, ar, h2, m[1], n[1])
    e2 = _witness(d, ar, e1[1], n[1], m[1])
    c = e2[1]
    hole = ar.bv(d, "h")
    var sum = _add(d, ar, e1[0][1], e2[0][1])
    var loop = ar.chain(d, [
        d.hypothesis(e2[1], c),
        ar.under(d, c, hole, _add(d, ar, hole, e2[0][1]), d.hypothesis(e1[1], c)),
        ar.law(d, c, "nat.add_assoc", [m[1], e1[0][1], e2[0][1]]),
    ])
    var cancelled = _mp(d, ar.law(d, c, "nat.add_cancel", [m[1], z, sum]),
                        [d.eq_trans(ar.law(d, c, "nat.add_zero_right", [m[1]]), loop)])
    var none = _mp(d, ar.law(d, c, "nat.add_eq_zero", [e1[0][1], e2[0][1]]), [d.eq_sym(cancelled)])
    var same = ar.chain(d, [
        d.hypothesis(e1[1], c),
        ar.under(d, c, hole, _add(d, ar, m[1], hole), none),
        ar.law(d, c, "nat.add_zero_right", [m[1]]),
    ])
    proof = d.eq_sym(same)
    proof = _exists_elim(d, _open_le(d, ar, n[1], m[1], d.hypothesis(h2, e1[1])), e2[0][0], e2[1], proof)
    proof = _exists_elim(d, _open_le(d, ar, m[1], n[1], d.hypothesis(h1, h2)), e1[0][0], e1[1], proof)
    _ = ar.prove(d, "nat.le_antisym", _export(d, proof, [h2, h1, n[0], m[0]]), budget)
    _total(d, ar, budget)
    _strict(d, ar, budget)


def _total(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    """le_total, by induction on m with cases on n; then zero_le."""
    var root = d.base()
    var z = ar.zero(d)
    var n = ar.v(d, root, "n")
    var base = ar.gen(d, d.or_left(_zero_le(d, ar, n[0], n[1]), _le(d, ar, n[1], z)), n[0])
    var ind = ar.induct(d, root, _LeTotal(ar.bv(d, "n")), "m")
    var y = ind.y[1]
    n = ar.v(d, ind.ih, "n")
    var c = n[0]
    var sy = ar.suc(d, y)
    var split = ar.nat_row(d, c, NatName.CASES, [n[1]])
    var hl = ar.h(d, c, n[1] == z)
    var hole = ar.bv(d, "h")
    var low = ar.rewrite(d, d.eq_sym(d.hypothesis(hl, hl)), hole, _le(d, ar, hole, sy), _zero_le(d, ar, hl, sy))
    var left = d.or_right(_le(d, ar, sy, n[1]), low)
    var kk = ar.bv(d, "k")
    var hr = ar.h(d, c, _ex([kk], n[1] == ar.suc(d, kk)))
    var j = ar.v(d, hr, "k")
    var hk = ar.h(d, j[0], n[1] == ar.suc(d, j[1]))
    var dd = hk
    var back = d.eq_sym(d.hypothesis(hk, dd))
    var inner = _inst(d, d.hypothesis(ind.ih, dd), [j[1]])
    var a1 = ar.h(d, dd, _le(d, ar, y, j[1]))
    var up = ar.rewrite(d, _at(d, back, a1), hole, _le(d, ar, sy, hole),
                        _le_suc(d, ar, a1, y, j[1], d.hypothesis(a1, a1)))
    var r1 = d.or_left(up, _le(d, ar, n[1], sy))
    var a2 = ar.h(d, dd, _le(d, ar, j[1], y))
    var down = ar.rewrite(d, _at(d, back, a2), hole, _le(d, ar, hole, sy),
                          _le_suc(d, ar, a2, j[1], y, d.hypothesis(a2, a2)))
    var r2 = d.or_right(_le(d, ar, sy, n[1]), down)
    var right = _exists_elim(d, d.hypothesis(hr, hr), j[0], hk, _cases(d, inner, a1, r1, a2, r2))
    var step = _cases(d, split, hl, left, hr, right)
    _ = ar.prove(d, "nat.le_total", ar.close(d, ind, base, ar.gen(d, step, n[0])), budget)
    root = d.base()
    n = ar.v(d, root, "n")
    _ = ar.prove(d, "nat.zero_le", ar.gen(d, _zero_le(d, ar, n[0], n[1]), n[0]), budget)


def _strict(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    var root = d.base()
    var z = ar.zero(d)
    # not_lt_zero: ∀n. ¬ lt n zero.
    var n = ar.v(d, root, "n")
    var h = ar.h(d, n[0], _lt(d, ar, n[1], z))
    var sn = ar.suc(d, n[1])
    var opened = _open_le(d, ar, sn, z, _open_lt(d, ar, n[1], z, d.hypothesis(h, h)))
    var e = _witness(d, ar, h, sn, z)
    var c = e[1]
    var bad = d.eq_sym(d.eq_trans(d.hypothesis(e[1], c), ar.law(d, c, "nat.add_suc_left", [n[1], e[0][1]])))
    var absurd = _contradiction(d, ar.nat_row(d, c, NatName.SUC_NE_ZERO, [_add(d, ar, n[1], e[0][1])]), bad)
    var proof = _not_intro(d, h, _exists_elim(d, opened, e[0][0], e[1], absurd))
    _ = ar.prove(d, "nat.not_lt_zero", ar.gen(d, proof, n[0]), budget)
    # lt_suc: ∀n. lt n (suc n).
    root = d.base()
    n = ar.v(d, root, "n")
    sn = ar.suc(d, n[1])
    proof = _fold_lt(d, ar, n[1], sn, ar.law(d, n[0], "nat.le_refl", [sn]))
    _ = ar.prove(d, "nat.lt_suc", ar.gen(d, proof, n[0]), budget)
    # lt_irrefl: ∀n. ¬ lt n n.
    root = d.base()
    n = ar.v(d, root, "n")
    sn = ar.suc(d, n[1])
    h = ar.h(d, n[0], _lt(d, ar, n[1], n[1]))
    opened = _open_le(d, ar, sn, n[1], _open_lt(d, ar, n[1], n[1], d.hypothesis(h, h)))
    e = _witness(d, ar, h, sn, n[1])
    c = e[1]
    var loop = ar.chain(d, [
        ar.law(d, c, "nat.add_zero_right", [n[1]]),
        d.hypothesis(e[1], c),
        ar.law(d, c, "nat.add_suc_left", [n[1], e[0][1]]),
        d.eq_sym(ar.law(d, c, "nat.add_suc_right", [n[1], e[0][1]])),
    ])
    var zero_suc = _mp(d, ar.law(d, c, "nat.add_cancel", [n[1], z, ar.suc(d, e[0][1])]), [loop])
    absurd = _contradiction(d, ar.nat_row(d, c, NatName.SUC_NE_ZERO, [e[0][1]]), d.eq_sym(zero_suc))
    proof = _not_intro(d, h, _exists_elim(d, opened, e[0][0], e[1], absurd))
    _ = ar.prove(d, "nat.lt_irrefl", ar.gen(d, proof, n[0]), budget)
    _lt_iff(d, ar, budget)


def _lt_iff(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    """lt_iff: ∀m n. lt m n ↔ le m n ∧ ¬ m = n."""
    var root = d.base()
    var z = ar.zero(d)
    var m = ar.v(d, root, "m")
    var n = ar.v(d, m[0], "n")
    var top = n[0]
    var sm = ar.suc(d, m[1])
    var both = _le(d, ar, m[1], n[1]) & ~(m[1] == n[1])
    # Forward.
    var h = ar.h(d, top, _lt(d, ar, m[1], n[1]))
    var opened = _open_le(d, ar, sm, n[1], _open_lt(d, ar, m[1], n[1], d.hypothesis(h, h)))
    var e = _witness(d, ar, h, sm, n[1])
    var c = e[1]
    var moved = ar.chain(d, [
        d.hypothesis(e[1], c),
        ar.law(d, c, "nat.add_suc_left", [m[1], e[0][1]]),
        d.eq_sym(ar.law(d, c, "nat.add_suc_right", [m[1], e[0][1]])),
    ])
    var le = _exists_elim(d, opened, e[0][0], e[1], _le_intro(d, ar, c, m[1], n[1], ar.suc(d, e[0][1]), moved))
    var he = ar.h(d, h, m[1] == n[1])
    var hole = ar.bv(d, "h")
    var self_lt = ar.rewrite(d, d.hypothesis(he, he), hole, _lt(d, ar, hole, n[1]), d.hypothesis(h, he))
    var ne = _not_intro(d, he, _contradiction(d, ar.law(d, he, "nat.lt_irrefl", [n[1]]), self_lt))
    var forward = ar.dis(d, d.and_intro(le, ne), h)
    # Backward.
    var hb = ar.h(d, top, both)
    var conj = d.hypothesis(hb, hb)
    var e2 = _witness(d, ar, hb, m[1], n[1])
    c = e2[1]
    var w = e2[0]
    var split = ar.nat_row(d, c, NatName.CASES, [w[1]])
    var hz = ar.h(d, c, w[1] == z)
    var same = ar.chain(d, [
        d.hypothesis(e2[1], hz),
        ar.under(d, hz, hole, _add(d, ar, m[1], hole), d.hypothesis(hz, hz)),
        ar.law(d, hz, "nat.add_zero_right", [m[1]]),
    ])
    var left = d.false_elim(_contradiction(d, _at(d, d.and_right(conj), hz), d.eq_sym(same)), _lt(d, ar, m[1], n[1]))
    var jj = ar.bv(d, "j")
    var hs = ar.h(d, c, _ex([jj], w[1] == ar.suc(d, jj)))
    var j = ar.v(d, hs, "j")
    var hj = ar.h(d, j[0], w[1] == ar.suc(d, j[1]))
    var dd = hj
    var shifted = ar.chain(d, [
        d.hypothesis(e2[1], dd),
        ar.under(d, dd, hole, _add(d, ar, m[1], hole), d.hypothesis(hj, dd)),
        ar.law(d, dd, "nat.add_suc_right", [m[1], j[1]]),
        d.eq_sym(ar.law(d, dd, "nat.add_suc_left", [m[1], j[1]])),
    ])
    var lt = _fold_lt(d, ar, m[1], n[1], _le_intro(d, ar, dd, sm, n[1], j[1], shifted))
    var right = _exists_elim(d, d.hypothesis(hs, hs), j[0], hj, lt)
    var back = _exists_elim(d, _open_le(d, ar, m[1], n[1], d.and_left(conj)), w[0], e2[1],
                            _cases(d, split, hz, left, hs, right))
    var backward = ar.dis(d, back, hb)
    _ = ar.prove(d, "nat.lt_iff", _export(d, _iff_intro(d, forward, backward), [n[0], m[0]]), budget)


@fieldwise_init
struct _LeTotal(_Body):
    var n: DagExpr

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        return _all([self.n], _le(d, ar, w, self.n) | _le(d, ar, self.n, w))
