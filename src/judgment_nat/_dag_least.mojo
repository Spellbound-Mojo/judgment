"""The least closed predicate and its induction over a proof-DAG session (Definition NR-1, Theorem NR-1).

Discharging is `_export(d, p, frames)`: the session's `discharge` needs the frames between, innermost first, which
each row lists as it makes them. `_open` and `_fold` convert between `least z s x` and its unfolding authored (the
session's `convert`, unfolding `nat.least`): a later `forall_elim` needs the unfolding authored as a universal. Each
row starts from `d.base()` taken anew after each declaration: a frame sees the theory as it was when its base was
taken.
"""
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow,
)
from termbank import Budget
from .errors import NatError
from ._rows import _LEAST, _LEAST_ZERO, _LEAST_SUC, _LEAST_INDUCT
from ._dag_build import _DagBuild
from ._dag_syntax import _all, _app, _at, _discharge, _generalize, _imps, _inst, _lams, _mp


def _export(d: _DagSession, p: DagStep, frames: List[DagFrame]) raises NatError -> DagStep:
    """`k.export`: out of `frames` (innermost first, the first the step's own after weakening), each assumption the
    step uses discharged and each variable it uses generalized."""
    return d.discharge(_at(d, p, frames[0]), frames)


def _unfolding(d: _DagSession, mut b: _DagBuild, ty: DagType, z: DagExpr, sc: DagExpr,
               x: DagExpr) raises NatError -> DagExpr:
    """`∀P. P z → (∀y. P y → P (s y)) → P x`, authored."""
    var pp = b.fresh.var_(d, dag_arrow(ty, d.prop_type()), "P")
    var y = b.fresh.var_(d, ty, "y")
    var step = _all([y], _imps([_app(pp, [y])], _app(pp, [_app(sc, [y])])))
    return _all([pp], _imps([_app(pp, [z]), step], _app(pp, [x])))


def _open(d: _DagSession, mut b: _DagBuild, ty: DagType, z: DagExpr, sc: DagExpr, x: DagExpr, p: DagStep,
          frame: DagFrame) raises NatError -> DagStep:
    """From `least z s x` at `frame`, its unfolding `∀P. P z → (∀y. P y → P (s y)) → P x`."""
    return d.convert(p, _unfolding(d, b, ty, z, sc, x), [b.const(d, _LEAST, [ty])])


def _fold(d: _DagSession, mut b: _DagBuild, ty: DagType, z: DagExpr, sc: DagExpr, x: DagExpr, p: DagStep,
          frame: DagFrame) raises NatError -> DagStep:
    """From the unfolding of `least z s x` at `frame`, `least z s x`."""
    return d.convert(p, b.least(d, ty, z, sc, x), [b.const(d, _LEAST, [ty])])


def _least_elim(d: _DagSession, mut b: _DagBuild, ty: DagType, z: DagExpr, sc: DagExpr, x: DagExpr, p: DagStep,
                motive: DagExpr, base: DagStep, step: DagStep, frame: DagFrame) raises NatError -> DagStep:
    """From `least z s x`, `motive z`, and `∀y. motive y → motive (s y)`, at `frame`, prove `motive x`."""
    return _mp(d, _inst(d, _open(d, b, ty, z, sc, x, p, frame), [motive]), [base, step])


def _least_rows(d: _DagSession, mut b: _DagBuild, mut budget: Budget) raises NatError:
    var t = b.t
    var prop = d.prop_type()
    var tt = dag_arrow(t, t)
    var tp = dag_arrow(t, prop)
    # Row 1: least := λz s x. ∀P. P z → (∀y. P y → P (s y)) → P x.
    var z = b.fresh.fix(d, d.base(), t, "z")
    var f = b.fresh.fix(d, z[0], tt, "s")
    var x = b.fresh.fix(d, f[0], t, "x")
    var pp = b.fresh.fix(d, x[0], tp, "P")
    var zv = z[1]
    var fv = f[1]
    var xv = x[1]
    var pv = pp[1]
    var body = _all([pv], _imps([_app(pv, [zv]), b.step(d, pp[0], t, pv, fv)], _app(pv, [xv])))
    _ = b.define(d, "nat.least", _lams([zv, fv, xv], body), True, budget)
    # Row 2: ∀z s. least z s z.
    z = b.fresh.fix(d, d.base(), t, "z")
    f = b.fresh.fix(d, z[0], tt, "s")
    zv = z[1]
    fv = f[1]
    pp = b.fresh.fix(d, f[0], tp, "P")
    pv = pp[1]
    var h0 = d.assume(pp[0], _app(pv, [zv]))
    var h1 = d.assume(h0, b.step(d, pp[0], t, pv, fv))
    var proof = d.hypothesis(h0, h1)
    proof = _discharge(d, proof, h1)
    proof = _discharge(d, proof, h0)
    proof = _generalize(d, proof, pp[0])
    proof = _fold(d, b, t, zv, fv, zv, proof, f[0])
    _ = b.prove(d, "nat.least_zero", _export(d, proof, [f[0], z[0]]), budget)
    # Row 3: ∀z s y. least z s y → least z s (s y).
    z = b.fresh.fix(d, d.base(), t, "z")
    f = b.fresh.fix(d, z[0], tt, "s")
    var y = b.fresh.fix(d, f[0], t, "y")
    zv = z[1]
    fv = f[1]
    var yv = y[1]
    var hl = d.assume(y[0], b.least(d, t, zv, fv, yv))
    pp = b.fresh.fix(d, hl, tp, "P")
    pv = pp[1]
    h0 = d.assume(pp[0], _app(pv, [zv]))
    h1 = d.assume(h0, b.step(d, pp[0], t, pv, fv))
    var step = d.hypothesis(h1, h1)
    var py = _least_elim(d, b, t, zv, fv, yv, d.hypothesis(hl, h1), pv, d.hypothesis(h0, h1), step, h1)
    proof = _mp(d, _inst(d, step, [yv]), [py])
    proof = _export(d, proof, [h1, h0, pp[0]])
    proof = _fold(d, b, t, zv, fv, _app(fv, [yv]), proof, hl)
    _ = b.prove(d, "nat.least_suc", _export(d, proof, [hl, y[0], f[0], z[0]]), budget)
    # Row 4: ∀z s P. P z → (∀y. P y → P (s y)) → ∀x. least z s x → P x.
    z = b.fresh.fix(d, d.base(), t, "z")
    f = b.fresh.fix(d, z[0], tt, "s")
    pp = b.fresh.fix(d, f[0], tp, "P")
    zv = z[1]
    fv = f[1]
    pv = pp[1]
    h0 = d.assume(pp[0], _app(pv, [zv]))
    h1 = d.assume(h0, b.step(d, pp[0], t, pv, fv))
    x = b.fresh.fix(d, h1, t, "x")
    xv = x[1]
    hl = d.assume(x[0], b.least(d, t, zv, fv, xv))
    proof = _least_elim(d, b, t, zv, fv, xv, d.hypothesis(hl, hl), pv, d.hypothesis(h0, hl), d.hypothesis(h1, hl), hl)
    _ = b.prove(d, "nat.least_induct", _export(d, proof, [hl, x[0], h1, h0, pp[0], f[0], z[0]]), budget)
    # Row 5: ∀z s P. P z → (∀y. least z s y → P y → P (s y)) → ∀x. least z s x → P x.
    z = b.fresh.fix(d, d.base(), t, "z")
    f = b.fresh.fix(d, z[0], tt, "s")
    pp = b.fresh.fix(d, f[0], tp, "P")
    zv = z[1]
    fv = f[1]
    pv = pp[1]
    h0 = d.assume(pp[0], _app(pv, [zv]))
    y = b.fresh.fix(d, h0, t, "y")
    yv = y[1]
    var guarded = _all([yv], _imps([b.least(d, t, zv, fv, yv), _app(pv, [yv])], _app(pv, [_app(fv, [yv])])))
    h1 = d.assume(h0, guarded)
    # P' := λx. least z s x ∧ P x.
    var w = b.fresh.fix(d, h1, t, "w")
    var wv = w[1]
    var both = _lams([wv], b.least(d, t, zv, fv, wv) & _app(pv, [wv]))
    var inner = h1
    var base = d.and_intro(d.use(inner, b.fact(_LEAST_ZERO), [zv, fv], [t]), d.hypothesis(h0, inner))
    y = b.fresh.fix(d, inner, t, "y")
    yv = y[1]
    var hp = d.assume(y[0], _app(both, [yv]))
    # `both y`, authored as the conjunction it reduces to, for `and_left` and `and_right`.
    var both_y = d.convert(d.hypothesis(hp, hp), b.least(d, t, zv, fv, yv) & _app(pv, [yv]))
    var ly = d.and_left(both_y)
    var lsy = _mp(d, d.use(hp, b.fact(_LEAST_SUC), [zv, fv, yv], [t]), [ly])
    var psy = _mp(d, _inst(d, d.hypothesis(h1, hp), [yv]), [ly, d.and_right(both_y)])
    var closed = _export(d, d.and_intro(lsy, psy), [hp, y[0]])
    x = b.fresh.fix(d, inner, t, "x")
    xv = x[1]
    hl = d.assume(x[0], b.least(d, t, zv, fv, xv))
    var all_both = _mp(d, d.use(hl, b.fact(_LEAST_INDUCT), [zv, fv, both], [t]), [base, closed])
    var both_x = _mp(d, _inst(d, all_both, [xv]), [d.hypothesis(hl, hl)])
    proof = d.and_right(d.convert(both_x, b.least(d, t, zv, fv, xv) & _app(pv, [xv])))
    _ = b.prove(d, "nat.least_induct_on", _export(d, proof, [hl, x[0], h1, h0, pp[0], f[0], z[0]]), budget)
