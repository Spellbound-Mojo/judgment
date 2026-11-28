"""Recursion on `nat.nat` and categoricity over a proof-DAG session (Definition NR-5, Theorems NR-4 and
NR-5).

`_export` uses the frames listed as they are made, each proof from a fresh base frame; a
predicate applied (`motive x`, `Q m`) is assumed, or converted to, the statement it reduces to, authored, before a rule
reads it; a row whose proof ends in a rewrite or an equation chain is converted to its statement authored before it is
declared; a predicate's binder is a bound variable.
"""
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow,
)
from judgment_shell import (
    cases as _cases, contradiction as _contradiction, exists_elim as _exists_elim, exists_intro as _exists_intro, funext_of as _funext_of,
)
from termbank import Budget
from .errors import NatError
from ._rows import (
    _CASES, _INDUCT, _LEAST_INDUCT, _LEAST_NAT, _LEAST_SUC, _LEAST_ZERO, _NAT, _REC, _REC_SUC, _REC_ZERO, _RECURSOR,
    _RECURSOR_SUC, _RECURSOR_UNIQUE, _RECURSOR_ZERO, _SUC, _SUC_INJECT, _SUC_NE_ZERO, _ZERO, _EMBED_LEAST,
)
from ._dag_build import _DagBuild
from ._dag_graph import _DG
from ._dag_least import _export
from ._dag_recursor import _DRec
from ._dag_syntax import _all, _app, _arrows, _call, _discharge, _ex, _generalize, _imps, _inst, _lams, _mp, _rewrite, _unfold_eq


@fieldwise_init
struct _DN(ImplicitlyCopyable):
    """`nat.nat` with its zero and successor."""

    var nat: DagType
    var zero: DagExpr
    var suc: DagExpr


def _n(d: _DagSession, b: _DagBuild) raises NatError -> _DN:
    return _DN(b.type_(b.name(_NAT)), b.const(d, _ZERO), b.const(d, _SUC))


def _premises(d: _DagSession, mut b: _DagBuild, n: _DN, ctx: DagFrame) raises NatError -> Tuple[DagStep, DagStep]:
    """`Inj(zero, suc)` and `Fresh(zero, suc)` from rows 25 and 26, ignoring their `least` premises."""
    var x = b.fresh.fix(d, ctx, n.nat, "x")
    var y = b.fresh.fix(d, x[0], n.nat, "y")
    var xv = x[1]
    var yv = y[1]
    var l1 = d.assume(y[0], b.least(d, n.nat, n.zero, n.suc, xv))
    var l2 = d.assume(l1, b.least(d, n.nat, n.zero, n.suc, yv))
    var he = d.assume(l2, _app(n.suc, [xv]) == _app(n.suc, [yv]))
    var inj = _mp(d, d.use(he, b.fact(_SUC_INJECT), [xv, yv]), [d.hypothesis(he, he)])
    inj = _discharge(d, _discharge(d, _discharge(d, inj, he), l2), l1)
    inj = _generalize(d, _generalize(d, inj, y[0]), x[0])
    x = b.fresh.fix(d, ctx, n.nat, "x")
    xv = x[1]
    l1 = d.assume(x[0], b.least(d, n.nat, n.zero, n.suc, xv))
    var fresh = _discharge(d, d.use(l1, b.fact(_SUC_NE_ZERO), [xv]), l1)
    fresh = _generalize(d, fresh, x[0])
    return (inj, fresh)


def _rec_value(d: _DagSession, a: DagType, av: DagExpr, fv: DagExpr, x: DagExpr) raises NatError -> DagExpr:
    """`rec a f x`."""
    return _call(d, "nat.rec", [a], [av, fv, x])


def _rec_rows(d: _DagSession, mut b: _DagBuild, mut budget: Budget) raises NatError:
    var a = b.a
    var n = _n(d, b)
    # Row 30: rec := λa f. recursor[nat, α] zero suc a f, opaque.
    var base = b.fresh.var_(d, a, "a")
    var f = b.fresh.var_(d, _arrows([n.nat, a], a), "f")
    var body = _lams([base, f], _call(d, b.name(_RECURSOR), [n.nat, a], [n.zero, n.suc, base, f]))
    _ = b.define(d, "nat.rec", body, False, budget)
    _rec_equations(d, b, n, budget)
    _embed_rows(d, b, n, budget)


def _rec_equations(d: _DagSession, mut b: _DagBuild, n: _DN, mut budget: Budget) raises NatError:
    var a = b.a
    var root = d.base()
    var base = b.fresh.fix(d, root, a, "a")
    var f = b.fresh.fix(d, base[0], _arrows([n.nat, a], a), "f")
    var c = f[0]
    var av = base[1]
    var fv = f[1]
    var p = _premises(d, b, n, c)
    var r = _DRec(_DG(n.nat, a, n.zero, n.suc, av, fv), p[0], p[1])
    # Row 31: ∀a f. rec a f zero = a.
    var proof = d.eq_trans(_unfold_eq(d, c, b.fact(_REC), [a], [av, fv, n.zero]), r.premised(d, b, c, _RECURSOR_ZERO, [av, fv]))
    proof = d.convert(proof, _rec_value(d, a, av, fv, n.zero) == av)
    _ = b.prove(d, "nat.rec_zero", _export(d, proof, [f[0], base[0]]), budget)
    # Row 32: ∀a f n. rec a f (suc n) = f n (rec a f n).
    root = d.base()
    base = b.fresh.fix(d, root, a, "a")
    f = b.fresh.fix(d, base[0], _arrows([n.nat, a], a), "f")
    c = f[0]
    av = base[1]
    fv = f[1]
    p = _premises(d, b, n, c)
    r = _DRec(_DG(n.nat, a, n.zero, n.suc, av, fv), p[0], p[1])
    var x = b.fresh.fix(d, c, n.nat, "n")
    var xv = x[1]
    var dd = x[0]
    var sx = _app(n.suc, [xv])
    var e1 = _unfold_eq(d, dd, b.fact(_REC), [a], [av, fv, sx])
    var e2 = _mp(d, r.premised(d, b, dd, _RECURSOR_SUC, [av, fv, xv]), [d.use(dd, b.fact(_LEAST_NAT), [xv])])
    var e3 = d.congruence(d.eq_refl(dd, _app(fv, [xv])), [d.eq_sym(_unfold_eq(d, dd, b.fact(_REC), [a], [av, fv, xv]))])
    proof = d.eq_trans(d.eq_trans(e1, e2), e3)
    proof = d.convert(proof, _rec_value(d, a, av, fv, sx) == _app(fv, [xv, _rec_value(d, a, av, fv, xv)]))
    _ = b.prove(d, "nat.rec_suc", _export(d, proof, [x[0], f[0], base[0]]), budget)
    # Row 33: ∀a f h. h zero = a → (∀n. h (suc n) = f n (h n)) → h = rec a f.
    root = d.base()
    base = b.fresh.fix(d, root, a, "a")
    f = b.fresh.fix(d, base[0], _arrows([n.nat, a], a), "f")
    c = f[0]
    av = base[1]
    fv = f[1]
    p = _premises(d, b, n, c)
    r = _DRec(_DG(n.nat, a, n.zero, n.suc, av, fv), p[0], p[1])
    var h = b.fresh.fix(d, c, dag_arrow(n.nat, a), "h")
    var hv = h[1]
    var hz = d.assume(h[0], _app(hv, [n.zero]) == av)
    var y0 = b.fresh.var_(d, n.nat, "n")
    var hs = d.assume(hz, _all([y0], _app(hv, [_app(n.suc, [y0])]) == _app(fv, [y0, _app(hv, [y0])])))
    var ch = hs
    var y = b.fresh.fix(d, ch, n.nat, "x")
    var yv = y[1]
    var l = d.assume(y[0], b.least(d, n.nat, n.zero, n.suc, yv))
    var guarded = _discharge(d, _inst(d, d.hypothesis(hs, l), [yv]), l)
    guarded = _generalize(d, guarded, y[0])
    var unique = _mp(d, r.premised(d, b, ch, _RECURSOR_UNIQUE, [av, fv, hv]), [d.hypothesis(hz, ch), guarded])
    x = b.fresh.fix(d, ch, n.nat, "n")
    xv = x[1]
    dd = x[0]
    var pointwise = _mp(d, _inst(d, unique, [xv]), [d.use(dd, b.fact(_LEAST_NAT), [xv])])
    pointwise = d.eq_trans(pointwise, d.eq_sym(_unfold_eq(d, dd, b.fact(_REC), [a], [av, fv, xv])))
    var recf = _call(d, "nat.rec", [a], [av, fv])
    pointwise = d.convert(pointwise, _app(hv, [xv]) == _app(recf, [xv]))
    proof = _funext_of(d, b.inputs.funext, [n.nat, a], hv, recf, dd, pointwise)
    _ = b.prove(d, "nat.rec_unique", _export(d, proof, [hs, hz, h[0], f[0], base[0]]), budget)


@fieldwise_init
struct _DEmbed(Copyable, Movable):
    """The map `φ = rec[τ] z (λn y. s y)` for variables `z s` at the carrier `nat.t`, the frame after them, and
    their frames innermost first."""

    var t: DagType
    var z: DagExpr
    var sc: DagExpr
    var phi: DagExpr
    var step: DagExpr
    var ctx: DagFrame
    var frames: List[DagFrame]

    def at(self, x: DagExpr) raises NatError -> DagExpr:
        return _app(self.phi, [x])

    def zero(self, d: _DagSession, b: _DagBuild, ctx: DagFrame) raises NatError -> DagStep:
        """`φ zero = z`."""
        return d.use(ctx, b.fact(_REC_ZERO), [self.z, self.step], [self.t])

    def suc(self, d: _DagSession, b: _DagBuild, ctx: DagFrame, x: DagExpr) raises NatError -> DagStep:
        """`φ (suc x) = s (φ x)`."""
        return d.use(ctx, b.fact(_REC_SUC), [self.z, self.step, x], [self.t])


def _embed(d: _DagSession, mut b: _DagBuild, n: _DN, ctx: DagFrame) raises NatError -> _DEmbed:
    var t = b.t
    var z = b.fresh.fix(d, ctx, t, "z")
    var sc = b.fresh.fix(d, z[0], dag_arrow(t, t), "s")
    var m = b.fresh.var_(d, n.nat, "n")
    var y = b.fresh.var_(d, t, "y")
    var step = _lams([m, y], _app(sc[1], [y]))
    var phi = _call(d, "nat.rec", [t], [z[1], step])
    return _DEmbed(t, z[1], sc[1], phi, step, sc[0], [sc[0], z[0]])


def _embed_rows(d: _DagSession, mut b: _DagBuild, n: _DN, mut budget: Budget) raises NatError:
    var root = d.base()
    # Row 34: ∀z s n. least z s (φ n).
    var em = _embed(d, b, n, root)
    var c = em.ctx
    var w = b.fresh.var_(d, n.nat, "w")
    var motive = _lams([w], b.least(d, em.t, em.z, em.sc, em.at(w)))
    var u = b.fresh.var_(d, em.t, "u")
    var zero = _rewrite(d, d.eq_sym(em.zero(d, b, c)), u, b.least(d, em.t, em.z, em.sc, u),
                        d.use(c, b.fact(_LEAST_ZERO), [em.z, em.sc], [em.t]))
    var x = b.fresh.fix(d, c, n.nat, "n")
    var xv = x[1]
    var hx = d.assume(x[0], b.least(d, em.t, em.z, em.sc, em.at(xv)))
    var dd = hx
    var next = _mp(d, d.use(dd, b.fact(_LEAST_SUC), [em.z, em.sc, em.at(xv)], [em.t]), [d.hypothesis(hx, dd)])
    var u2 = b.fresh.var_(d, em.t, "u")
    var step = _rewrite(d, d.eq_sym(em.suc(d, b, dd, xv)), u2, b.least(d, em.t, em.z, em.sc, u2), next)
    step = _generalize(d, _discharge(d, step, hx), x[0])
    var all = _mp(d, d.use(c, b.fact(_INDUCT), [motive]), [zero, step])
    x = b.fresh.fix(d, c, n.nat, "n")
    var at_x = d.convert(_inst(d, all, [x[1]]), b.least(d, em.t, em.z, em.sc, em.at(x[1])))
    var proof = _generalize(d, at_x, x[0])
    _ = b.prove(d, "nat.embed_least", _export(d, proof, em.frames.copy()), budget)
    root = d.base()
    # Row 35: ∀z s x. least z s x → ∃n. φ n = x.
    em = _embed(d, b, n, root)
    c = em.ctx
    var target = b.fresh.var_(d, em.t, "x")
    var nn = b.fresh.var_(d, n.nat, "n")
    var motive2 = _lams([target], _ex([nn], em.at(nn) == target))
    var n0 = b.fresh.var_(d, n.nat, "n")
    var zero2 = _exists_intro(d, c, n0, em.at(n0) == em.z, n.zero, em.zero(d, b, c))
    var x2 = b.fresh.fix(d, c, em.t, "x")
    var x2v = x2[1]
    var n1 = b.fresh.var_(d, n.nat, "n")
    var hx2 = d.assume(x2[0], _ex([n1], em.at(n1) == x2v))
    var m = b.fresh.fix(d, hx2, n.nat, "n")
    var mv = m[1]
    var hm = d.assume(m[0], em.at(mv) == x2v)
    dd = hm
    var sx = _app(em.sc, [x2v])
    var reached = d.eq_trans(em.suc(d, b, dd, mv), d.congruence(d.eq_refl(dd, em.sc), [d.hypothesis(hm, dd)]))
    var n2 = b.fresh.var_(d, n.nat, "n")
    var found = _exists_intro(d, dd, n2, em.at(n2) == sx, _app(n.suc, [mv]), reached)
    var step2 = _exists_elim(d, d.hypothesis(hx2, hx2), m[0], hm, found)
    step2 = _generalize(d, _discharge(d, step2, hx2), x2[0])
    var xt = b.fresh.fix(d, c, em.t, "x")
    var xtv = xt[1]
    var hl = d.assume(xt[0], b.least(d, em.t, em.z, em.sc, xtv))
    var induct = _mp(d, d.use(hl, b.fact(_LEAST_INDUCT), [em.z, em.sc, motive2], [em.t]), [zero2, step2])
    var n3 = b.fresh.var_(d, n.nat, "n")
    proof = d.convert(_mp(d, _inst(d, induct, [xtv]), [d.hypothesis(hl, hl)]), _ex([n3], em.at(n3) == xtv))
    var frames: List[DagFrame] = [hl, xt[0]]
    frames.extend(em.frames.copy())
    _ = b.prove(d, "nat.embed_onto", _export(d, proof, frames), budget)
    _embed_inject(d, b, n, budget)


def _embed_inject(d: _DagSession, mut b: _DagBuild, n: _DN, mut budget: Budget) raises NatError:
    """Row 36: ∀z s. Inj → Fresh → ∀m n. φ m = φ n → m = n."""
    var root = d.base()
    var em = _embed(d, b, n, root)
    var hi = d.assume(em.ctx, b.inj(d, em.ctx, em.t, em.z, em.sc))
    var hf = d.assume(hi, b.fresh_(d, hi, em.t, em.z, em.sc))
    var c = hf
    # Q m := ∀n. φ m = φ n → m = n.
    var w = b.fresh.var_(d, n.nat, "m")
    var v = b.fresh.var_(d, n.nat, "n")
    var motive = _lams([w], _all([v], _imps([em.at(w) == em.at(v)], w == v)))
    # Base: Q zero.
    var x = b.fresh.fix(d, c, n.nat, "n")
    var xv = x[1]
    var he = d.assume(x[0], em.at(n.zero) == em.at(xv))
    var dd = he
    var split = d.use(dd, b.fact(_CASES), [xv])
    var hl = d.assume(dd, xv == n.zero)
    var left = d.eq_sym(d.hypothesis(hl, hl))
    var kk = b.fresh.var_(d, n.nat, "k")
    var hr = d.assume(dd, _ex([kk], xv == _app(n.suc, [kk])))
    var k1 = b.fresh.fix(d, hr, n.nat, "k")
    var k1v = k1[1]
    var hk = d.assume(k1[0], xv == _app(n.suc, [k1v]))
    var g = hk
    var phi_n = d.congruence(d.eq_refl(g, em.phi), [d.hypothesis(hk, g)])
    var chain = d.eq_trans(d.eq_sym(em.zero(d, b, g)), d.eq_trans(d.hypothesis(he, g), d.eq_trans(phi_n, em.suc(d, b, g, k1v))))
    var lk = d.use(g, b.fact(_EMBED_LEAST), [em.z, em.sc, k1v], [em.t])
    var nf = _mp(d, _inst(d, d.hypothesis(hf, g), [em.at(k1v)]), [lk])
    var absurd = d.false_elim(_contradiction(d, nf, d.eq_sym(chain)), n.zero == xv)
    var right = _exists_elim(d, d.hypothesis(hr, hr), k1[0], hk, absurd)
    var zero_case = _cases(d, split, hl, left, hr, right)
    zero_case = _generalize(d, _discharge(d, zero_case, he), x[0])
    # Step: Q m → Q (suc m).
    var m = b.fresh.fix(d, c, n.nat, "m")
    var mv = m[1]
    var v1 = b.fresh.var_(d, n.nat, "n")
    var hq = d.assume(m[0], _all([v1], _imps([em.at(mv) == em.at(v1)], mv == v1)))
    var sm = _app(n.suc, [mv])
    x = b.fresh.fix(d, hq, n.nat, "n")
    xv = x[1]
    he = d.assume(x[0], em.at(sm) == em.at(xv))
    dd = he
    split = d.use(dd, b.fact(_CASES), [xv])
    var lm = d.use(dd, b.fact(_EMBED_LEAST), [em.z, em.sc, mv], [em.t])
    hl = d.assume(dd, xv == n.zero)
    g = hl
    var phi_z = d.congruence(d.eq_refl(g, em.phi), [d.hypothesis(hl, g)])
    chain = d.eq_trans(d.eq_sym(em.suc(d, b, g, mv)), d.eq_trans(d.hypothesis(he, g), d.eq_trans(phi_z, em.zero(d, b, g))))
    nf = _mp(d, _inst(d, d.hypothesis(hf, g), [em.at(mv)]), [lm])
    left = d.false_elim(_contradiction(d, nf, chain), sm == xv)
    var kk2 = b.fresh.var_(d, n.nat, "k")
    hr = d.assume(dd, _ex([kk2], xv == _app(n.suc, [kk2])))
    k1 = b.fresh.fix(d, hr, n.nat, "k")
    k1v = k1[1]
    hk = d.assume(k1[0], xv == _app(n.suc, [k1v]))
    g = hk
    phi_n = d.congruence(d.eq_refl(g, em.phi), [d.hypothesis(hk, g)])
    chain = d.eq_trans(d.eq_sym(em.suc(d, b, g, mv)), d.eq_trans(d.hypothesis(he, g), d.eq_trans(phi_n, em.suc(d, b, g, k1v))))
    lk = d.use(g, b.fact(_EMBED_LEAST), [em.z, em.sc, k1v], [em.t])
    var same = _mp(d, _inst(d, d.hypothesis(hi, g), [em.at(mv), em.at(k1v)]), [lm, lk, chain])
    var pred = _mp(d, _inst(d, d.hypothesis(hq, g), [k1v]), [same])
    var sucs = d.congruence(d.eq_refl(g, n.suc), [pred])
    right = _exists_elim(d, d.hypothesis(hr, hr), k1[0], hk, d.eq_trans(sucs, d.eq_sym(d.hypothesis(hk, g))))
    var step = _cases(d, split, hl, left, hr, right)
    step = _generalize(d, _discharge(d, step, he), x[0])
    step = _generalize(d, _discharge(d, step, hq), m[0])
    var all = _mp(d, d.use(c, b.fact(_INDUCT), [motive]), [zero_case, step])
    m = b.fresh.fix(d, c, n.nat, "m")
    x = b.fresh.fix(d, m[0], n.nat, "n")
    var v2 = b.fresh.var_(d, n.nat, "n")
    var q = d.convert(_inst(d, all, [m[1]]), _all([v2], _imps([em.at(m[1]) == em.at(v2)], m[1] == v2)))
    var proof = _inst(d, q, [x[1]])
    he = d.assume(x[0], em.at(m[1]) == em.at(x[1]))
    proof = _mp(d, proof, [d.hypothesis(he, he)])
    var frames: List[DagFrame] = [he, x[0], m[0], hf, hi]
    frames.extend(em.frames.copy())
    _ = b.prove(d, "nat.embed_inject", _export(d, proof, frames), budget)
