"""The recursion graph, its inversion, and its uniqueness over a proof-DAG session (Definition NR-2,
Lemma NR-2a, Theorem NR-2(1)).

As in `_dag_least`: discharging is `_export` over the frames between, listed as they are made; `elim` and `fold`
convert between `graph … x v` and its unfolding authored (unfolding `nat.graph`); a hypothesis or conclusion that is a
motive applied (`both y c`, `motive y`) is converted to the conjunction it reduces to before `and_left` or `and_right`
reads it. A predicate's binder is a bound variable, not a fixed one. A row whose proof ends in a motive applied is
converted to its statement authored before it is declared, so that a later `use` of it reads that statement.
"""
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow,
)
from judgment_shell import cases as _cases, contradiction as _contradiction, exists_elim as _exists_elim, exists_intro as _exists_intro
from termbank import Budget
from .errors import NatError
from ._rows import _GRAPH, _GRAPH_ZERO, _GRAPH_SUC, _GRAPH_LEAST, _GRAPH_CASES, _LEAST_ZERO, _LEAST_SUC, _LEAST_INDUCT_ON
from ._dag_build import _DagBuild
from ._dag_least import _export
from ._dag_syntax import _all, _app, _arrows, _discharge, _ex, _generalize, _imps, _inst, _lams, _mp, _rewrite


@fieldwise_init
struct _DG(ImplicitlyCopyable):
    """The parameters `z s a f` of one graph, as terms, at carrier `t` and value type `a`."""

    var t: DagType
    var a: DagType
    var z: DagExpr
    var sc: DagExpr
    var base: DagExpr
    var f: DagExpr

    def args(self, x: DagExpr, v: DagExpr) -> List[DagExpr]:
        return [self.z, self.sc, self.base, self.f, x, v]

    def rel(self, d: _DagSession, b: _DagBuild, x: DagExpr, v: DagExpr) raises NatError -> DagExpr:
        """`graph z s a f x v`."""
        return b.graph(d, [self.t, self.a], self.args(x, v))

    def partial(self, d: _DagSession, b: _DagBuild, x: DagExpr) raises NatError -> DagExpr:
        """`graph z s a f x`, a predicate on values."""
        return b.graph(d, [self.t, self.a], [self.z, self.sc, self.base, self.f, x])

    def use(self, d: _DagSession, b: _DagBuild, ctx: DagFrame, row: Int, terms: List[DagExpr]) raises NatError -> DagStep:
        """A generic row instantiated at this graph's parameters, then at `terms`."""
        var all: List[DagExpr] = [self.z, self.sc, self.base, self.f]
        for t in terms:
            all.append(t)
        return d.use(ctx, b.fact(row), all, [self.t, self.a])

    def step(self, d: _DagSession, mut b: _DagBuild, q: DagExpr) raises NatError -> DagExpr:
        """`∀y c. Q y c → Q (s y) (f y c)`."""
        var y = b.fresh.var_(d, self.t, "y")
        var c = b.fresh.var_(d, self.a, "c")
        var next = _app(q, [_app(self.sc, [y]), _app(self.f, [y, c])])
        return _all([y, c], _imps([_app(q, [y, c])], next))

    def rbody(self, d: _DagSession, b: _DagBuild, x: DagExpr, v: DagExpr, y: DagExpr, c: DagExpr) raises NatError -> DagExpr:
        """`x = s y ∧ v = f y c ∧ graph … y c`."""
        return (x == _app(self.sc, [y])) & ((v == _app(self.f, [y, c])) & self.rel(d, b, y, c))

    def right(self, d: _DagSession, mut b: _DagBuild, x: DagExpr, v: DagExpr) raises NatError -> DagExpr:
        """`∃y c. x = s y ∧ v = f y c ∧ graph … y c`."""
        var y = b.fresh.var_(d, self.t, "y")
        var c = b.fresh.var_(d, self.a, "c")
        return _ex([y, c], self.rbody(d, b, x, v, y, c))

    def left(self, x: DagExpr, v: DagExpr) raises NatError -> DagExpr:
        """`x = z ∧ v = a`."""
        return (x == self.z) & (v == self.base)

    def unfolding(self, d: _DagSession, mut b: _DagBuild, x: DagExpr, v: DagExpr) raises NatError -> DagExpr:
        """`∀Q. Q z a → (∀y c. Q y c → Q (s y) (f y c)) → Q x v`, authored."""
        var q = b.fresh.var_(d, _arrows([self.t, self.a], d.prop_type()), "Q")
        return _all([q], _imps([_app(q, [self.z, self.base]), self.step(d, b, q)], _app(q, [x, v])))

    def elim(self, d: _DagSession, mut b: _DagBuild, x: DagExpr, v: DagExpr, p: DagStep, motive: DagExpr,
             zero: DagStep, step: DagStep) raises NatError -> DagStep:
        """Graph induction: from `graph … x v`, `Q z a`, and the step, prove `Q x v`."""
        var opened = d.convert(p, self.unfolding(d, b, x, v), [b.const(d, _GRAPH, [self.t, self.a])])
        return _mp(d, _inst(d, opened, [motive]), [zero, step])

    def fold(self, d: _DagSession, mut b: _DagBuild, x: DagExpr, v: DagExpr, p: DagStep) raises NatError -> DagStep:
        """From the unfolding of `graph … x v`, prove `graph … x v`."""
        return d.convert(p, self.rel(d, b, x, v), [b.const(d, _GRAPH, [self.t, self.a])])


@fieldwise_init
struct _DParams(Copyable, Movable):
    """Variables `z s a f` fixed in order, the frame after them, and their frames innermost first."""

    var g: _DG
    var ctx: DagFrame
    var frames: List[DagFrame]


def _params(d: _DagSession, mut b: _DagBuild, ctx: DagFrame) raises NatError -> _DParams:
    var t = b.t
    var a = b.a
    var z = b.fresh.fix(d, ctx, t, "z")
    var sc = b.fresh.fix(d, z[0], dag_arrow(t, t), "s")
    var base = b.fresh.fix(d, sc[0], a, "a")
    var f = b.fresh.fix(d, base[0], _arrows([t, a], a), "f")
    var g = _DG(t, a, z[1], sc[1], base[1], f[1])
    return _DParams(g, f[0], [f[0], base[0], sc[0], z[0]])


def _with(var frames: List[DagFrame], outer: List[DagFrame]) -> List[DagFrame]:
    for f in outer:
        frames.append(f)
    return frames^


def _graph_rows(d: _DagSession, mut b: _DagBuild, mut budget: Budget) raises NatError:
    var t = b.t
    var a = b.a
    var prop = d.prop_type()
    var qt = _arrows([t, a], prop)
    # Row 6: graph := λz s a f x v. ∀Q. Q z a → (∀y c. Q y c → Q (s y) (f y c)) → Q x v.
    var p = _params(d, b, d.base())
    var x = b.fresh.fix(d, p.ctx, t, "x")
    var v = b.fresh.fix(d, x[0], a, "v")
    var q = b.fresh.fix(d, v[0], qt, "Q")
    var qv = q[1]
    var body = _all([qv], _imps([_app(qv, [p.g.z, p.g.base]), p.g.step(d, b, qv)], _app(qv, [x[1], v[1]])))
    _ = b.define(d, "nat.graph", _lams([p.g.z, p.g.sc, p.g.base, p.g.f, x[1], v[1]], body), True, budget)
    # Row 7: ∀z s a f. graph z s a f z a.
    p = _params(d, b, d.base())
    q = b.fresh.fix(d, p.ctx, qt, "Q")
    qv = q[1]
    var h0 = d.assume(q[0], _app(qv, [p.g.z, p.g.base]))
    var h1 = d.assume(h0, p.g.step(d, b, qv))
    var proof = _discharge(d, d.hypothesis(h0, h1), h1)
    proof = _generalize(d, _discharge(d, proof, h0), q[0])
    proof = p.g.fold(d, b, p.g.z, p.g.base, proof)
    _ = b.prove(d, "nat.graph_zero", _export(d, proof, p.frames.copy()), budget)
    # Row 8: ∀z s a f x c. graph … x c → graph … (s x) (f x c).
    p = _params(d, b, d.base())
    x = b.fresh.fix(d, p.ctx, t, "x")
    var c = b.fresh.fix(d, x[0], a, "c")
    var xv = x[1]
    var cv = c[1]
    var hg = d.assume(c[0], p.g.rel(d, b, xv, cv))
    q = b.fresh.fix(d, hg, qt, "Q")
    qv = q[1]
    h0 = d.assume(q[0], _app(qv, [p.g.z, p.g.base]))
    h1 = d.assume(h0, p.g.step(d, b, qv))
    var step = d.hypothesis(h1, h1)
    var qxc = p.g.elim(d, b, xv, cv, d.hypothesis(hg, h1), qv, d.hypothesis(h0, h1), step)
    proof = _export(d, _mp(d, _inst(d, step, [xv, cv]), [qxc]), [h1, h0, q[0]])
    var sx = _app(p.g.sc, [xv])
    var fxc = _app(p.g.f, [xv, cv])
    proof = p.g.fold(d, b, sx, fxc, proof)
    _ = b.prove(d, "nat.graph_suc", _export(d, proof, _with([hg, c[0], x[0]], p.frames.copy())), budget)
    # Row 9: ∀z s a f x v. graph … x v → least z s x.
    p = _params(d, b, d.base())
    x = b.fresh.fix(d, p.ctx, t, "x")
    v = b.fresh.fix(d, x[0], a, "v")
    xv = x[1]
    var vv = v[1]
    hg = d.assume(v[0], p.g.rel(d, b, xv, vv))
    var w = b.fresh.var_(d, t, "w")
    var u = b.fresh.var_(d, a, "u")
    var motive = _lams([w, u], b.least(d, t, p.g.z, p.g.sc, w))
    var zero = d.use(hg, b.fact(_LEAST_ZERO), [p.g.z, p.g.sc], [t])
    var y = b.fresh.fix(d, hg, t, "y")
    c = b.fresh.fix(d, y[0], a, "c")
    var yv = y[1]
    var r = d.assume(c[0], b.least(d, t, p.g.z, p.g.sc, yv))
    step = _mp(d, d.use(r, b.fact(_LEAST_SUC), [p.g.z, p.g.sc, yv], [t]), [d.hypothesis(r, r)])
    step = _generalize(d, _generalize(d, _discharge(d, step, r), c[0]), y[0])
    proof = d.convert(p.g.elim(d, b, xv, vv, d.hypothesis(hg, hg), motive, zero, step), b.least(d, t, p.g.z, p.g.sc, xv))
    _ = b.prove(d, "nat.graph_least", _export(d, proof, _with([hg, v[0], x[0]], p.frames.copy())), budget)
    # Row 10: ∀z s a f x v. graph … x v → (x = z ∧ v = a) ∨ (∃y c. x = s y ∧ v = f y c ∧ graph … y c).
    p = _params(d, b, d.base())
    x = b.fresh.fix(d, p.ctx, t, "x")
    v = b.fresh.fix(d, x[0], a, "v")
    xv = x[1]
    vv = v[1]
    hg = d.assume(v[0], p.g.rel(d, b, xv, vv))
    var top = hg
    w = b.fresh.var_(d, t, "w")
    u = b.fresh.var_(d, a, "u")
    var both = _lams([w, u], p.g.rel(d, b, w, u) & (p.g.left(w, u) | p.g.right(d, b, w, u)))
    var refl = d.and_intro(d.eq_refl(top, p.g.z), d.eq_refl(top, p.g.base))
    zero = d.and_intro(p.g.use(d, b, top, _GRAPH_ZERO, []), d.or_left(refl, p.g.right(d, b, p.g.z, p.g.base)))
    y = b.fresh.fix(d, top, t, "y")
    c = b.fresh.fix(d, y[0], a, "c")
    yv = y[1]
    cv = c[1]
    r = d.assume(c[0], _app(both, [yv, cv]))
    var both_yc = d.convert(d.hypothesis(r, r), p.g.rel(d, b, yv, cv) & (p.g.left(yv, cv) | p.g.right(d, b, yv, cv)))
    var gyc = d.and_left(both_yc)
    var sy = _app(p.g.sc, [yv])
    var fyc = _app(p.g.f, [yv, cv])
    var next = _mp(d, p.g.use(d, b, r, _GRAPH_SUC, [yv, cv]), [gyc])
    var evidence = d.and_intro(d.eq_refl(r, sy), d.and_intro(d.eq_refl(r, fyc), gyc))
    var c2 = b.fresh.var_(d, a, "c")
    var y3 = b.fresh.var_(d, t, "y")
    var c3 = b.fresh.var_(d, a, "c")
    var inner = _exists_intro(d, r, c2, p.g.rbody(d, b, sy, fyc, yv, c2), cv, evidence)
    var exists = _exists_intro(d, r, y3, _ex([c3], p.g.rbody(d, b, sy, fyc, y3, c3)), yv, inner)
    var shape = d.or_right(p.g.left(sy, fyc), exists)
    step = d.and_intro(next, shape)
    step = _generalize(d, _generalize(d, _discharge(d, step, r), c[0]), y[0])
    var both_xv = d.convert(p.g.elim(d, b, xv, vv, d.hypothesis(top, top), both, zero, step),
                            p.g.rel(d, b, xv, vv) & (p.g.left(xv, vv) | p.g.right(d, b, xv, vv)))
    proof = d.and_right(both_xv)
    _ = b.prove(d, "nat.graph_cases", _export(d, proof, _with([hg, v[0], x[0]], p.frames.copy())), budget)
    _graph_unique(d, b, budget)


def _unique_from(d: _DagSession, mut b: _DagBuild, g: _DG, x: DagExpr, value: DagExpr, lemma: DagStep,
                 ctx: DagFrame) raises NatError -> DagStep:
    """From `∀v. graph … x v → v = value` at `ctx`, prove `∀v v'. graph … x v → graph … x v' → v = v'` there."""
    var v1 = b.fresh.fix(d, ctx, g.a, "v")
    var v2 = b.fresh.fix(d, v1[0], g.a, "w")
    var h1 = d.assume(v2[0], g.rel(d, b, x, v1[1]))
    var h2 = d.assume(h1, g.rel(d, b, x, v2[1]))
    var e1 = _mp(d, _inst(d, lemma, [v1[1]]), [d.hypothesis(h1, h2)])
    var e2 = _mp(d, _inst(d, lemma, [v2[1]]), [d.hypothesis(h2, h2)])
    return _export(d, d.eq_trans(e1, d.eq_sym(e2)), [h2, h1, v2[0], v1[0]])


def _graph_unique(d: _DagSession, mut b: _DagBuild, mut budget: Budget) raises NatError:
    """Row 11: ∀z s. Inj → Fresh → ∀a f x. least z s x → (∃v. graph … x v) ∧ (∀v v'. … → v = v')."""
    var t = b.t
    var a = b.a
    var root = d.base()
    var z = b.fresh.fix(d, root, t, "z")
    var sc = b.fresh.fix(d, z[0], dag_arrow(t, t), "s")
    var zv = z[1]
    var scv = sc[1]
    var hi = d.assume(sc[0], b.inj(d, sc[0], t, zv, scv))
    var hf = d.assume(hi, b.fresh_(d, hi, t, zv, scv))
    var base = b.fresh.fix(d, hf, a, "a")
    var f = b.fresh.fix(d, base[0], _arrows([t, a], a), "f")
    var g = _DG(t, a, zv, scv, base[1], f[1])
    var cg = f[0]
    # P := λw. (∃v. graph … w v) ∧ (∀v v'. graph … w v → graph … w v' → v = v').
    var w = b.fresh.var_(d, t, "w")
    var e = b.fresh.var_(d, a, "v")
    var v1 = b.fresh.var_(d, a, "v")
    var v2 = b.fresh.var_(d, a, "w")
    var motive = _lams([w], _ex([e], g.rel(d, b, w, e)) & _all([v1, v2], _imps(
        [g.rel(d, b, w, v1), g.rel(d, b, w, v2)], v1 == v2)))
    # Base.
    var vb = b.fresh.fix(d, cg, a, "v")
    var vbv = vb[1]
    var eb = b.fresh.var_(d, a, "v")
    var exists_z = _exists_intro(d, cg, eb, g.rel(d, b, zv, eb), g.base, g.use(d, b, cg, _GRAPH_ZERO, []))
    var hb = d.assume(vb[0], g.rel(d, b, zv, vbv))
    var split = _mp(d, g.use(d, b, hb, _GRAPH_CASES, [zv, vbv]), [d.hypothesis(hb, hb)])
    var hl = d.assume(hb, g.left(zv, vbv))
    var left = d.and_right(d.hypothesis(hl, hl))
    var hr = d.assume(hb, g.right(d, b, zv, vbv))
    var y = b.fresh.fix(d, hr, t, "y")
    var yv = y[1]
    var c3 = b.fresh.var_(d, a, "c")
    var hy = d.assume(y[0], _ex([c3], g.rbody(d, b, zv, vbv, yv, c3)))
    var c = b.fresh.fix(d, hy, a, "c")
    var cv = c[1]
    var hc = d.assume(c[0], g.rbody(d, b, zv, vbv, yv, cv))
    var body = d.hypothesis(hc, hc)
    var gyc = d.and_right(d.and_right(body))
    var ly = _mp(d, g.use(d, b, hc, _GRAPH_LEAST, [yv, cv]), [gyc])
    var nf = _mp(d, _inst(d, d.hypothesis(hf, hc), [yv]), [ly])
    var absurd = d.false_elim(_contradiction(d, nf, d.eq_sym(d.and_left(body))), vbv == g.base)
    var right = _exists_elim(d, d.hypothesis(hr, hr), y[0], hy,
                             _exists_elim(d, d.hypothesis(hy, hy), c[0], hc, absurd))
    var lemma = _cases(d, split, hl, left, hr, right)
    lemma = _generalize(d, _discharge(d, lemma, hb), vb[0])
    var zero = d.and_intro(exists_z, _unique_from(d, b, g, zv, g.base, lemma, cg))
    # Step: ∀y. least z s y → P y → P (s y).
    y = b.fresh.fix(d, cg, t, "y")
    yv = y[1]
    var hly = d.assume(y[0], b.least(d, t, zv, scv, yv))
    var hp = d.assume(hly, _app(motive, [yv]))
    var ey = b.fresh.var_(d, a, "v")
    var u1 = b.fresh.var_(d, a, "v")
    var u2 = b.fresh.var_(d, a, "w")
    var py = d.convert(d.hypothesis(hp, hp), _ex([ey], g.rel(d, b, yv, ey)) & _all([u1, u2], _imps(
        [g.rel(d, b, yv, u1), g.rel(d, b, yv, u2)], u1 == u2)))
    var uy = d.and_right(py)
    var c0 = b.fresh.fix(d, hp, a, "c")
    var c0v = c0[1]
    var hc0 = d.assume(c0[0], g.rel(d, b, yv, c0v))
    var ctx0 = hc0
    var sy = _app(g.sc, [yv])
    var value = _app(g.f, [yv, c0v])
    var es = b.fresh.var_(d, a, "v")
    var exists_sy = _exists_intro(d, ctx0, es, g.rel(d, b, sy, es), value,
                                  _mp(d, g.use(d, b, ctx0, _GRAPH_SUC, [yv, c0v]), [d.hypothesis(hc0, ctx0)]))
    var vv = b.fresh.fix(d, ctx0, a, "v")
    var vvv = vv[1]
    hb = d.assume(vv[0], g.rel(d, b, sy, vvv))
    split = _mp(d, g.use(d, b, hb, _GRAPH_CASES, [sy, vvv]), [d.hypothesis(hb, hb)])
    hl = d.assume(hb, g.left(sy, vvv))
    var nfy = _mp(d, _inst(d, d.hypothesis(hf, hl), [yv]), [d.hypothesis(hly, hl)])
    left = d.false_elim(_contradiction(d, nfy, d.and_left(d.hypothesis(hl, hl))), vvv == value)
    hr = d.assume(hb, g.right(d, b, sy, vvv))
    var y2 = b.fresh.fix(d, hr, t, "y")
    var y2v = y2[1]
    c3 = b.fresh.var_(d, a, "c")
    hy = d.assume(y2[0], _ex([c3], g.rbody(d, b, sy, vvv, y2v, c3)))
    c = b.fresh.fix(d, hy, a, "c")
    cv = c[1]
    hc = d.assume(c[0], g.rbody(d, b, sy, vvv, y2v, cv))
    body = d.hypothesis(hc, hc)
    var g2 = d.and_right(d.and_right(body))
    var ly2 = _mp(d, g.use(d, b, hc, _GRAPH_LEAST, [y2v, cv]), [g2])
    var same = _mp(d, _inst(d, d.hypothesis(hi, hc), [yv, y2v]), [d.hypothesis(hly, hc), ly2, d.and_left(body)])
    var m = b.fresh.var_(d, t, "m")
    var g_y = _rewrite(d, d.eq_sym(same), m, g.rel(d, b, m, cv), g2)
    var ec = _mp(d, _inst(d, uy, [cv, c0v]), [g_y, d.hypothesis(hc0, hc)])
    var congr = d.congruence(d.eq_refl(hc, g.f), [d.eq_sym(same), ec])
    var found = d.eq_trans(d.and_left(d.and_right(body)), congr)
    right = _exists_elim(d, d.hypothesis(hr, hr), y2[0], hy, _exists_elim(d, d.hypothesis(hy, hy), c[0], hc, found))
    lemma = _cases(d, split, hl, left, hr, right)
    lemma = _generalize(d, _discharge(d, lemma, hb), vv[0])
    var branch = d.and_intro(exists_sy, _unique_from(d, b, g, sy, value, lemma, ctx0))
    var step = _exists_elim(d, d.and_left(py), c0[0], hc0, branch)
    step = _generalize(d, _discharge(d, _discharge(d, step, hp), hly), y[0])
    # Conclusion at x.
    var x = b.fresh.fix(d, cg, t, "x")
    var xv = x[1]
    var hx = d.assume(x[0], b.least(d, t, zv, scv, xv))
    var all = _mp(d, d.use(hx, b.fact(_LEAST_INDUCT_ON), [zv, scv, motive], [t]), [zero, step])
    var ex = b.fresh.var_(d, a, "v")
    var x1 = b.fresh.var_(d, a, "v")
    var x2 = b.fresh.var_(d, a, "w")
    var proof = d.convert(_mp(d, _inst(d, all, [xv]), [d.hypothesis(hx, hx)]), _ex([ex], g.rel(d, b, xv, ex)) & _all(
        [x1, x2], _imps([g.rel(d, b, xv, x1), g.rel(d, b, xv, x2)], x1 == x2)))
    _ = b.prove(d, "nat.graph_unique", _export(d, proof, [hx, x[0], f[0], base[0], hf, hi, sc[0], z[0]]), budget)
