"""The recursor and its equations over a proof-DAG session (Definition NR-3, Theorem NR-2(2)–(4)).

As in `_dag_least` and `_dag_graph`: `_export` uses the frames listed as they are made; a hypothesis that is a motive
applied (`motive y`) is converted to the equation it reduces to before `congruence` reads it; a predicate's binder is
a bound variable; a proof ending in a motive application is converted to its authored statement before declaration.
"""
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow,
)
from judgment_shell import exists_elim as _exists_elim
from termbank import Budget
from .errors import NatError
from ._rows import (
    _GRAPH_ZERO, _GRAPH_SUC, _GRAPH_UNIQUE, _LEAST_SUC, _LEAST_ZERO, _LEAST_INDUCT_ON, _RECURSOR, _RECURSOR_ZERO,
    _RECURSOR_SUC,
)
from ._dag_build import _DagBuild
from ._dag_graph import _DG
from ._dag_least import _export
from ._dag_syntax import _all, _app, _arrows, _call, _discharge, _generalize, _imps, _inst, _lams, _mp, _rewrite, _unfold_eq


@fieldwise_init
struct _DRec(ImplicitlyCopyable):
    """A graph with proofs of `Inj` and `Fresh` for its `z s`."""

    var g: _DG
    var inj: DagStep
    var fresh: DagStep

    def value(self, d: _DagSession, b: _DagBuild, x: DagExpr) raises NatError -> DagExpr:
        """`recursor z s a f x`."""
        return _call(d, b.name(_RECURSOR), [self.g.t, self.g.a], [self.g.z, self.g.sc, self.g.base, self.g.f, x])

    def premised(self, d: _DagSession, b: _DagBuild, ctx: DagFrame, row: Int, terms: List[DagExpr]) raises NatError -> DagStep:
        """A row `∀z s. Inj → Fresh → ∀ā. …`, instantiated at this recursion and at `terms`."""
        var head = _mp(d, d.use(ctx, b.fact(row), [self.g.z, self.g.sc], [self.g.t, self.g.a]), [self.inj, self.fresh])
        return _inst(d, head, terms)

    def unique(self, d: _DagSession, b: _DagBuild, ctx: DagFrame, x: DagExpr, lx: DagStep) raises NatError -> DagStep:
        """Row 11 at `x`: `(∃v. graph … x v) ∧ (∀v v'. … → v = v')`."""
        return _mp(d, self.premised(d, b, ctx, _GRAPH_UNIQUE, [self.g.base, self.g.f, x]), [lx])

    def chosen(self, d: _DagSession, mut b: _DagBuild, ctx: DagFrame, x: DagExpr, lx: DagStep) raises NatError -> DagStep:
        """`graph … x (recursor … x)`, by choice, for `x` with `least z s x`."""
        var exists = d.and_left(self.unique(d, b, ctx, x, lx))
        var v = b.fresh.fix(d, ctx, self.g.a, "v")
        var hv = d.assume(v[0], self.g.rel(d, b, x, v[1]))
        var choice = d.use(hv, b.inputs.choice, [self.g.partial(d, b, x), v[1]], [self.g.a])
        var picked = _mp(d, choice, [d.hypothesis(hv, hv)])
        var eqn = _unfold_eq(d, hv, b.fact(_RECURSOR), [self.g.t, self.g.a], [self.g.z, self.g.sc, self.g.base, self.g.f, x])
        var m = b.fresh.var_(d, self.g.a, "m")
        var branch = _rewrite(d, d.eq_sym(eqn), m, self.g.rel(d, b, x, m), picked)
        return _exists_elim(d, exists, v[0], hv, branch)

    def same(self, d: _DagSession, b: _DagBuild, ctx: DagFrame, x: DagExpr, lx: DagStep, v1: DagExpr, g1: DagStep,
             v2: DagExpr, g2: DagStep) raises NatError -> DagStep:
        """`v1 = v2` from `graph … x v1` and `graph … x v2`."""
        return _mp(d, _inst(d, d.and_right(self.unique(d, b, ctx, x, lx)), [v1, v2]), [g1, g2])


def _recursor_rows(d: _DagSession, mut b: _DagBuild, mut budget: Budget) raises NatError:
    var t = b.t
    var a = b.a
    # Row 12: recursor := λz s a f x. ε (graph z s a f x), opaque.
    var z = b.fresh.fix(d, d.base(), t, "z")
    var sc = b.fresh.fix(d, z[0], dag_arrow(t, t), "s")
    var base = b.fresh.fix(d, sc[0], a, "a")
    var f = b.fresh.fix(d, base[0], _arrows([t, a], a), "f")
    var x = b.fresh.fix(d, f[0], t, "x")
    var g = _DG(t, a, z[1], sc[1], base[1], f[1])
    var body = _app(d.import_symbol(b.inputs.epsilon, [a]), [g.partial(d, b, x[1])])
    _ = b.define(d, "nat.recursor", _lams([z[1], sc[1], base[1], f[1], x[1]], body), False, budget)
    _recursor_equations(d, b, budget, 0)
    _recursor_equations(d, b, budget, 1)
    _recursor_equations(d, b, budget, 2)


def _recursor_equations(d: _DagSession, mut b: _DagBuild, mut budget: Budget, which: Int) raises NatError:
    """The zero equation, successor equation, or uniqueness theorem, selected by `which`, under `Inj` and `Fresh`."""
    var t = b.t
    var a = b.a
    var z = b.fresh.fix(d, d.base(), t, "z")
    var sc = b.fresh.fix(d, z[0], dag_arrow(t, t), "s")
    var zv = z[1]
    var scv = sc[1]
    var hi = d.assume(sc[0], b.inj(d, sc[0], t, zv, scv))
    var hf = d.assume(hi, b.fresh_(d, hi, t, zv, scv))
    var base = b.fresh.fix(d, hf, a, "a")
    var f = b.fresh.fix(d, base[0], _arrows([t, a], a), "f")
    var cg = f[0]
    var outer: List[DagFrame] = [f[0], base[0], hf, hi, sc[0], z[0]]
    var g = _DG(t, a, zv, scv, base[1], f[1])
    var r = _DRec(g, d.hypothesis(hi, cg), d.hypothesis(hf, cg))
    if which == 0:
        var lz = d.use(cg, b.fact(_LEAST_ZERO), [zv, scv], [t])
        var rz = r.value(d, b, zv)
        var proof = r.same(d, b, cg, zv, lz, rz, r.chosen(d, b, cg, zv, lz), g.base, g.use(d, b, cg, _GRAPH_ZERO, []))
        _ = b.prove(d, "nat.recursor_zero", _export(d, proof, outer), budget)
        return
    if which == 1:
        var x = b.fresh.fix(d, cg, t, "x")
        var xv = x[1]
        var hx = d.assume(x[0], b.least(d, t, zv, scv, xv))
        var c = hx
        var lx = d.hypothesis(hx, c)
        var rx = r.value(d, b, xv)
        var sx = _app(scv, [xv])
        var gx = r.chosen(d, b, c, xv, lx)
        var next = _app(g.f, [xv, rx])
        var g_next = _mp(d, g.use(d, b, c, _GRAPH_SUC, [xv, rx]), [gx])
        var lsx = _mp(d, d.use(c, b.fact(_LEAST_SUC), [zv, scv, xv], [t]), [lx])
        var proof = r.same(d, b, c, sx, lsx, r.value(d, b, sx), r.chosen(d, b, c, sx, lsx), next, g_next)
        var frames: List[DagFrame] = [hx, x[0]]
        frames.extend(outer.copy())
        _ = b.prove(d, "nat.recursor_suc", _export(d, proof, frames), budget)
        return
    # Row 15: ∀… h. h z = a → (∀x. least z s x → h (s x) = f x (h x)) → ∀x. least z s x → h x = recursor … x.
    var h = b.fresh.fix(d, cg, dag_arrow(t, a), "h")
    var hv = h[1]
    var hz = d.assume(h[0], _app(hv, [zv]) == g.base)
    var y0 = b.fresh.var_(d, t, "x")
    var guarded = _all([y0], _imps([b.least(d, t, zv, scv, y0)],
                                   _app(hv, [_app(scv, [y0])]) == _app(g.f, [y0, _app(hv, [y0])])))
    var hs = d.assume(hz, guarded)
    var ch = hs
    var w = b.fresh.var_(d, t, "w")
    var motive = _lams([w], _app(hv, [w]) == r.value(d, b, w))
    var zero = d.eq_trans(d.hypothesis(hz, ch), d.eq_sym(r.premised(d, b, ch, _RECURSOR_ZERO, [g.base, g.f])))
    var y = b.fresh.fix(d, ch, t, "y")
    var yv = y[1]
    var ly = d.assume(y[0], b.least(d, t, zv, scv, yv))
    var py = d.assume(ly, _app(motive, [yv]))
    var c = py
    var e1 = _mp(d, _inst(d, d.hypothesis(hs, c), [yv]), [d.hypothesis(ly, c)])
    var hy = d.convert(d.hypothesis(py, c), _app(hv, [yv]) == r.value(d, b, yv))
    var e2 = d.congruence(d.eq_refl(c, _app(g.f, [yv])), [hy])
    var e3 = d.eq_sym(_mp(d, r.premised(d, b, c, _RECURSOR_SUC, [g.base, g.f, yv]), [d.hypothesis(ly, c)]))
    var step = d.eq_trans(d.eq_trans(e1, e2), e3)
    step = _generalize(d, _discharge(d, _discharge(d, step, py), ly), y[0])
    var x = b.fresh.fix(d, ch, t, "x")
    var xv = x[1]
    var hx = d.assume(x[0], b.least(d, t, zv, scv, xv))
    var all = _mp(d, d.use(hx, b.fact(_LEAST_INDUCT_ON), [zv, scv, motive], [t]), [zero, step])
    var proof = d.convert(_mp(d, _inst(d, all, [xv]), [d.hypothesis(hx, hx)]), _app(hv, [xv]) == r.value(d, b, xv))
    var frames: List[DagFrame] = [hx, x[0], hs, hz, h[0]]
    frames.extend(outer.copy())
    _ = b.prove(d, "nat.recursor_unique", _export(d, proof, frames), budget)
