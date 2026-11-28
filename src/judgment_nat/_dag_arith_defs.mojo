"""The arithmetic definitions and their pointwise equations over a proof-DAG session (Definition NR-7).

The primitive recursive ones are `_dag_primrec`'s declarations, made in the arithmetic's transaction without the checks
its terms pass by construction.
"""
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Frame as DagFrame, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow,
)
from termbank import Budget
from .errors import NatError
from ._dag_kit import _DAr
from ._dag_least import _export
from ._dag_primrec import _Uses, _declare
from ._dag_syntax import _app, _ex, _lams, _unfold_eq
from ._rows import _spend
from ._rows import NatName


def _primrec_rows(d: _DagSession, mut ar: _DAr, name: String, a: DagExpr, f: DagExpr, beta: DagType,
                  mut budget: Budget) raises NatError:
    # Charges: three for the call, one per declaration.
    _spend(budget, 6)
    var u = _Uses(ar.row_name(NatName.REC), ar.row_name(NatName.ZERO), ar.row_name(NatName.SUC),
                  ar.row(NatName.REC_ZERO), ar.row(NatName.REC_SUC))
    var made = _declare(d, u, ar.n, name, a, f, beta, budget)
    ar.record(name, made[0])
    ar.record(String(name, ".zero"), made[1])
    ar.record(String(name, ".suc"), made[2])


def _dag_defs(d: _DagSession, mut ar: _DAr, mut budget: Budget) raises NatError:
    var n = ar.n
    var nn = dag_arrow(n, n)
    var zero = ar.zero(d)
    # pred := rec zero (λn r. n).
    var x = ar.bv(d, "n")
    var r = ar.bv(d, "r")
    _primrec_rows(d, ar, "nat.pred", zero, _lams([x, r], x), n, budget)
    # add := rec (λm. m) (λn r m. suc (r m)).
    var m = ar.bv(d, "m")
    x = ar.bv(d, "n")
    var rf = ar.fresh.var_(d, nn, "r")
    var m2 = ar.bv(d, "m")
    var step = _lams([x, rf, m2], ar.suc(d, _app(rf, [m2])))
    _primrec_rows(d, ar, "nat.add", _lams([m], m), step, nn, budget)
    # mult := rec (λm. zero) (λn r m. add (r m) m).
    m = ar.bv(d, "m")
    x = ar.bv(d, "n")
    rf = ar.fresh.var_(d, nn, "r")
    m2 = ar.bv(d, "m")
    step = _lams([x, rf, m2], ar.op(d, "nat.add", [_app(rf, [m2]), m2]))
    _primrec_rows(d, ar, "nat.mult", _lams([m], zero), step, nn, budget)
    # sub := λm n. rec m (λk r. pred r) n, opaque, with its equations.
    m = ar.bv(d, "m")
    x = ar.bv(d, "n")
    var kk = ar.bv(d, "k")
    r = ar.bv(d, "r")
    var g = _lams([kk, r], ar.op(d, "nat.pred", [r]))
    var body = _lams([m, x], _app(d.import_symbol(ar.row_name(NatName.REC), [n]), [m, g, x]))
    _spend(budget)
    var sub = d.define("nat.sub", body, False).equation()
    ar.record("nat.sub", sub)
    var root = d.base()
    var mf = ar.v(d, root, "m")
    var proof = d.eq_trans(_unfold_eq(d, mf[0], sub, List[DagType](), [mf[1], zero]),
                           d.use(mf[0], ar.row(NatName.REC_ZERO), [mf[1], g], [n]))
    _ = ar.prove(d, "nat.sub.zero", ar.gen(d, proof, mf[0]), budget)
    root = d.base()
    mf = ar.v(d, root, "m")
    var xf = ar.v(d, mf[0], "n")
    var c = xf[0]
    var e1 = _unfold_eq(d, c, sub, List[DagType](), [mf[1], ar.suc(d, xf[1])])
    var e2 = d.use(c, ar.row(NatName.REC_SUC), [mf[1], g, xf[1]], [n])
    var e3 = ar.cong(d, c, ar.const(d, "nat.pred"), d.eq_sym(_unfold_eq(d, c, sub, List[DagType](), [mf[1], xf[1]])))
    _ = ar.prove(d, "nat.sub.suc", _export(d, ar.chain(d, [e1, e2, e3]), [xf[0], mf[0]]), budget)
    # le := λm n. ∃k. n = add m k, and lt := λm n. le (suc m) n, both transparent.
    m = ar.bv(d, "m")
    x = ar.bv(d, "n")
    kk = ar.bv(d, "k")
    body = _lams([m, x], _ex([kk], x == ar.op(d, "nat.add", [m, kk])))
    _spend(budget)
    ar.record("nat.le", d.define("nat.le", body, True).equation())
    m = ar.bv(d, "m")
    x = ar.bv(d, "n")
    body = _lams([m, x], ar.op(d, "nat.le", [ar.suc(d, m), x]))
    _spend(budget)
    ar.record("nat.lt", d.define("nat.lt", body, True).equation())
    # Pointwise equations.
    for name in ["nat.add", "nat.mult"]:
        root = d.base()
        mf = ar.v(d, root, "m")
        var zero_eq = d.congruence(ar.law(d, mf[0], String(name, ".zero"), []), [d.eq_refl(mf[0], mf[1])])
        _ = ar.prove(d, String(name, "_zero_left"), ar.gen(d, zero_eq, mf[0]), budget)
        root = d.base()
        xf = ar.v(d, root, "n")
        mf = ar.v(d, xf[0], "m")
        var suc_eq = d.congruence(ar.law(d, mf[0], String(name, ".suc"), [xf[1]]), [d.eq_refl(mf[0], mf[1])])
        _ = ar.prove(d, String(name, "_suc_left"), _export(d, suc_eq, [mf[0], xf[0]]), budget)
