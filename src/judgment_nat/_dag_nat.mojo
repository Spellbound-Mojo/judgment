"""Representatives, the type `nat.nat`, and Peano's axioms over a proof-DAG session (Definition NR-4,
Theorem NR-3).

`_export` uses the frames listed as they are made, each proof from a fresh base frame; a
predicate applied (`pred_s s₀`, `shape x`, `motive r`) is assumed, or converted to, the statement it reduces to,
authored, before a rule reads it; a row whose proof ends in a rewrite is converted to its statement authored before it
is declared; a predicate's binder is a bound variable. The type definition is the session's `subset` (its `abs_rep`
and `rep_abs` laws are `type_definition_theorems`), the specification the session's `specification` (its law is
`specification_theorem`); the rows cite those laws (`_law`).
"""
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow,
)
from judgment_shell import (
    cases as _cases, contradiction as _contradiction, exists_elim as _exists_elim, exists_intro as _exists_intro, not_intro as _not_intro,
)
from termbank import Budget
from .errors import NatError, NatErrorKind
from ._rows import (
    _LEAST, _LEAST_ZERO, _LEAST_SUC, _LEAST_INDUCT, _LEAST_INDUCT_ON, _REPS, _NAT, _ZERO, _SUC, _REP_LEAST, _REP_ZERO,
    _REP_SUC, _SUC_INJECT, _SUC_NE_ZERO, _LEAST_NAT, _INDUCT,
)
from ._dag_build import _DagBuild
from ._dag_inputs import _outside, _phi
from ._dag_least import _export, _fold
from ._dag_syntax import _all, _app, _at, _by_eq, _call, _discharge, _ex, _generalize, _imps, _inst, _lams, _mp, _rewrite, _unfold_eq


@fieldwise_init
struct _DNat(ImplicitlyCopyable):
    """The representation of `nat.nat`: its constants and the facts that characterize them."""

    var ind: DagType
    var nat: DagType
    var zero_rep: DagExpr
    var suc_rep: DagExpr
    var abs: DagExpr
    var rep: DagExpr
    var fact: DagFact
    var abs_rep: DagFact
    var rep_abs: DagFact


def _nat_of(d: _DagSession, b: _DagBuild) raises NatError -> _DNat:
    """Read the representation from rows 17 and 19."""
    var row = b.rows[_NAT]
    if not row.other:
        raise NatError(NatErrorKind.KERNEL, "the type definition has no abs_rep law")
    return _DNat(d.import_type(b.inputs.ind), b.type_("nat.nat"), b.part("nat.zero_rep"), b.part("nat.suc_rep"),
                 b.part("nat.abs"), b.part("nat.rep"), b.fact(_REPS), row.other.value(), b.fact(_NAT))


def _law(d: _DagSession, law: DagFact, ctx: DagFrame, terms: List[DagExpr]) raises NatError -> DagStep:
    """A specification's or a subset type's law under `ctx`, at `terms`: the session cites a declaration's later
    part (`cite`)."""
    return _inst(d, _at(d, d.cite(law), ctx), terms)


def _least_rep(d: _DagSession, b: _DagBuild, n: _DNat, x: DagExpr) raises NatError -> DagExpr:
    return b.least(d, n.ind, n.zero_rep, n.suc_rep, x)


def _rep_abs(d: _DagSession, mut b: _DagBuild, n: _DNat, ctx: DagFrame, r: DagExpr, lr: DagStep) raises NatError -> DagStep:
    """`rep (abs r) = r` from `L r`, authored."""
    var proof = _by_eq(d, b.fresh, _law(d, n.rep_abs, ctx, [r]), lr)
    return d.convert(proof, _app(n.rep, [_app(n.abs, [r])]) == r)


def _infinity(d: _DagSession, mut b: _DagBuild, ctx: DagFrame) raises NatError -> DagStep:
    """`∃s z. Φ(s, z)`, from the witness form or the named form."""
    var ind = d.import_type(b.inputs.ind)
    var given = d.use(ctx, b.inputs.infinity)
    if not b.inputs.successor:
        return given
    var c = d.import_symbol(b.inputs.successor.value())
    var z = b.fresh.fix(d, ctx, ind, "z")
    var hz = d.assume(z[0], _outside(d, b.fresh, ind, c, z[1]))
    var phi = d.and_intro(d.and_left(given), d.hypothesis(hz, hz))
    var w = b.fresh.var_(d, ind, "z")
    var inner = _exists_intro(d, hz, w, _phi(d, b.fresh, ind, c, w), z[1], phi)
    var f = b.fresh.var_(d, dag_arrow(ind, ind), "s")
    var w2 = b.fresh.var_(d, ind, "z")
    var outer = _exists_intro(d, hz, f, _ex([w2], _phi(d, b.fresh, ind, f, w2)), c, inner)
    return _exists_elim(d, d.and_right(given), z[0], hz, outer)


def _type_rows(d: _DagSession, mut b: _DagBuild, mut budget: Budget) raises NatError:
    var ind = d.import_type(b.inputs.ind)
    var ii = dag_arrow(ind, ind)
    var root = d.base()
    # Row 16: ∀v₁ v₂. v₁ = t_s → v₂ = t_z → Φ(v₁, v₂).
    var f = b.fresh.var_(d, ii, "s")
    var w = b.fresh.var_(d, ind, "z")
    var pred_s = _lams([f], _ex([w], _phi(d, b.fresh, ind, f, w)))
    var ts = _app(d.import_symbol(b.inputs.epsilon, [ii]), [pred_s])
    var z = b.fresh.var_(d, ind, "z")
    var pred_z = _lams([z], _phi(d, b.fresh, ind, ts, z))
    var tz = _app(d.import_symbol(b.inputs.epsilon, [ind]), [pred_z])
    var exists = _infinity(d, b, root)
    var s0 = b.fresh.fix(d, root, ii, "s")
    var w0 = b.fresh.var_(d, ind, "z")
    var hs0 = d.assume(s0[0], _ex([w0], _phi(d, b.fresh, ind, s0[1], w0)))
    var picked = _mp(d, d.use(hs0, b.inputs.choice, [pred_s, s0[1]], [ii]), [d.hypothesis(hs0, hs0)])
    var w1 = b.fresh.var_(d, ind, "z")
    var exists_z = d.convert(_exists_elim(d, exists, s0[0], hs0, picked), _ex([w1], _phi(d, b.fresh, ind, ts, w1)))
    var z0 = b.fresh.fix(d, root, ind, "z")
    var hz0 = d.assume(z0[0], _phi(d, b.fresh, ind, ts, z0[1]))
    picked = _mp(d, d.use(hz0, b.inputs.choice, [pred_z, z0[1]], [ind]), [d.hypothesis(hz0, hz0)])
    var phi = _exists_elim(d, exists_z, z0[0], hz0, picked)
    var v1 = b.fresh.fix(d, root, ii, "v")
    var v2 = b.fresh.fix(d, v1[0], ind, "w")
    var v1v = v1[1]
    var v2v = v2[1]
    var e1 = d.assume(v2[0], v1v == ts)
    var e2 = d.assume(e1, v2v == tz)
    var c = e2
    var m = b.fresh.var_(d, ii, "m")
    var proof = _rewrite(d, d.eq_sym(d.hypothesis(e1, c)), m, _phi(d, b.fresh, ind, m, tz), phi)
    var m2 = b.fresh.var_(d, ind, "m")
    proof = _rewrite(d, d.eq_sym(d.hypothesis(e2, c)), m2, _phi(d, b.fresh, ind, v1v, m2), proof)
    proof = d.convert(proof, _phi(d, b.fresh, ind, v1v, v2v))
    var witness = b.prove(d, "nat.ind_witness", _export(d, proof, [e2, e1, v2[0], v1[0]]), budget)
    # Row 17: the specification of suc_rep and zero_rep.
    _ = b.specify(d, [String("nat.suc_rep"), String("nat.zero_rep")], witness, budget)
    root = d.base()
    var zr = b.part("nat.zero_rep")
    var sr = b.part("nat.suc_rep")
    # Row 18: ∃x. least zero_rep suc_rep x.
    var x = b.fresh.var_(d, ind, "x")
    var nat_witness = _exists_intro(d, root, x, b.least(d, ind, zr, sr, x), zr,
                                    d.use(root, b.fact(_LEAST_ZERO), [zr, sr], [ind]))
    var nw = b.prove(d, "nat.nat_witness", nat_witness, budget)
    # Row 19: the type definition of nat.nat.
    # The predicate is `λx. least zero_rep suc_rep x`, not its η-form `least zero_rep suc_rep`: the checker requires
    # a type definition's witness to state ∃ of the predicate itself (K2.6) and does not η-convert, and
    # `nat.nat_witness` states `∃x. least zero_rep suc_rep x`.
    var xp = b.fresh.var_(d, ind, "x")
    var predicate = _lams([xp], b.least(d, ind, zr, sr, xp))
    b.subset(d, "nat.nat", "nat.abs", "nat.rep", predicate, nw, budget)
    var n = _nat_of(d, b)
    # Rows 20 and 21: zero and suc, opaque.
    _ = b.define(d, "nat.zero", _app(n.abs, [n.zero_rep]), False, budget)
    var nn = b.fresh.var_(d, n.nat, "n")
    var suc_body = _lams([nn], _app(n.abs, [_app(n.suc_rep, [_app(n.rep, [nn])])]))
    _ = b.define(d, "nat.suc", suc_body, False, budget)
    _peano_rows(d, b, n, budget)


def _peano_rows(d: _DagSession, mut b: _DagBuild, n: _DNat, mut budget: Budget) raises NatError:
    var root = d.base()
    var zero = b.const(d, _ZERO)
    var suc = b.const(d, _SUC)
    # Row 22: ∀n. L (rep n).
    var x = b.fresh.fix(d, root, n.nat, "n")
    var c = x[0]
    var xv = x[1]
    var rx = _app(n.rep, [xv])
    var cong = d.congruence(d.eq_refl(c, n.rep), [_law(d, n.abs_rep, c, [xv])])
    var proof = _by_eq(d, b.fresh, d.eq_sym(_law(d, n.rep_abs, c, [rx])), cong)
    proof = d.convert(proof, _least_rep(d, b, n, rx))
    _ = b.prove(d, "nat.rep_least", _export(d, proof, [x[0]]), budget)
    root = d.base()
    # Row 23: rep zero = zero_rep.
    var lz = d.use(root, b.fact(_LEAST_ZERO), [n.zero_rep, n.suc_rep], [n.ind])
    cong = d.congruence(d.eq_refl(root, n.rep), [_unfold_eq(d, root, b.fact(_ZERO), [], [])])
    proof = d.convert(d.eq_trans(cong, _rep_abs(d, b, n, root, n.zero_rep, lz)), _app(n.rep, [zero]) == n.zero_rep)
    _ = b.prove(d, "nat.rep_zero", proof, budget)
    root = d.base()
    # Row 24: ∀n. rep (suc n) = suc_rep (rep n).
    x = b.fresh.fix(d, root, n.nat, "n")
    c = x[0]
    xv = x[1]
    rx = _app(n.rep, [xv])
    cong = d.congruence(d.eq_refl(c, n.rep), [_unfold_eq(d, c, b.fact(_SUC), [], [xv])])
    var lsr = _mp(d, d.use(c, b.fact(_LEAST_SUC), [n.zero_rep, n.suc_rep, rx], [n.ind]),
                  [d.use(c, b.fact(_REP_LEAST), [xv])])
    proof = d.eq_trans(cong, _rep_abs(d, b, n, c, _app(n.suc_rep, [rx]), lsr))
    proof = d.convert(proof, _app(n.rep, [_app(suc, [xv])]) == _app(n.suc_rep, [rx]))
    _ = b.prove(d, "nat.rep_suc", _export(d, proof, [x[0]]), budget)
    root = d.base()
    # Row 25: ∀m n. suc m = suc n → m = n.
    var m = b.fresh.fix(d, root, n.nat, "m")
    x = b.fresh.fix(d, m[0], n.nat, "n")
    var mv = m[1]
    xv = x[1]
    var he = d.assume(x[0], _app(suc, [mv]) == _app(suc, [xv]))
    c = he
    cong = d.congruence(d.eq_refl(c, n.rep), [d.hypothesis(he, c)])
    var reps = d.eq_trans(d.eq_trans(d.eq_sym(d.use(c, b.fact(_REP_SUC), [mv])), cong), d.use(c, b.fact(_REP_SUC), [xv]))
    var same = _mp(d, _inst(d, d.and_left(_law(d, n.fact, c, List[DagExpr]())), [_app(n.rep, [mv]), _app(n.rep, [xv])]), [reps])
    var abs_same = d.congruence(d.eq_refl(c, n.abs), [same])
    proof = d.eq_trans(d.eq_trans(d.eq_sym(_law(d, n.abs_rep, c, [mv])), abs_same), _law(d, n.abs_rep, c, [xv]))
    _ = b.prove(d, "nat.suc_inject", _export(d, proof, [he, x[0], m[0]]), budget)
    root = d.base()
    # Row 26: ∀n. ¬ suc n = zero.
    x = b.fresh.fix(d, root, n.nat, "n")
    xv = x[1]
    he = d.assume(x[0], _app(suc, [xv]) == zero)
    c = he
    cong = d.congruence(d.eq_refl(c, n.rep), [d.hypothesis(he, c)])
    reps = d.eq_trans(d.eq_trans(d.eq_sym(d.use(c, b.fact(_REP_SUC), [xv])), cong), d.use(c, b.fact(_REP_ZERO)))
    var outside = _inst(d, d.and_right(_law(d, n.fact, c, List[DagExpr]())), [_app(n.rep, [xv])])
    proof = _not_intro(d, he, _contradiction(d, outside, reps))
    _ = b.prove(d, "nat.suc_ne_zero", _export(d, proof, [x[0]]), budget)
    _least_nat(d, b, n, budget)


def _least_nat(d: _DagSession, mut b: _DagBuild, n: _DNat, mut budget: Budget) raises NatError:
    var root = d.base()
    var zero = b.const(d, _ZERO)
    var suc = b.const(d, _SUC)
    var prop = d.prop_type()
    # Row 27: ∀n. least zero suc n.
    var x = b.fresh.fix(d, root, n.nat, "n")
    var xv = x[1]
    var pp = b.fresh.fix(d, x[0], dag_arrow(n.nat, prop), "P")
    var pv = pp[1]
    var h0 = d.assume(pp[0], _app(pv, [zero]))
    var h1 = d.assume(h0, b.step(d, h0, n.nat, pv, suc))
    var c = h1
    var r0 = b.fresh.var_(d, n.ind, "r")
    var motive = _lams([r0], _app(pv, [_app(n.abs, [r0])]))
    var mm = b.fresh.var_(d, n.nat, "m")
    var base = _rewrite(d, _unfold_eq(d, c, b.fact(_ZERO), [], []), mm, _app(pv, [mm]), d.hypothesis(h0, c))
    var r = b.fresh.fix(d, c, n.ind, "r")
    var rv = r[1]
    var lr = d.assume(r[0], _least_rep(d, b, n, rv))
    var absr = _app(n.abs, [rv])
    var pr = d.assume(lr, _app(pv, [absr]))
    var dd = pr
    var next = _mp(d, _inst(d, d.hypothesis(h1, dd), [absr]), [d.hypothesis(pr, dd)])
    var unfolded = _unfold_eq(d, dd, b.fact(_SUC), [], [absr])
    var back = _rep_abs(d, b, n, dd, rv, d.hypothesis(lr, dd))
    var inner = d.congruence(d.eq_refl(dd, n.abs), [d.congruence(d.eq_refl(dd, n.suc_rep), [back])])
    var m2 = b.fresh.var_(d, n.nat, "m")
    var step = _rewrite(d, d.eq_trans(unfolded, inner), m2, _app(pv, [m2]), next)
    step = _generalize(d, _discharge(d, _discharge(d, step, pr), lr), r[0])
    var all = _mp(d, d.use(c, b.fact(_LEAST_INDUCT_ON), [n.zero_rep, n.suc_rep, motive], [n.ind]), [base, step])
    var rx = _app(n.rep, [xv])
    var at = _mp(d, _inst(d, all, [rx]), [d.use(c, b.fact(_REP_LEAST), [xv])])
    var m3 = b.fresh.var_(d, n.nat, "m")
    var proof = _rewrite(d, _law(d, n.abs_rep, c, [xv]), m3, _app(pv, [m3]), at)
    proof = _discharge(d, proof, h1)
    proof = _generalize(d, _discharge(d, proof, h0), pp[0])
    proof = _fold(d, b, n.nat, zero, suc, xv, proof, x[0])
    _ = b.prove(d, "nat.least_nat", _export(d, proof, [x[0]]), budget)
    root = d.base()
    # Row 28: ∀P. P zero → (∀n. P n → P (suc n)) → ∀n. P n.
    pp = b.fresh.fix(d, root, dag_arrow(n.nat, prop), "P")
    pv = pp[1]
    h0 = d.assume(pp[0], _app(pv, [zero]))
    h1 = d.assume(h0, b.step(d, h0, n.nat, pv, suc))
    x = b.fresh.fix(d, h1, n.nat, "n")
    xv = x[1]
    c = x[0]
    var induct = _mp(d, d.use(c, b.fact(_LEAST_INDUCT), [zero, suc, pv], [n.nat]), [d.hypothesis(h0, c), d.hypothesis(h1, c)])
    proof = _mp(d, _inst(d, induct, [xv]), [d.use(c, b.fact(_LEAST_NAT), [xv])])
    _ = b.prove(d, "nat.induct", _export(d, proof, [x[0], h1, h0, pp[0]]), budget)
    root = d.base()
    # Row 29: ∀n. n = zero ∨ (∃k. n = suc k).
    var w = b.fresh.var_(d, n.nat, "n")
    var kk = b.fresh.var_(d, n.nat, "k")
    var shape = _lams([w], (w == zero) | _ex([kk], w == _app(suc, [kk])))
    var k2 = b.fresh.var_(d, n.nat, "k")
    var zero_case = d.or_left(d.eq_refl(root, zero), _ex([k2], zero == _app(suc, [k2])))
    x = b.fresh.fix(d, root, n.nat, "n")
    xv = x[1]
    var k4 = b.fresh.var_(d, n.nat, "k")
    var hx = d.assume(x[0], (xv == zero) | _ex([k4], xv == _app(suc, [k4])))
    var sx = _app(suc, [xv])
    var k3 = b.fresh.var_(d, n.nat, "k")
    var witness = _exists_intro(d, hx, k3, sx == _app(suc, [k3]), xv, d.eq_refl(hx, sx))
    var step_case = d.or_right(sx == zero, witness)
    step_case = _generalize(d, _discharge(d, step_case, hx), x[0])
    var all_n = _mp(d, d.use(root, b.fact(_INDUCT), [shape]), [zero_case, step_case])
    x = b.fresh.fix(d, root, n.nat, "n")
    xv = x[1]
    var k5 = b.fresh.var_(d, n.nat, "k")
    var at_x = d.convert(_inst(d, all_n, [xv]), (xv == zero) | _ex([k5], xv == _app(suc, [k5])))
    proof = _generalize(d, at_x, x[0])
    _ = b.prove(d, "nat.cases", proof, budget)
