"""Scalar domain definitions (Definition O-2) and domain theorems over a proof-DAG session.

The definitions are closed, so their binders are bound variables; the theorems that need `integer_real`
(`integer_real` and the integer closures) go through `_finite_neg_back`'s class analysis.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import move_to as _move_to
from ._primitive_tags import _ZERO, _ONE, _TIMES, _INV, _DINF, _LT, _LE
from ._dag_classical import _DagProfile
from ._dag_integers import (
    _integer_add, _integer_discrete, _integer_mul, _integer_neg, _integer_pred, _integer_real, _integer_succ,
)
from ._dag_naturals import _integer, _nat, _nat_bounds, _nat_pred
from ._dag_order import _g3
from ._dag_proofs import _DagProofs
from ._dag_x1 import _ext_body


def _domain_definition_names() -> List[String]:
    return ["natural", "rational", "positive", "negative", "nonnegative", "ext"]


def _domain_names() -> List[String]:
    return ["lt_irrefl", "lt_ext", "integer_real", "nat0_nonneg", "nat0_pred", "integer_succ", "integer_pred",
            "integer_neg", "integer_discrete", "integer_add", "integer_mul", "positive_infinity"]


def _domain_definitions_into(d: _DagSession, mut p: _DagProofs, mut profile: _DagProfile) raises LibError:
    """The six domain predicates, transparent, in order, each recorded as a role."""
    var s = p.s.copy()
    var x = p.fresh(d, "x", s.scalar)
    var a = p.fresh(d, "p", s.scalar)
    var b = p.fresh(d, "q", s.scalar)
    var zero = s.op(_ZERO, [])
    var integer = d.import_symbol(profile.name("integer"))
    var rational = s.conj([integer(a), integer(b), s.not_(s.eq(b, zero)),
                           s.eq(x, s.op(_TIMES, [a, s.op(_INV, [b])]))])
    rational = s.quantify(False, [a, b], rational)
    var bodies: List[DagExpr] = [
        d.import_symbol(profile.name("nat0"))(x), rational, s.op(_LT, [zero, x]), s.op(_LT, [x, zero]),
        s.op(_LE, [zero, x]), _ext_body(s, x),
    ]
    var names = _domain_definition_names()
    for i in range(len(names)):
        var name = String("scalar.", names[i])
        var definition = d.define(name, dag_lambda(x, bodies[i]))
        profile.record(names[i], name, definition.equation())


def _dag_domain_proof(d: _DagSession, mut p: _DagProofs, kind: Int) raises LibError -> DagStep:
    """The domain theorem `kind` at the base frame.

    Args:
        d: The session, with the domain definitions.
        p: The adapter over a profile with them.
        kind: The theorem, in `_domain_names`' order.

    Returns:
        Its closed step.

    Raises:
        LibError: `SHAPE` for an unknown kind; what the steps raise.
    """
    var s = p.s.copy()
    var root = d.base()
    if kind == 0:
        return p.clause(d, root, "G5", 3, 6, [])
    var zero = s.op(_ZERO, [])
    if kind == 11:
        var positive = s.op(_DINF, [s.op(_ONE, [])])
        var between = p.clause(d, root, "G5", 1, 6, [zero])
        var proof = d.and_right(d.imp_elim(between, _g3(d, p, root, 1, [], [])))
        var predicate = d.import_symbol(p.profile.name("positive"))
        return d.convert(proof, predicate(positive), [predicate])
    if kind == 1:
        var bx = p.fresh(d, "x", s.scalar)
        var by = p.fresh(d, "y", s.scalar)
        var ext = d.import_symbol(p.profile.name("ext"))
        var body = s.imp(s.op(_LT, [bx, by]), s.conj([ext(bx), ext(by)]))
        body = s.quantify(True, [bx, by], body)
        return d.convert(p.clause(d, root, "G5", 0, 6, []), body, [ext])
    var x = p.fix(d, root, s.scalar, "x")
    var xt = x[1]
    if kind == 3 or kind == 4:
        var h = p.assume(d, x[0], _nat(d, p, xt))
        var natural = d.hypothesis(h)
        var proof: DagStep
        var frames: List[DagFrame] = [h, x[0]]
        if kind == 3:
            proof = _nat_bounds(d, p, h, xt, natural)
        else:
            var nz = p.assume(d, h, s.not_(s.eq(xt, zero)))
            proof = _nat_pred(d, p, nz, xt, natural, d.hypothesis(nz))
            frames = [nz, h, x[0]]
        return d.discharge(_move_to(d, proof, frames[0]), frames)
    if kind == 8 or kind == 9 or kind == 10:
        var y = p.fix(d, x[0], s.scalar, "y")
        var yt = y[1]
        var h = p.assume(d, y[0], s.conj([_integer(d, p, xt), _integer(d, p, yt)]))
        var ix = d.and_left(d.hypothesis(h))
        var iy = d.and_right(d.hypothesis(h))
        var rx = _integer_real(d, p, h, xt, ix)
        var ry = _integer_real(d, p, h, yt, iy)
        var proof: DagStep
        var frames: List[DagFrame] = [h, y[0], x[0]]
        if kind == 8:
            var lt = p.assume(d, h, s.op(_LT, [xt, yt]))
            proof = _integer_discrete(d, p, lt, xt, yt, ix, iy, rx, ry, d.hypothesis(lt))
            frames = [lt, h, y[0], x[0]]
        elif kind == 9:
            proof = _integer_add(d, p, h, xt, yt, ix, iy, rx, ry)
        else:
            proof = _integer_mul(d, p, h, xt, yt, ix, iy, rx, ry)
        return d.discharge(_move_to(d, proof, frames[0]), frames)
    if kind != 2 and kind != 5 and kind != 6 and kind != 7:
        raise LibError(LibErrorKind.SHAPE, String("unknown domain theorem ", kind))
    var h = p.assume(d, x[0], _integer(d, p, xt))
    var integer = d.hypothesis(h)
    var real = _integer_real(d, p, h, xt, integer)
    var proof = real
    if kind == 5:
        proof = _integer_succ(d, p, h, xt, integer, real)
    elif kind == 6:
        proof = _integer_pred(d, p, h, xt, integer, real)
    elif kind == 7:
        proof = _integer_neg(d, p, h, xt, integer, real)
    return d.discharge(_move_to(d, proof, h), [h, x[0]])
