"""The formal polynomial theory over a proof-DAG session (Definition P-4), declared exactly as specified.

`Poly`, its eight constants, the ACU laws of `padd` and `pmul`, the literal laws Q1–Q8, both ACU operators, the
`FORMAL_POLYNOMIAL` literal kind over the rational kind (found by name), `peval` and its six evaluation axioms. Every
statement is closed, so its variables are bound. The ACU operators and the literal kind are not roles. Every axiom is
declared with `Session.profile_axiom` and classified as `PROFILE_AXIOM`.
"""
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow, forall as dag_forall, implies as dag_implies,
)
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _POW, _FINITE, _REAL, _LE
from ._dag_classical import _DagProfile, _abandon
from ._dag_proofs import _DagProofs
from ._dag_x1 import _apply


def _poly_names() -> List[String]:
    return ["pzero", "pone", "padd", "pmul", "pneg", "ppow", "X", "pconst"]


def _op(d: _DagSession, name: String, args: List[DagExpr]) raises LibError -> DagExpr:
    return _apply(d.import_symbol(String("scalar.poly.", name)), args)


def _axiom(d: _DagSession, mut profile: _DagProfile, name: String, variables: List[DagExpr],
           body: DagExpr) raises LibError -> DagFact:
    # The body closed over the variables, outermost first, declared as a profile axiom (X5.1) and recorded.
    var statement = body
    for i in range(len(variables)):
        statement = dag_forall(variables[len(variables) - 1 - i], statement)
    var full = String("scalar.poly.", name)
    var fact = d.profile_axiom(full, statement)
    profile.record(String("poly.", name), full, fact)
    return fact


def _poly_into(d: _DagSession, mut profile: _DagProfile) raises LibError:
    var p = _DagProofs(d, profile, "scalar.poly")
    var s = p.s.copy()
    var carrier = d.declare_type("scalar.poly.Poly")
    profile.record("poly.Poly", "scalar.poly.Poly", carrier)
    var scalar = s.scalar
    var unary = dag_arrow(carrier, carrier)
    var binary = dag_arrow(carrier, unary)
    var types: List[DagType] = [carrier, carrier, binary, binary, unary, dag_arrow(carrier, dag_arrow(scalar, carrier)),
                                dag_arrow(scalar, carrier), dag_arrow(scalar, carrier)]
    var names = _poly_names()
    for i in range(len(names)):
        var full = String("scalar.poly.", names[i])
        profile.record(String("poly.", names[i]), full, d.symbol(full, types[i]))
    var laws = List[DagFact]()
    for op in ["padd", "pmul"]:
        var x = p.fresh(d, "v", carrier)
        var y = p.fresh(d, "v", carrier)
        var z = p.fresh(d, "v", carrier)
        var equation = _op(d, op, [_op(d, op, [x, y]), z]) == _op(d, op, [x, _op(d, op, [y, z])])
        laws.append(_axiom(d, profile, String(op, "_assoc"), [x, y, z], equation))
        equation = _op(d, op, [x, y]) == _op(d, op, [y, x])
        laws.append(_axiom(d, profile, String(op, "_comm"), [x, y], equation))
        equation = _op(d, op, [_op(d, "pzero" if op == "padd" else "pone", []), x]) == x
        laws.append(_axiom(d, profile, String(op, "_unit"), [x], equation))
    var qs = List[Tuple[LiteralLaw, DagFact]]()
    for number in range(1, 9):
        var kinds = List[DagType]()
        if number == 1 or number == 7:
            kinds = [carrier]
        elif number == 2:
            kinds = [carrier, carrier, carrier]
        elif number == 5 or number == 6:
            kinds = [scalar, scalar]
        elif number == 8:
            kinds = [carrier, scalar]
        var xs = List[DagExpr]()
        for kind in kinds:
            xs.append(p.fresh(d, "v", kind))
        var statement: DagExpr
        if number == 1:
            statement = _op(d, "padd", [xs[0], _op(d, "pneg", [xs[0]])]) == _op(d, "pzero", [])
        elif number == 2:
            var x = xs[0]
            var y = xs[1]
            var z = xs[2]
            statement = _op(d, "pmul", [x, _op(d, "padd", [y, z])]) == _op(d, "padd", [_op(d, "pmul", [x, y]),
                                                                                          _op(d, "pmul", [x, z])])
        elif number == 3 or number == 4:
            statement = _op(d, "pconst", [s.op(_ZERO if number == 3 else _ONE, [])]) == _op(
                d, "pzero" if number == 3 else "pone", [])
        elif number == 5 or number == 6:
            var x = xs[0]
            var y = xs[1]
            statement = _op(d, "pconst", [s.op(_PLUS if number == 5 else _TIMES, [x, y])]) == _op(
                d, "padd" if number == 5 else "pmul", [_op(d, "pconst", [x]), _op(d, "pconst", [y])])
            statement = dag_implies(s.op(_REAL, [y]), statement)
            statement = dag_implies(s.op(_REAL, [x]), statement)
        elif number == 7:
            statement = _op(d, "ppow", [xs[0], s.op(_ZERO, [])]) == _op(d, "pone", [])
        else:
            var x = xs[0]
            var n = xs[1]
            var successor = s.op(_PLUS, [n, s.op(_ONE, [])])
            statement = _op(d, "ppow", [x, successor]) == _op(d, "pmul", [x, _op(d, "ppow", [x, n])])
            statement = dag_implies(s.op(_LE, [s.op(_ZERO, []), n]), statement)
            statement = dag_implies(d.import_symbol(profile.name("integer"))(n), statement)
        qs.append((LiteralLaw(UInt8(5), UInt8(number)), _axiom(d, profile, String("Q", number), xs, statement)))
    for i in range(2):
        var operator = d.import_symbol(String("scalar.poly.", "padd" if i == 0 else "pmul"))
        var unit = _op(d, "pzero" if i == 0 else "pone", [])
        _ = d.acu_operator(operator, unit, laws[3 * i], laws[3 * i + 1], laws[3 * i + 2])
    var bindings: List[Tuple[LiteralOp, DagExpr]] = [
        (LiteralOp.ZERO, _op(d, "pzero", [])), (LiteralOp.ONE, _op(d, "pone", [])),
        (LiteralOp.ADD, _op(d, "padd", [])), (LiteralOp.MUL, _op(d, "pmul", [])),
        (LiteralOp.NEG, _op(d, "pneg", [])), (LiteralOp.POW, _op(d, "ppow", [])),
        (LiteralOp.INDET, _op(d, "X", [])), (LiteralOp.COEFF, _op(d, "pconst", [])),
    ]
    var base = d.literal_kind_named("scalar.rationals")
    _ = d.literal_kind("scalar.poly.polynomials", LiteralImpl.FORMAL_POLYNOMIAL, carrier, None, bindings, qs, base)
    var env = dag_arrow(scalar, scalar)
    var peval = d.symbol("scalar.poly.peval", dag_arrow(carrier, dag_arrow(env, scalar)))
    profile.record("poly.peval", "scalar.poly.peval", peval)
    var integer = d.import_symbol(profile.name("integer"))
    for name in ["X", "pconst", "add", "mul", "neg", "pow"]:
        var kinds: List[DagType] = [carrier, env]
        if name == "X" or name == "pconst":
            kinds = [scalar, env]
        elif name == "add" or name == "mul":
            kinds = [carrier, carrier, env]
        elif name == "pow":
            kinds = [carrier, scalar, env]
        var xs = List[DagExpr]()
        for kind in kinds:
            xs.append(p.fresh(d, "v", kind))
        var x = xs[0]
        var rho = xs[len(xs) - 1]
        var statement: DagExpr
        if name == "X" or name == "pconst":
            statement = peval(_op(d, name, [x]), rho) == (rho(x) if name == "X" else x)
            var guard = integer(x) if name == "X" else s.op(_FINITE, [x]) & s.op(_REAL, [x])
            statement = dag_implies(guard, statement)
        else:
            var values: List[DagExpr] = [x]
            var evaluations: List[DagExpr] = [peval(x, rho)]
            if name != "neg":
                var y = xs[1]
                values.append(y)
                evaluations.append(y if name == "pow" else peval(y, rho))
            var primitive = _PLUS if name == "add" else _TIMES if name == "mul" else _NEG if name == "neg" else _POW
            statement = peval(_op(d, String("p", name), values), rho) == s.op(primitive, evaluations)
            if name == "pow":
                var n = xs[1]
                statement = dag_implies(s.op(_LE, [s.op(_ONE, []), n]), statement)
                statement = dag_implies(integer(n), statement)
            var i = p.fresh(d, "i", scalar)
            var finite_env = dag_forall(i, dag_implies(integer(i), s.op(_FINITE, [rho(i)])))
            statement = dag_implies(finite_env, statement)
        _ = _axiom(d, profile, String("eval_", name), xs, statement)


def _dag_build_poly(d: _DagSession, var profile: _DagProfile) raises LibError -> _DagProfile:
    """Declare Definition P-4 over a profile with a rational literal kind, all of it or nothing (G9).

    Args:
        d: The session, with the rational kind (`scalar.rationals`).
        profile: The profile; the polynomial roles (`poly.<name>`) are added.

    Returns:
        The profile with the polynomial roles.

    Raises:
        LibError: `NO_MATCH` without the rational kind; what the session refuses. The transaction is discarded first
            and no polynomial role remains.
    """
    var since = len(profile.entries)
    var tx = d.transaction()
    try:
        _poly_into(d, profile)
        profile.commit(tx, since)
        return profile^
    except e:
        raise _abandon(tx, e^)
