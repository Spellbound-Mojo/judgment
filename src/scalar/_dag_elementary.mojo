"""Elementary-function definitions over a proof-DAG session: the conservative F-1 definitions, generated
F-2 limits and branch-cut predicates.

Every definition is closed, so its binders (the argument and the nonfinite direction) are bound variables; each refers
to the earlier ones and to the carrier, power, and root definitions by their profile roles.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Session as _DagSession, lambda_ as dag_lambda
from ._primitive_tags import (
    _ZERO, _ONE, _PLUS, _TIMES, _NEG, _INV, _POW, _FINITE, _LT, _LE, _INDET, _CINF, _DINF, _IMAG, _EXP, _LOG,
)
from ._dag_classical import _DagProfile, _abandon
from ._dag_proofs import _DagProofs
from ._dag_x1 import _DagSyntax
from ._elementary_tables import _elementary_rows
from ._handles import _cut_names, _elementary_names


def _named(d: _DagSession, profile: _DagProfile, name: String, args: List[DagExpr]) raises LibError -> DagExpr:
    var result = d.import_symbol(profile.name(name))
    for a in args:
        result = result(a)
    return result


def _ite(d: _DagSession, profile: _DagProfile, s: _DagSyntax, condition: DagExpr, yes: DagExpr,
         no: DagExpr) raises LibError -> DagExpr:
    return d.import_symbol(profile.name("ite"), [s.scalar])(condition, yes, no)


def _elementary_formula(d: _DagSession, profile: _DagProfile, s: _DagSyntax, kind: Int,
                        x: DagExpr) raises LibError -> DagExpr:
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var two = s.op(_PLUS, [one, one])
    var half = s.op(_INV, [two])
    var imag = s.op(_IMAG, [])
    if kind < 4:
        var u = s.op(_TIMES, [imag, x]) if kind < 2 else x
        var positive = s.op(_EXP, [u])
        var negative = s.op(_EXP, [s.op(_NEG, [u])])
        var numerator = s.op(_PLUS, [positive, s.op(_NEG, [negative]) if kind % 2 == 0 else negative])
        var denominator = s.op(_TIMES, [two, imag]) if kind == 0 else two
        return s.op(_TIMES, [numerator, s.op(_INV, [denominator])])
    if kind < 12:
        var sine = _named(d, profile, "sin" if kind < 8 else "sinh", [x])
        var cosine = _named(d, profile, "cos" if kind < 8 else "cosh", [x])
        var operation = (kind - 4) % 4
        if operation < 2:
            return s.op(_TIMES, [sine if operation == 0 else cosine, s.op(_INV, [cosine if operation == 0 else sine])])
        return s.op(_INV, [cosine if operation == 2 else sine])
    if kind == 12:
        var square = s.op(_POW, [x, two])
        var root = _named(d, profile, "sqrt", [s.op(_PLUS, [one, s.op(_NEG, [square])])])
        return s.op(_TIMES, [s.op(_NEG, [imag]), s.op(_LOG, [s.op(_PLUS, [s.op(_TIMES, [imag, x]), root])])])
    if kind == 13:
        return s.op(_PLUS, [s.op(_TIMES, [_named(d, profile, "pi", []), half]),
                            s.op(_NEG, [_named(d, profile, "arcsin", [x])])])
    if kind == 14 or kind == 20:
        var u = s.op(_TIMES, [imag, x]) if kind == 14 else x
        var plus = s.op(_LOG, [s.op(_PLUS, [one, u])])
        var minus = s.op(_LOG, [s.op(_PLUS, [one, s.op(_NEG, [u])])])
        var difference = s.op(_PLUS, [minus, s.op(_NEG, [plus])]) if kind == 14 else s.op(
            _PLUS, [plus, s.op(_NEG, [minus])])
        if kind == 14:
            return s.op(_TIMES, [s.op(_TIMES, [imag, half]), difference])
        return s.op(_TIMES, [difference, half])
    if kind == 18:
        return s.op(_LOG, [s.op(_PLUS, [x, _named(d, profile, "sqrt", [s.op(_PLUS, [s.op(_POW, [x, two]), one])])])])
    if kind == 19:
        var left = _named(d, profile, "sqrt", [s.op(_PLUS, [x, one])])
        var right = _named(d, profile, "sqrt", [s.op(_PLUS, [x, s.op(_NEG, [one])])])
        return s.op(_LOG, [s.op(_PLUS, [x, s.op(_TIMES, [left, right])])])
    var target = String("arctan" if kind == 15 else "arccos" if kind == 16 else "arcsin" if kind == 17 else "arctanh"
                        if kind == 21 else "arccosh" if kind == 22 else "arcsinh")
    var result = _named(d, profile, target, [s.op(_INV, [x])])
    if kind == 15 or kind == 21:
        var value = s.op(_TIMES, [_named(d, profile, "pi", []), half])
        if kind == 21:
            value = s.op(_TIMES, [imag, value])
        result = _ite(d, profile, s, s.eq(x, zero), value, result)
    return result


def _elementary_value(d: _DagSession, profile: _DagProfile, s: _DagSyntax, code: Int) raises LibError -> DagExpr:
    if code < 4:
        return s.op(_INDET if code == 0 else _CINF if code == 1 else _ZERO if code == 2 else _ONE, [])
    if code < 7:
        var value = s.op(_ONE if code == 4 else _IMAG, [])
        return s.op(_NEG, [value]) if code == 4 or code == 6 else value
    if code < 11:
        var direction = s.op(_ONE if code < 9 else _IMAG, [])
        if code == 8 or code == 10:
            direction = s.op(_NEG, [direction])
        return s.op(_DINF, [direction])
    var one = s.op(_ONE, [])
    var half_pi = s.op(_TIMES, [_named(d, profile, "pi", []), s.op(_INV, [s.op(_PLUS, [one, one])])])
    var value = s.op(_TIMES, [s.op(_IMAG, []), half_pi]) if code >= 13 else half_pi
    return s.op(_NEG, [value]) if code == 12 or code == 14 else value


def _elementary_nonfinite(d: _DagSession, mut p: _DagProofs, profile: _DagProfile, x: DagExpr, row: List[Int],
                          frame: Optional[DagFrame] = None) raises LibError -> DagExpr:
    # G1 makes the witness direction unique up to a positive real factor, so its quadrant, and this table lookup,
    # is well defined. Over a fixed `x` (a proof's), the direction is fixed under `frame`, on `x`'s chain; in a
    # definition it is a bound variable.
    var s = p.s.copy()
    var direction_var: DagExpr
    if frame:
        direction_var = p.fix(d, frame.value(), s.scalar, "direction")[1]
    else:
        direction_var = p.fresh(d, "direction", s.scalar)
    var zero = s.op(_ZERO, [])
    var predicate = s.conj([s.op(_FINITE, [direction_var]), s.not_(s.eq(direction_var, zero)),
                            s.eq(x, s.op(_DINF, [direction_var]))])
    var epsilon = d.import_symbol(profile.name("epsilon"), [s.scalar])
    var direction = epsilon(dag_lambda(direction_var, predicate))
    var re_positive = s.op(_LT, [zero, _named(d, profile, "re", [direction])])
    var im_positive = s.op(_LT, [zero, _named(d, profile, "im", [direction])])
    var right = _ite(d, profile, s, im_positive, _elementary_value(d, profile, s, row[4]),
                     _elementary_value(d, profile, s, row[7]))
    var left = _ite(d, profile, s, im_positive, _elementary_value(d, profile, s, row[5]),
                    _elementary_value(d, profile, s, row[6]))
    var result = _ite(d, profile, s, re_positive, right, left)
    for i in range(3, -1, -1):
        result = _ite(d, profile, s, s.eq(x, _elementary_value(d, profile, s, 7 + i)),
                      _elementary_value(d, profile, s, row[i]), result)
    result = _ite(d, profile, s, s.eq(x, s.op(_CINF, [])), _elementary_value(d, profile, s, row[8]), result)
    return _ite(d, profile, s, s.eq(x, s.op(_INDET, [])), s.op(_INDET, []), result)


def _offcut_body(d: _DagSession, profile: _DagProfile, s: _DagSyntax, name: String,
                 x: DagExpr) raises LibError -> DagExpr:
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var minus_one = s.op(_NEG, [one])
    var real_axis = name != "arctan" and name != "arccot" and name != "arcsinh" and name != "arccsch"
    var u = _named(d, profile, "re" if real_axis else "im", [x])
    var v = _named(d, profile, "im" if real_axis else "re", [x])
    var condition: DagExpr
    if name == "log" or name == "sqrt" or name == "arccosh":
        condition = s.op(_LE if name == "log" else _LT, [u, one if name == "arccosh" else zero])
    elif name == "arcsech":
        condition = s.or_(s.op(_LT, [one, u]), s.op(_LT, [u, zero]))
    elif name == "arccot" or name == "arcsec" or name == "arccsc" or name == "arccoth" or name == "arccsch":
        var positive = s.conj([s.op(_LT, [zero, u]), s.op(_LT, [u, one])])
        var negative = s.conj([s.op(_LT, [minus_one, u]), s.op(_LT, [u, zero])])
        condition = s.or_(positive, negative)
    else:
        condition = s.or_(s.op(_LT, [one, u]), s.op(_LT, [u, minus_one]))
    return s.not_(s.conj([s.eq(v, zero), condition]))


def _elementary_definitions_into(d: _DagSession, mut p: _DagProofs, mut profile: _DagProfile) raises LibError:
    """The 24 elementary functions, then the branch-cut predicates `offcut_<name>`,
    transparent, in order, each recorded as a role as it is defined (later ones use earlier ones).

    The definitions are made in one transaction, committed whole or discarded on failure, and the roles are added
    to `profile` only on success (G9).
    """
    var s = p.s.copy()
    var names = _elementary_names()
    var rows = _elementary_rows()
    var built = profile.copy()
    var since = len(built.entries)
    var tx = d.transaction()
    try:
        for i in range(len(names)):
            var x = p.fresh(d, "x", s.scalar)
            var formula = _elementary_formula(d, built, s, i, x)
            var nonfinite = _elementary_nonfinite(d, p, built, x, rows[i])
            var body = _ite(d, built, s, s.op(_FINITE, [x]), formula, nonfinite)
            var name = String("scalar.", names[i])
            var definition = d.define(name, dag_lambda(x, body))
            built.record(names[i], name, definition.equation())
        for cut in _cut_names():
            var x = p.fresh(d, "x", s.scalar)
            var name = String("scalar.offcut_", cut)
            var definition = d.define(name, dag_lambda(x, _offcut_body(d, built, s, cut, x)))
            built.record(String("offcut_", cut), name, definition.equation())
        built.commit(tx, since)
    except e:
        raise _abandon(tx, e^)
    profile = built^
