"""The statements of Scalar's rational literal laws R1–P4 over a proof-DAG session.

`_dag_literal_schema(k, code, …)` builds law `code`'s statement for the
literal kind's carrier, domain and bindings. The kernel checks each cited
law against its own schema (`judgment_core.checker.literal_kinds`) when it
admits the literal kind, so a statement here that drifts from the kernel's
is refused there. Polynomial schemas are outside this module.
"""
from judgment_core import CoreName, LiteralOp
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, TypeExpr as DagType, Session as _DagSession, forall as dag_forall, iff as dag_iff, implies as dag_implies,
)
from termbank import Budget
from ._dag_classical import _FRESH_TRIES
from ._dag_x1 import _apply


@fieldwise_init
struct _DagSchema(Copyable, Movable):
    var variables: List[DagExpr]

    def app(self, k: _DagSession, head: DagExpr, args: List[DagExpr], mut call: Budget) raises -> DagExpr:
        call.charge(1)
        return _apply(head, args)

    def forall(self, k: _DagSession, count: Int, body: DagExpr, mut call: Budget) raises -> DagExpr:
        var result = body
        for i in range(2, 2 - count, -1):
            result = dag_forall(self.variables[i], result)
        return result

    def eq(self, k: _DagSession, a: DagExpr, b: DagExpr, mut call: Budget) raises -> DagExpr:
        call.charge(1)
        return a == b

    def connective(self, k: _DagSession, name: CoreName, args: List[DagExpr], mut call: Budget) raises -> DagExpr:
        call.charge(1)
        if name == CoreName.NOT:
            return ~args[0]
        if name == CoreName.OR:
            return args[0] | args[1]
        if name == CoreName.AND:
            return args[0] & args[1]
        if name == CoreName.IFF:
            return dag_iff(args[0], args[1])
        if name == CoreName.IMP:
            return dag_implies(args[0], args[1])
        raise LibError(LibErrorKind.SHAPE, "a connective the literal schemas do not use")

    def imp(self, k: _DagSession, a: DagExpr, b: DagExpr, mut call: Budget) raises -> DagExpr:
        return self.connective(k, CoreName.IMP, [a, b], call)


def _dag_literal_schema(k: _DagSession, code: Int, carrier: DagType, domain: DagExpr, bindings: List[DagExpr], mut call: Budget) raises -> DagExpr:
    if code < 0 or code >= 24 or len(bindings) != 10:
        raise LibError(LibErrorKind.SHAPE, "invalid scalar literal schema request")
    # The statement is closed: its variables are bound ones, named apart per law and per attempt (a used name, even
    # a rolled-back construction's, is skipped; `bound_var` refuses SHAPE only for a used name).
    var variables = List[DagExpr]()
    var attempt = 0
    while len(variables) < 3:
        if attempt == _FRESH_TRIES:
            raise LibError(LibErrorKind.LIMIT, String("no fresh names for literal law ", code, " within ",
                                                     _FRESH_TRIES, " tries"))
        var i = len(variables)
        try:
            variables.append(k.bound_var(String("literal_schema.", code, ".", attempt, ".", i), carrier))
        except e:
            if e.kind != LibErrorKind.SHAPE:
                raise e
            attempt += 1
    var q = _DagSchema(variables.copy())
    var zero = bindings[Int(LiteralOp.ZERO.code)]
    var one = bindings[Int(LiteralOp.ONE.code)]
    var add = bindings[Int(LiteralOp.ADD.code)]
    var mul = bindings[Int(LiteralOp.MUL.code)]
    var negate = bindings[Int(LiteralOp.NEG.code)]
    var lt = bindings[Int(LiteralOp.LT.code)]
    var le = bindings[Int(LiteralOp.LE.code)]
    var inverse = bindings[Int(LiteralOp.INV.code)]
    var pow = bindings[Int(LiteralOp.POW.code)]
    var expo = bindings[Int(LiteralOp.EXPONENT.code)]
    # The variables: in a statement over n variables, variable j (from the outermost) is bound variable n-1-j.
    var v0 = variables[2]
    var v1 = variables[1]
    var v2 = variables[0]

    if code == 0 or code == 1:
        return _holds(k, q, domain, zero if code == 0 else one, call)
    if code == 2 or code == 3:
        var x = v1
        var y = v0
        var r = _holds(k, q, domain, q.app(k, add if code == 2 else mul, [x, y], call), call)
        return q.forall(k, 2, _guard(k, q, domain, [x, y], r, call), call)
    if code == 4:
        var r = _holds(k, q, domain, q.app(k, negate, [v0], call), call)
        return q.forall(k, 1, _guard(k, q, domain, [v0], r, call), call)
    if code == 5:
        var r = q.eq(k, q.app(k, add, [v0, q.app(k, negate, [v0], call)], call), zero, call)
        return q.forall(k, 1, _guard(k, q, domain, [v0], r, call), call)
    if code == 6:
        var x = v2
        var y = v1
        var w = v0
        var left = q.app(k, mul, [x, q.app(k, add, [y, w], call)], call)
        var right = q.app(k, add, [q.app(k, mul, [x, y], call), q.app(k, mul, [x, w], call)], call)
        return q.forall(k, 3, _guard(k, q, domain, [x, y, w], q.eq(k, left, right, call), call), call)
    if code == 7:
        var r = q.connective(k, CoreName.NOT, [q.app(k, lt, [v0, v0], call)], call)
        return q.forall(k, 1, _guard(k, q, domain, [v0], r, call), call)
    if code == 8:
        var x = v2
        var y = v1
        var w = v0
        var r = q.imp(k, q.app(k, lt, [x, y], call), q.imp(k, q.app(k, lt, [y, w], call), q.app(k, lt, [x, w], call), call), call)
        return q.forall(k, 3, _guard(k, q, domain, [x, y, w], r, call), call)
    if code == 9:
        var x = v1
        var y = v0
        var r = q.connective(
            k, CoreName.OR,
            [q.app(k, lt, [x, y], call), q.connective(k, CoreName.OR, [q.eq(k, x, y, call), q.app(k, lt, [y, x], call)], call)],
            call,
        )
        return q.forall(k, 2, _guard(k, q, domain, [x, y], r, call), call)
    if code == 10:
        var x = v2
        var y = v1
        var w = v0
        var r = q.imp(k, q.app(k, lt, [x, y], call), q.app(k, lt, [q.app(k, add, [x, w], call), q.app(k, add, [y, w], call)], call), call)
        return q.forall(k, 3, _guard(k, q, domain, [x, y, w], r, call), call)
    if code == 11:
        var x = v1
        var y = v0
        var r = q.imp(k, q.app(k, lt, [zero, x], call), q.imp(k, q.app(k, lt, [zero, y], call), q.app(k, lt, [zero, q.app(k, mul, [x, y], call)], call), call), call)
        return q.forall(k, 2, _guard(k, q, domain, [x, y], r, call), call)
    if code == 12:
        return q.app(k, lt, [zero, one], call)
    if code == 13:
        var x = v1
        var y = v0
        var right = q.connective(k, CoreName.OR, [q.app(k, lt, [x, y], call), q.eq(k, x, y, call)], call)
        var r = q.connective(k, CoreName.IFF, [q.app(k, le, [x, y], call), right], call)
        return q.forall(k, 2, _guard(k, q, domain, [x, y], r, call), call)
    if code == 14:
        var nonzero = q.connective(k, CoreName.NOT, [q.eq(k, v0, zero, call)], call)
        var r = q.imp(k, nonzero, _holds(k, q, domain, q.app(k, inverse, [v0], call), call), call)
        return q.forall(k, 1, _guard(k, q, domain, [v0], r, call), call)
    if code == 15:
        var nonzero = q.connective(k, CoreName.NOT, [q.eq(k, v0, zero, call)], call)
        var r = q.imp(k, nonzero, q.eq(k, q.app(k, mul, [v0, q.app(k, inverse, [v0], call)], call), one, call), call)
        return q.forall(k, 1, _guard(k, q, domain, [v0], r, call), call)
    if code == 16:
        return q.app(k, expo, [zero], call)
    if code == 17:
        var r = q.imp(k, q.app(k, expo, [v0], call), q.app(k, expo, [q.app(k, add, [v0, one], call)], call), call)
        return q.forall(k, 1, r, call)
    if code == 18:
        var r = q.imp(k, q.app(k, expo, [v0], call), q.app(k, expo, [q.app(k, negate, [v0], call)], call), call)
        return q.forall(k, 1, r, call)
    if code == 19:
        var r = q.imp(k, q.app(k, expo, [v0], call), _holds(k, q, domain, v0, call), call)
        return q.forall(k, 1, r, call)
    if code == 20:
        var nonzero = q.connective(k, CoreName.NOT, [q.eq(k, v0, zero, call)], call)
        var r = q.imp(k, nonzero, q.eq(k, q.app(k, pow, [v0, zero], call), one, call), call)
        return q.forall(k, 1, _guard(k, q, domain, [v0], r, call), call)
    if code == 21:
        var x = v1
        var n = v0
        var nonzero = q.connective(k, CoreName.NOT, [q.eq(k, x, zero, call)], call)
        var left = q.app(k, pow, [x, q.app(k, add, [n, one], call)], call)
        var right = q.app(k, mul, [x, q.app(k, pow, [x, n], call)], call)
        var r = q.imp(k, q.app(k, expo, [n], call), q.imp(k, nonzero, q.imp(k, q.app(k, le, [zero, n], call), q.eq(k, left, right, call), call), call), call)
        return q.forall(k, 2, _guard(k, q, domain, [x], r, call), call)
    if code == 22:
        var r = q.imp(k, q.app(k, expo, [v0], call), q.imp(k, q.app(k, lt, [zero, v0], call), q.eq(k, q.app(k, pow, [zero, v0], call), zero, call), call), call)
        return q.forall(k, 1, r, call)
    # code 23: P4
    var x = v1
    var n = v0
    var nonzero = q.connective(k, CoreName.NOT, [q.eq(k, x, zero, call)], call)
    var left = q.app(k, pow, [x, q.app(k, negate, [n], call)], call)
    var right = q.app(k, inverse, [q.app(k, pow, [x, n], call)], call)
    var r = q.imp(k, q.app(k, expo, [n], call), q.imp(k, nonzero, q.imp(k, q.app(k, lt, [zero, n], call), q.eq(k, left, right, call), call), call), call)
    return q.forall(k, 2, _guard(k, q, domain, [x], r, call), call)


def _holds(k: _DagSession, q: _DagSchema, domain: DagExpr, t: DagExpr, mut call: Budget) raises -> DagExpr:
    return q.app(k, domain, [t], call)


def _guard(k: _DagSession, q: _DagSchema, domain: DagExpr, vars: List[DagExpr], body: DagExpr, mut call: Budget) raises -> DagExpr:
    var t = body
    var i = len(vars) - 1
    while i >= 0:
        t = q.imp(k, q.app(k, domain, [vars[i]], call), t, call)
        i -= 1
    return t
