"""Concrete ring, field, and finite-environment evaluation statement patterns over the bank session.

The four schemas, with their slot names, types and law statements. A law pattern is a closed proposition built in the
session: its universals are fresh bound variables (`bound_var`), quantified with `forall` outermost first.
"""
from std.collections import Dict
from termbank import Budget

from .errors import LibError, LibErrorKind
from ._ws_rows import TypeExpr
from ._ws_handles import Expr, dag_arrow, forall, dag_iff, implies
from .ws_session import Session
from ._dag_bundle_records import (
    BundleSchema, LawBundle, StatementPattern, TypePattern, _charge,
)
from ._dag_derived import _fresh_var, fresh_name
from ._dag_equalities import _apply as _ap
from ._dag_matching import _type_handle, _type_node
from ._dag_views import TypeView, dag_type_view


def _kind(d: Session, e: Expr) raises LibError -> TypeExpr:
    # An expression's type, as the engine types its node.
    var memo = Dict[UInt32, UInt32]()
    return _type_handle(d, _type_node(d, e, memo))


def _carrier(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    return _kind(d, b.constant(d, "zero", budget))


def _scalar(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    return _kind(d, b.constant(d, "scalar_zero", budget))


def _arrow(types: List[TypeExpr], mut budget: Budget) raises LibError -> TypeExpr:
    var result = types[len(types) - 1]
    for i in range(len(types) - 2, -1, -1):
        _charge(budget)
        result = dag_arrow(types[i], result)
    return result


def _unary(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    var t = _carrier(d, b, budget)
    return _arrow([t, t], budget)


def _binary(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    var t = _carrier(d, b, budget)
    return _arrow([t, t, t], budget)


def _relation(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    var t = _carrier(d, b, budget)
    return _arrow([t, t, d.prop_type()], budget)


def _predicate(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    return _arrow([_carrier(d, b, budget), d.prop_type()], budget)


def _scalar_binary(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    var t = _scalar(d, b, budget)
    return _arrow([t, t, t], budget)


def _scalar_predicate(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    return _arrow([_scalar(d, b, budget), d.prop_type()], budget)


def _pconst_type(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    return _arrow([_scalar(d, b, budget), _carrier(d, b, budget)], budget)


def _peval_type(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    var s = _scalar(d, b, budget)
    var env = _arrow([s, s], budget)
    return _arrow([_carrier(d, b, budget), env, s], budget)


def _base_type(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    var type = _kind(d, b.constant(d, "coeff", budget))
    var v = dag_type_view(d, type, budget)
    if v.kind() != TypeView.ARROW:
        raise LibError(LibErrorKind.SHAPE, "coeff must be a coefficient embedding")
    var domain = v.arrow()[0]
    return domain


def _coeff_type(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    return _arrow([_base_type(d, b, budget), _carrier(d, b, budget)], budget)


def _pow_type(d: Session, b: LawBundle, mut budget: Budget) raises LibError -> TypeExpr:
    var t = _carrier(d, b, budget)
    return _arrow([t, _base_type(d, b, budget), t], budget)


def _apply(f: Expr, args: List[Expr], mut budget: Budget) raises LibError -> Expr:
    _charge(budget, UInt64(len(args)) + 1)
    return _ap(f, args)


def _eq(a: Expr, b: Expr, mut budget: Budget) raises LibError -> Expr:
    _charge(budget, 3)
    return a.__eq__(b)


def _imp(a: Expr, b: Expr, mut budget: Budget) raises LibError -> Expr:
    _charge(budget, 3)
    return implies(a, b)


def _or(a: Expr, b: Expr, mut budget: Budget) raises LibError -> Expr:
    _charge(budget, 3)
    return a | b


def _not(a: Expr, mut budget: Budget) raises LibError -> Expr:
    _charge(budget, 2)
    return ~a


def _quantify(variables: List[Expr], body: Expr, mut budget: Budget) raises LibError -> Expr:
    var result = body
    for i in range(len(variables) - 1, -1, -1):
        _charge(budget)
        result = forall(variables[i], result)
    return result


def _fixes(d: Session, types: List[TypeExpr], mut budget: Budget) raises LibError -> List[Expr]:
    # Fresh bound variables, one per type, for a closed pattern's universals.
    var result = List[Expr]()
    for type in types:
        _charge(budget)
        result.append(_fresh_var(d, "x", type))
    return result^


def _literal_law(d: Session, b: LawBundle, family: Int, number: Int,
                 mut budget: Budget) raises LibError -> Expr:
    var t = _carrier(d, b, budget)
    var zero = b.constant(d, "zero", budget)
    var one = b.constant(d, "one", budget)
    var add = b.constant(d, "add", budget)
    var mul = b.constant(d, "mul", budget)
    var neg = b.constant(d, "neg", budget)
    var domain: Optional[Expr] = None
    if b._constant_index("domain", budget):
        domain = b.constant(d, "domain", budget)
    var arity = 1
    if family == 0:
        arity = 0 if number < 3 else 2 if number < 5 else 3 if number == 7 else 1
    elif family == 1:
        arity = 0 if number == 6 else 1 if number == 1 else 3 if number == 2 or number == 4 else 2
    var types = List[TypeExpr](length=arity, fill=t)
    var fixed = _fixes(d, types, budget)
    var x = fixed[0] if arity > 0 else zero
    var y = fixed[1] if arity > 1 else zero
    var z = fixed[2] if arity > 2 else zero
    var body: Expr
    if family == 0:
        if number <= 5:
            if not domain:
                raise LibError(LibErrorKind.FORMAT, "A closure law requires a domain slot")
            var value = zero if number == 1 else one
            if number == 3 or number == 4:
                value = _apply(add if number == 3 else mul, [x, y], budget)
            elif number == 5:
                value = _apply(neg, [x], budget)
            body = _apply(domain.value(), [value], budget)
        elif number == 6:
            var negative = _apply(neg, [x], budget)
            var sum = _apply(add, [x, negative], budget)
            body = _eq(sum, zero, budget)
        else:
            var sum = _apply(add, [y, z], budget)
            var lhs = _apply(mul, [x, sum], budget)
            var xy = _apply(mul, [x, y], budget)
            var xz = _apply(mul, [x, z], budget)
            var rhs = _apply(add, [xy, xz], budget)
            body = _eq(lhs, rhs, budget)
    elif family == 1:
        var lt = b.constant(d, "lt", budget)
        var le = b.constant(d, "le", budget)
        if number == 1:
            body = _not(_apply(lt, [x, x], budget), budget)
        elif number == 2:
            var xy = _apply(lt, [x, y], budget)
            var yz = _apply(lt, [y, z], budget)
            var xz = _apply(lt, [x, z], budget)
            body = _imp(xy, _imp(yz, xz, budget), budget)
        elif number == 3:
            var xy = _apply(lt, [x, y], budget)
            var eq = _eq(x, y, budget)
            var yx = _apply(lt, [y, x], budget)
            body = _or(xy, _or(eq, yx, budget), budget)
        elif number == 4:
            var xy = _apply(lt, [x, y], budget)
            var xz = _apply(add, [x, z], budget)
            var yz = _apply(add, [y, z], budget)
            var conclusion = _apply(lt, [xz, yz], budget)
            body = _imp(xy, conclusion, budget)
        elif number == 5:
            var pos_x = _apply(lt, [zero, x], budget)
            var pos_y = _apply(lt, [zero, y], budget)
            var product = _apply(mul, [x, y], budget)
            var conclusion = _apply(lt, [zero, product], budget)
            body = _imp(pos_x, _imp(pos_y, conclusion, budget), budget)
        elif number == 6:
            body = _apply(lt, [zero, one], budget)
        else:
            var lhs = _apply(le, [x, y], budget)
            var strict = _apply(lt, [x, y], budget)
            var eq = _eq(x, y, budget)
            var rhs = _or(strict, eq, budget)
            _charge(budget, 3)
            body = dag_iff(lhs, rhs)
    else:
        var inv = b.constant(d, "inv", budget)
        var inverse = _apply(inv, [x], budget)
        var nonzero = _not(_eq(x, zero, budget), budget)
        if number == 1:
            if not domain:
                raise LibError(LibErrorKind.FORMAT, "Inverse closure requires a domain slot")
            body = _apply(domain.value(), [inverse], budget)
        else:
            var product = _apply(mul, [x, inverse], budget)
            body = _eq(product, one, budget)
        body = _imp(nonzero, body, budget)
    if domain:
        for i in range(arity - 1, -1, -1):
            _charge(budget)
            var condition = _apply(domain.value(), [fixed[i]], budget)
            body = _imp(condition, body, budget)
    return _quantify(fixed, body, budget)


def _law[family: Int, number: Int](d: Session, b: LawBundle, mut budget: Budget) raises LibError -> Expr:
    """Build law `number` of literal family `family` (0 R, 1 O, 2 F) as a `StatementPatternBuilder`."""
    return _literal_law(d, b, family, number, budget)


def _evaluation(d: Session, b: LawBundle, number: Int, mut budget: Budget) raises LibError -> Expr:
    var poly = _carrier(d, b, budget)
    var scalar = _scalar(d, b, budget)
    var environment = _arrow([scalar, scalar], budget)
    var types: List[TypeExpr] = [poly, poly, environment] if number < 2 else [scalar, environment]
    var fixed = _fixes(d, types, budget)
    var rho = fixed[len(types) - 1]
    var peval = b.constant(d, "peval", budget)
    var lhs: Expr
    var rhs: Expr
    var guard: Expr
    if number < 2:
        var op = b.constant(d, "add" if number == 0 else "mul", budget)
        var scalar_op = b.constant(d, "scalar_add" if number == 0 else "scalar_mul", budget)
        var left = fixed[0]
        var right = fixed[1]
        var combined = _apply(op, [left, right], budget)
        lhs = _apply(peval, [combined, rho], budget)
        var a = _apply(peval, [left, rho], budget)
        var c = _apply(peval, [right, rho], budget)
        rhs = _apply(scalar_op, [a, c], budget)
        var inner = _fixes(d, [scalar], budget)
        var i = inner[0]
        var integer = b.constant(d, "integer", budget)
        var finite = b.constant(d, "finite", budget)
        var integer_i = _apply(integer, [i], budget)
        var value = _apply(rho, [i], budget)
        var finite_value = _apply(finite, [value], budget)
        guard = _imp(integer_i, finite_value, budget)
        guard = _quantify(inner, guard, budget)
    else:
        var constructor = b.constant(d, "X" if number == 2 else "pconst", budget)
        var expression = _apply(constructor, [fixed[0]], budget)
        lhs = _apply(peval, [expression, rho], budget)
        rhs = _apply(rho, [fixed[0]], budget) if number == 2 else fixed[0]
        var predicate = b.constant(d, "integer" if number == 2 else "finite_real", budget)
        guard = _apply(predicate, [fixed[0]], budget)
    var equality = _eq(lhs, rhs, budget)
    var body = _imp(guard, equality, budget)
    return _quantify(fixed, body, budget)


def _eval[number: Int](d: Session, b: LawBundle, mut budget: Budget) raises LibError -> Expr:
    """Build evaluation law `number` (0 add, 1 mul, 2 X, 3 pconst) as a `StatementPatternBuilder`."""
    return _evaluation(d, b, number, budget)


def _dag_schemas() -> List[BundleSchema]:
    # Fixed schema sizes are independent of caller data.
    var ring_constants: List[Tuple[String, TypePattern]] = [
        ("zero", TypePattern(_carrier)), ("one", TypePattern(_carrier)),
        ("add", TypePattern(_binary)), ("mul", TypePattern(_binary)),
        ("neg", TypePattern(_unary)), ("domain", TypePattern(_predicate, True)),
    ]
    var ring_laws: List[Tuple[String, StatementPattern]] = [
        ("add_acu", StatementPattern(None, False, "add", "zero")),
        ("mul_acu", StatementPattern(None, False, "mul", "one")),
        ("R1", StatementPattern(_law[0, 1], True)), ("R2", StatementPattern(_law[0, 2], True)),
        ("R3", StatementPattern(_law[0, 3], True)), ("R4", StatementPattern(_law[0, 4], True)),
        ("R5", StatementPattern(_law[0, 5], True)), ("R6", StatementPattern(_law[0, 6])),
        ("R7", StatementPattern(_law[0, 7])),
    ]
    var field_constants = ring_constants.copy()
    field_constants.append(("inv", TypePattern(_unary)))
    field_constants.append(("lt", TypePattern(_relation)))
    field_constants.append(("le", TypePattern(_relation)))
    var field_laws = ring_laws.copy()
    field_laws.extend([
        ("O1", StatementPattern(_law[1, 1])), ("O2", StatementPattern(_law[1, 2])),
        ("O3", StatementPattern(_law[1, 3])), ("O4", StatementPattern(_law[1, 4])),
        ("O5", StatementPattern(_law[1, 5])), ("O6", StatementPattern(_law[1, 6])),
        ("O7", StatementPattern(_law[1, 7])), ("F1", StatementPattern(_law[2, 1], True)),
        ("F2", StatementPattern(_law[2, 2])),
    ])
    var polynomial_constants: List[Tuple[String, TypePattern]] = [
        ("zero", TypePattern(_carrier)), ("one", TypePattern(_carrier)),
        ("add", TypePattern(_binary)), ("mul", TypePattern(_binary)),
        ("neg", TypePattern(_unary)), ("coeff", TypePattern(_coeff_type)),
        ("pow", TypePattern(_pow_type)), ("peval", TypePattern(_peval_type)),
        ("X", TypePattern(_pconst_type)), ("pconst", TypePattern(_pconst_type)),
        ("scalar_zero", TypePattern(_scalar)),
        ("scalar_add", TypePattern(_scalar_binary)), ("scalar_mul", TypePattern(_scalar_binary)),
        ("integer", TypePattern(_scalar_predicate)), ("finite", TypePattern(_scalar_predicate)),
        ("finite_real", TypePattern(_scalar_predicate)),
    ]
    var polynomial_laws: List[Tuple[String, StatementPattern]] = [
        ("eval_add", StatementPattern(_eval[0])), ("eval_mul", StatementPattern(_eval[1])),
        ("eval_X", StatementPattern(_eval[2])), ("eval_pconst", StatementPattern(_eval[3])),
    ]
    return [BundleSchema("CommutativeRing", ring_constants^, ring_laws^),
            BundleSchema("OrderedField", field_constants^, field_laws^),
            BundleSchema("PolynomialEvaluation", polynomial_constants^, polynomial_laws^),
            BundleSchema("Generic", [], [])]
