"""The conservative scalar carrier over imported HOL types, in a proof-DAG session (H-1).

The carrier is the subset of `nat × complex` pairs `(n, z)` with `n = 0`, or `n = 1` and `‖z‖ = 1`, or `n ∈ {2, 3}` and
`z = 0`, stated with existential coordinates so that no selector equation is assumed. Its inhabitation is the
constructive proof at `(0, 0)`, declared `scalar.model.inhabited`; the subset is `scalar.model.Scalar` with
`scalar.model.abs` and `scalar.model.rep`, and the four constructors are transparent definitions over `abs`. The
proof's rows are its recipe.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Definition as DagDefinition, Expr as DagExpr, Step as DagStep, Subset as DagSubset, TypeExpr as DagType, Session as _DagSession, exists as dag_exists, lambda_ as dag_lambda,
)
from judgment_shell import exists_intro as _exists_intro, fresh_name as _fresh
from termbank import Budget
from ._dag_natives import _DagNatives


@fieldwise_init
struct _DagModelCarrier(Copyable, Movable):
    var subset: DagSubset
    """`scalar.model.Scalar`, with `abs` and `rep`."""
    var fin: DagDefinition
    var dir: DagDefinition
    var cinf: DagDefinition
    var indet: DagDefinition


@fieldwise_init
struct _CarrierTypes(Copyable, Movable):
    var nat: DagType
    var real: DagType
    var complex: DagType
    var product: DagType


def _carrier_types(d: _DagSession, natives: _DagNatives) raises LibError -> _CarrierTypes:
    var nat = natives.type(d, "Nat.nat")
    var complex = natives.type(d, "Complex.complex")
    var product = natives.type(d, "Product_Type.prod", [nat, complex])
    return _CarrierTypes(nat, natives.type(d, "Real.real"), complex, product)


def _nat_literal(d: _DagSession, natives: _DagNatives, types: _CarrierTypes, n: Int) raises LibError -> DagExpr:
    # 0, 1, Suc 1, Suc (Suc 1).
    if n == 0:
        return natives.constant(d, "Groups.zero_class.zero", [types.nat])
    var value = natives.constant(d, "Groups.one_class.one", [types.nat])
    for _ in range(n - 1):
        value = natives.constant(d, "Nat.Suc", [], [value])
    return value


def _class_parts(d: _DagSession, natives: _DagNatives, types: _CarrierTypes, tag: DagExpr,
                 value: DagExpr) raises LibError -> Tuple[DagExpr, DagExpr]:
    # H-1's condition is `tag = 0 ∨ (directed ∨ exceptional)`: its left disjunct and its right one.
    var norm = natives.constant(d, "Real_Vector_Spaces.norm_class.norm", [types.complex], [value])
    var unit = norm == natives.constant(d, "Groups.one_class.one", [types.real])
    var directed = (tag == _nat_literal(d, natives, types, 1)) & unit
    var exceptional = ((tag == _nat_literal(d, natives, types, 2)) | (tag == _nat_literal(d, natives, types, 3))) & (
        value == natives.constant(d, "Groups.zero_class.zero", [types.complex]))
    return (tag == _nat_literal(d, natives, types, 0), directed | exceptional)


def _class_condition(d: _DagSession, natives: _DagNatives, types: _CarrierTypes, tag: DagExpr,
                     value: DagExpr) raises LibError -> DagExpr:
    var parts = _class_parts(d, natives, types, tag, value)
    return parts[0] | parts[1]


def _carrier_body(d: _DagSession, natives: _DagNatives, types: _CarrierTypes, tag: DagExpr, value: DagExpr,
                  pair: DagExpr) raises LibError -> DagExpr:
    # `Pair tag value = pair ∧ condition(tag, value)`.
    var made = natives.constant(d, "Product_Type.Pair", [types.nat, types.complex], [tag, value])
    return (made == pair) & _class_condition(d, natives, types, tag, value)


def _inhabitation(d: _DagSession, natives: _DagNatives, mut budget: Budget) raises LibError -> Tuple[DagExpr, DagStep]:
    """H-1's predicate `λp. ∃n z. Pair n z = p ∧ condition(n, z)` and the closed proof of `∃p. predicate(p)`, from
    reflexivity and ∃-introduction at `(0, 0)`."""
    try:
        budget.charge(64)
    except error:
        raise LibError(LibErrorKind.LIMIT, String(error))
    var types = _carrier_types(d, natives)
    var root = d.base()
    # The coordinates are fixed on one chain: a term's locals lie on one chain, and the body mentions all three.
    var p = d.fix(root, _fresh(d, "pair"), types.product)
    var n = d.fix(p[0], _fresh(d, "tag"), types.nat)
    var z = d.fix(n[0], _fresh(d, "value"), types.complex)
    var zero = _nat_literal(d, natives, types, 0)
    var czero = natives.constant(d, "Groups.zero_class.zero", [types.complex])
    var witness = natives.constant(d, "Product_Type.Pair", [types.nat, types.complex], [zero, czero])
    var predicate = dag_lambda(p[1], dag_exists(n[1], dag_exists(z[1], _carrier_body(d, natives, types, n[1], z[1],
                                                                                         p[1]))))
    # The closed condition's right disjunct, read through its construction, then the classification at (0, 0).
    var parts = _class_parts(d, natives, types, zero, czero)
    var classification = d.or_left(d.eq_refl(root, zero), parts[1])
    var proof = d.and_intro(d.eq_refl(root, witness), classification)
    proof = _exists_intro(d, root, z[1], _carrier_body(d, natives, types, zero, z[1], witness), czero, proof)
    proof = _exists_intro(d, root, n[1], dag_exists(z[1], _carrier_body(d, natives, types, n[1], z[1], witness)),
                          zero, proof)
    proof = _exists_intro(d, root, p[1], dag_exists(n[1], dag_exists(z[1], _carrier_body(d, natives, types, n[1],
                                                                                            z[1], p[1]))),
                          witness, proof)
    return (predicate, proof)


def _abs_pair(d: _DagSession, natives: _DagNatives, types: _CarrierTypes, abs: DagExpr, tag: Int,
              value: DagExpr) raises LibError -> DagExpr:
    # `abs (Pair tag value)`.
    var pair = natives.constant(d, "Product_Type.Pair", [types.nat, types.complex], [_nat_literal(d, natives, types,
                                                                                                    tag), value])
    return abs.apply([pair])


def _carrier(d: _DagSession, natives: _DagNatives, mut budget: Budget) raises LibError -> _DagModelCarrier:
    """Define H-1 and its constructors from the inhabitation proof, in the caller's transaction."""
    var types = _carrier_types(d, natives)
    var inhabitation = _inhabitation(d, natives, budget)
    var inhabited = d.prove_step("scalar.model.inhabited", inhabitation[1])
    var subset = d.subset("scalar.model.Scalar", inhabitation[0], inhabited, List[DagType](),
                          String("scalar.model.abs"), String("scalar.model.rep"))
    var abs = subset.abstraction()
    var root = d.base()
    var value = d.fix(root, _fresh(d, "z"), types.complex)
    var czero = natives.constant(d, "Groups.zero_class.zero", [types.complex])

    var fin = d.define("scalar.model.Fin", dag_lambda(value[1], _abs_pair(d, natives, types, abs, 0, value[1])))
    var dir = d.define("scalar.model.Dir", dag_lambda(value[1], _abs_pair(d, natives, types, abs, 1, value[1])))
    var cinf = d.define("scalar.model.ComplexInfinity", _abs_pair(d, natives, types, abs, 2, czero))
    var indet = d.define("scalar.model.Indeterminate", _abs_pair(d, natives, types, abs, 3, czero))
    return _DagModelCarrier(subset, fin, dir, cinf, indet)
