"""Native signatures for bridge fixtures; stand-ins test syntax only, without optional Store dependencies."""
from judgment_shell import Expr, Session, TypeExpr, lambda_ as dag_lambda
from scalar._dag_classical import _Fresh
from scalar._dag_natives import _DagNatives


def bridge_signatures() -> List[Tuple[String, List[Int], Int]]:
    # Type codes: nat, real, complex, ereal, a, b, a×b, prop. These signatures are fixture data, not theorem evidence.
    return [
        ("Groups.zero_class.zero", List[Int](), 4), ("Groups.one_class.one", List[Int](), 4), ("Nat.Suc", List[Int]([0]), 0),
        ("Real_Vector_Spaces.norm_class.norm", List[Int]([4]), 1), ("Product_Type.Pair", List[Int]([4, 5]), 6),
        ("Product_Type.prod.fst", List[Int]([6]), 4), ("Product_Type.prod.snd", List[Int]([6]), 5),
        ("Complex.complex.Re", List[Int]([2]), 1), ("Complex.complex.Im", List[Int]([2]), 1), ("Complex.imaginary_unit", List[Int](), 2),
        ("Orderings.ord_class.less", List[Int]([4, 4]), 7), ("Orderings.ord_class.less_eq", List[Int]([4, 4]), 7),
        ("Real_Vector_Spaces.of_real", List[Int]([1]), 4), ("Rings.divide_class.divide", List[Int]([4, 4]), 4),
        ("Groups.uminus_class.uminus", List[Int]([4]), 4), ("Groups.plus_class.plus", List[Int]([4, 4]), 4),
        ("Groups.times_class.times", List[Int]([4, 4]), 4), ("Fields.inverse_class.inverse", List[Int]([4]), 4),
        ("Transcendental.powr", List[Int]([4, 4]), 4), ("Transcendental.ln_class.ln", List[Int]([4]), 4),
        ("Transcendental.exp", List[Int]([4]), 4), ("Transcendental.pi", List[Int](), 1),
        ("Extended_Nat.infinity_class.infinity", List[Int](), 4), ("Extended_Real.real_of_ereal", List[Int]([3]), 1),
        ("Nat.semiring_1_class.of_nat", List[Int]([0]), 4), ("Power.power_class.power", List[Int]([4, 0]), 4),
        ("Complex.csqrt", List[Int]([2]), 2), ("NthRoot.sqrt", List[Int]([1]), 1),
        ("Complex_Transcendental.Arcsin", List[Int]([2]), 2), ("Complex_Transcendental.Arccos", List[Int]([2]), 2),
        ("Complex_Transcendental.Arctan", List[Int]([2]), 2), ("Transcendental.sin", List[Int]([4]), 4),
        ("Transcendental.cos", List[Int]([4]), 4), ("Transcendental.tan", List[Int]([4]), 4),
        ("Transcendental.arctan", List[Int]([1]), 1), ("Transcendental.arcsin", List[Int]([1]), 1),
        ("Transcendental.arccos", List[Int]([1]), 1),
    ]


def bridge_type_names() -> List[String]:
    return ["Nat.nat", "Real.real", "Complex.complex", "Extended_Real.ereal"]


def stub_bridge_natives(d: Session) raises -> _DagNatives:
    var natives = _DagNatives()
    var types = List[TypeExpr]()
    for name in bridge_type_names():
        var full = String("stub.", name)
        types.append(d.declare_type(full))
        natives.add("type", name, full)
    var product = d.type_constructor("stub.Product_Type.prod", 2)
    natives.add("type", "Product_Type.prod", "stub.Product_Type.prod")
    var a = d.type_var("stub.a")
    var b = d.type_var("stub.b")
    types.extend([a, b, product.apply([a, b]), d.prop_type()])
    var fresh = _Fresh("stub.bridge")
    for signature in bridge_signatures():
        var result = types[signature[2]]
        var z = fresh(d, "z", result)
        var body = d.import_symbol("classical.epsilon", [result])(dag_lambda(z, d.true_()))
        var xs = List[Expr]()
        for code in signature[1]:
            xs.append(fresh(d, "x", types[code]))
        for i in range(len(xs) - 1, -1, -1):
            body = dag_lambda(xs[i], body)
        var full = String("stub.", signature[0])
        _ = d.define(full, body)
        natives.add("constant", signature[0], full)
    natives.add("constant", "classical.epsilon", "classical.epsilon")
    return natives^


