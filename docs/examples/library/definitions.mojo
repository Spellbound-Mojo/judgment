"""Define typed functions and unfold exactly the selected occurrence."""

from judgment import Session, arrow


def main() raises:
    var s = Session()
    var point = s.declare_type("Point")
    var map_ = s.symbol("map", arrow(point, point))

    var definition = s.definition("identity", transparent=False)
    var A = definition.type_var("A")
    var value = definition.var("value", A)
    var identity = definition.finish(value)
    var id = identity.symbol(type_args=[point])

    var proof = s.theorem("nested_identity")
    var x = proof.var("x", point)
    proof.goal(map_(id(id(x))) == map_(x))
    _ = proof.lhs().at(id(id(x))).unfold(identity).unfold(identity)
    proof.rfl()
    print(proof.finish())

    # Opaque definitions still provide checked defining equations.
    print(identity.equation())

    var P = s.prop("P")
    var alias = s.define("Alias", P)
    var conversion = s.theorem("alias", alias.symbol() == P)
    conversion.change(P == P, unfold=[alias])
    conversion.rfl()
    print(conversion.finish())
