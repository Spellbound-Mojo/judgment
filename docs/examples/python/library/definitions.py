"""Define typed functions and unfold exactly the selected occurrence."""

from judgment import Session, arrow


def main():
    s = Session()
    point = s.declare_type("Point")
    map_ = s.symbol("map", arrow(point, point))

    definition = s.definition("identity", transparent=False)
    A = definition.type_var("A")
    value = definition.var("value", A)
    identity = definition.finish(value)
    id = identity.symbol(type_args=[point])

    proof = s.theorem("nested_identity")
    x = proof.var("x", point)
    proof.goal(map_(id(id(x))) == map_(x))
    _ = proof.lhs().at(id(id(x))).unfold(identity).unfold(identity)
    proof.rfl()
    print(proof.finish())

    # Opaque definitions still provide checked defining equations.
    print(identity.equation())

    P = s.prop("P")
    alias = s.define("Alias", P)
    conversion = s.theorem("alias", alias.symbol() == P)
    conversion.change(P == P, unfold=[alias])
    conversion.rfl()
    print(conversion.finish())


if __name__ == "__main__":
    main()
