"""Scalar law bundles over a proof-DAG session, using judgment_shell's session bundles (`DagLawBundle`,
`dag_schemas`, `dag_validate`).

The finite ring (`CommutativeRing`) and the real field (`OrderedField`) take the profile's operations, the ACU laws of
`plus` and `times` (each the ACU operator declaration that governs it) and their R, O and F laws; with the polynomial
theory, `PolynomialEvaluation` takes its operations and evaluation laws. Each is validated against its schema before it
is returned. Constants and laws are read through the profile's roles, by name.
"""
from termbank import Budget
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Declaration as DagDeclaration, Expr as DagExpr, Fact as DagFact, Session as _DagSession
from judgment_shell import LawBundle as DagLawBundle
from judgment_shell import acu_declaration as dag_acu_declaration, schemas as dag_schemas, validate as dag_validate
from ._dag_classical import _DagProfile


def _bundle_constant_roles(index: Int) -> List[Tuple[String, String]]:
    """Each schema's constant slots and the profile roles that fill them."""
    if index == 2:
        return [("zero", "poly.pzero"), ("one", "poly.pone"), ("add", "poly.padd"), ("mul", "poly.pmul"),
                ("neg", "poly.pneg"), ("coeff", "poly.pconst"), ("pow", "poly.ppow"), ("peval", "poly.peval"),
                ("X", "poly.X"), ("pconst", "poly.pconst"), ("scalar_zero", "zero"), ("scalar_add", "plus"),
                ("scalar_mul", "times"), ("integer", "integer"), ("finite", "finite"), ("finite_real", "real")]
    var constants: List[Tuple[String, String]] = [("zero", "zero"), ("one", "one"), ("add", "plus"), ("mul", "times"),
                                                  ("neg", "neg"), ("domain", "finite" if index == 0 else "real")]
    if index == 1:
        constants.extend([("inv", "inv"), ("lt", "lt"), ("le", "le")])
    return constants^


def _bundle_law_roles(index: Int) -> List[Tuple[String, String]]:
    """Each schema's law slots (other than the ACU ones) and the profile roles that fill them."""
    var laws = List[Tuple[String, String]]()
    if index == 2:
        for name in ["eval_add", "eval_mul", "eval_X", "eval_pconst"]:
            laws.append((name, "library.eval_real_constant" if name == "eval_pconst" else String("poly.", name)))
        return laws^
    for number in range(1, 8):
        var name = String("R", number)
        laws.append((name, String("library.finite_" if index == 0 else "literal_", name)))
    if index == 1:
        for family in ["O", "F"]:
            for number in range(1, 8 if family == "O" else 3):
                var name = String(family, number)
                laws.append((name, String("literal_", name)))
    return laws^


def _dag_law_bundles(d: _DagSession, profile: _DagProfile, mut budget: Budget) raises LibError -> List[DagLawBundle]:
    """The library's law bundles, each validated: the finite ring and the real field, and with the polynomial theory
    its evaluation.

    Args:
        d: The session, with the library (`_dag_build_library`).
        profile: Its roles.
        budget: Charged for the ACU lookups and the validations.

    Returns:
        `CommutativeRing`, `OrderedField` and, when the profile has the polynomial theory, `PolynomialEvaluation`.

    Raises:
        LibError: `NO_MATCH` for a missing role; `FORMAT` for an operation without its ACU law; what `dag_validate`
            raises.
    """
    var poly = "poly.peval" in profile.roles
    var standard = dag_schemas()
    var acu_laws = List[Tuple[String, DagDeclaration]]()
    for pair in [("add_acu", "plus"), ("mul_acu", "times")]:
        var operator = d.import_symbol(profile.name(pair[1]))
        var found = dag_acu_declaration(d, operator, budget)
        if not found:
            raise LibError(LibErrorKind.FORMAT, String("Missing ACU law slot: ", pair[0]))
        acu_laws.append((String(pair[0]), found.value()))
    var result = List[DagLawBundle]()
    for index in range(3 if poly else 2):
        var constants = List[Tuple[String, DagExpr]]()
        for pair in _bundle_constant_roles(index):
            constants.append((pair[0], d.import_symbol(profile.name(pair[1]))))
        var laws = List[Tuple[String, DagFact]]()
        for pair in _bundle_law_roles(index):
            laws.append((pair[0], d.fact(profile.name(pair[1]))))
        var bundle = DagLawBundle(d, String(standard[index].name), constants^, laws^,
                                  acu_laws.copy() if index < 2 else List[Tuple[String, DagDeclaration]]())
        dag_validate(d, bundle, standard[index], budget)
        result.append(bundle^)
    return result^
