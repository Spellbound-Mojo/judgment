"""The scalar carrier's proven laws over a proof-DAG session.

First the conditional's two branch laws and the carrier's six V12 examples (`ite_true` … `infinity_sub_self_not_zero`),
then the ACU group (the six ACU laws, proved by class analysis, and `+` and `*` declared ACU operators with them), then
the domain group (the six domain definitions and the twelve domain theorems), then the literal group (the 24 literal
laws, each restated as its generated schema target, and the exact rational literal kind over them); each theorem
proved by its recipe and declared with `prove_step`. Each group is one transaction, committed inside its guarded
block, its roles retained. The ACU operators and the literal kind are not roles: a declaration handle is not
retained through a commit, and nothing resolves them by name.
"""
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Step as DagStep, TypeExpr as DagType, Session as _DagSession,
)
from termbank import Budget
from ._dag_literals import _dag_literal_proof, _literal_bindings
from ._dag_literal_laws import _dag_literal_schema
from judgment_shell import conditional_branch_fast as _conditional_branch
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES
from ._dag_acu import _dag_acu_proof
from ._dag_classical import _DagProfile, _abandon
from ._dag_carrier import _dag_carrier_proof
from ._dag_domains import _dag_domain_proof, _domain_definitions_into, _domain_names
from ._dag_proofs import _DagProofs


def _x2_theorem_names() -> List[String]:
    return ["ite_true", "ite_false", "one_div_zero", "zero_div_zero", "zero_times_infinity", "finite_sub_self",
            "infinity_sub_self", "infinity_sub_self_not_zero"]


def _x2_theorem(d: _DagSession, mut p: _DagProofs, index: Int) raises LibError -> DagStep:
    """The recipe of theorem `index`: 0 and 1 are conditional branch laws, generic in the branch type; 2–7 are the
    carrier's examples 0–5."""
    if index < 2:
        var alpha = d.type_var("scalar.ite.proof.a")
        var ite = d.import_symbol(p.profile.name("ite"), [alpha])
        return _conditional_branch(d, d.base(), ite, d.fact(p.profile.name("choice")), alpha, index == 0)
    return _dag_carrier_proof(d, p, index - 2)


def _x2_theorems_into(d: _DagSession, mut profile: _DagProfile) raises LibError:
    var p = _DagProofs(d, profile, "scalar.x2")
    var names = _x2_theorem_names()
    for i in range(len(names)):
        var name = String("scalar.", names[i])
        profile.record(names[i], name, d.prove_step(name, _x2_theorem(d, p, i)))


def _dag_x2_theorems(d: _DagSession, var profile: _DagProfile) raises LibError -> _DagProfile:
    """Prove and declare the first eight carrier theorems over the scalar foundation, in one transaction.

    Args:
        d: The session with the scalar foundation.
        profile: Existing scalar roles; the theorems are added.

    Returns:
        The profile with the theorems' roles.

    Raises:
        LibError: What the session refuses; the transaction is discarded first and no role is added.
    """
    return _group(d, profile^, 0)


def _acu_law_names() -> List[String]:
    return ["plus_assoc", "plus_comm", "plus_unit", "times_assoc", "times_comm", "times_unit"]


def _x2_acu_into(d: _DagSession, mut profile: _DagProfile) raises LibError:
    # The ACU group: the six laws proved and declared, then + and * declared ACU with their unit and laws.
    var p = _DagProofs(d, profile, "scalar.x2.acu")
    var names = _acu_law_names()
    var laws = List[DagFact]()
    for i in range(len(names)):
        var name = String("scalar.", names[i])
        var law = d.prove_step(name, _dag_acu_proof(d, p, i))
        profile.record(names[i], name, law)
        laws.append(law)
    for i in range(2):
        var op = p.s.op(_PLUS if i == 0 else _TIMES, [])
        var unit = p.s.op(_ZERO if i == 0 else _ONE, [])
        _ = d.acu_operator(op, unit, laws[3 * i], laws[3 * i + 1], laws[3 * i + 2])


def _x2_domains_into(d: _DagSession, mut profile: _DagProfile) raises LibError:
    # The domain group: the six domain definitions, then the twelve domain theorems over them.
    var definitions = _DagProofs(d, profile, "scalar.x2.domains")
    _domain_definitions_into(d, definitions, profile)
    var p = _DagProofs(d, profile, "scalar.x2.domain")
    var names = _domain_names()
    for i in range(len(names)):
        var name = String("scalar.", names[i])
        profile.record(names[i], name, d.prove_step(name, _dag_domain_proof(d, p, i)))


def _literal_law_names() -> List[String]:
    var names = List[String]()
    var families: List[String] = ["R", "O", "F", "E", "P"]
    var sizes = [7, 7, 2, 4, 4]
    for i in range(5):
        for j in range(1, sizes[i] + 1):
            names.append(String("literal_", families[i], j))
    return names^


def _schema_target(d: _DagSession, code: Int, carrier: DagType, domain: DagExpr,
                   bindings: List[DagExpr]) raises LibError -> DagExpr:
    # The generated schema's target for law `code`, its failures as the session's.
    try:
        var call = Budget(UInt64.MAX)
        return _dag_literal_schema(d, code, carrier, domain, bindings, call)
    except e:
        raise LibError(LibErrorKind.SHAPE, String("the literal schema ", code, ": ", e))


def _bound_by_code(bindings: List[Tuple[LiteralOp, DagExpr]]) raises LibError -> List[DagExpr]:
    # The binding of each operation code 0–9, in code order; every code is bound (refuse, never fill).
    var bound = List[Optional[DagExpr]]()
    for _ in range(10):
        bound.append(None)
    for binding in bindings:
        bound[Int(binding[0].code)] = binding[1]
    var by_code = List[DagExpr]()
    for i in range(10):
        if not bound[i]:
            raise LibError(LibErrorKind.SHAPE, String("the rational kind binds no operation of code ", i))
        by_code.append(bound[i].value())
    return by_code^


def _x2_literals_into(d: _DagSession, mut profile: _DagProfile, with_kind: Bool = True) raises LibError:
    # The literal group: each law proved, restated as the generated schema's target and declared; then the exact
    # rational literal kind on the carrier, its domain `real`, admitted by the kernel over those laws.
    var p = _DagProofs(d, profile, "scalar.x2.literals")
    var names = _literal_law_names()
    var sizes = [7, 7, 2, 4, 4]
    var bindings = _literal_bindings(d, p)
    var by_code = _bound_by_code(bindings)
    var domain = d.import_symbol(profile.name("real"))
    var laws = List[Tuple[LiteralLaw, DagFact]]()
    var code = 0
    for family in range(5):
        for number in range(1, sizes[family] + 1):
            var target = _schema_target(d, code, p.s.scalar, domain, by_code)
            var proof = d.convert(_dag_literal_proof(d, p, code), target)
            var name = String("scalar.", names[code])
            var law = d.prove_step(name, proof)
            profile.record(names[code], name, law)
            laws.append((LiteralLaw(UInt8(family), UInt8(number)), law))
            code += 1
    if with_kind:
        _ = d.literal_kind("scalar.rationals", LiteralImpl.EXACT_RATIONAL, p.s.scalar, domain, bindings, laws)


def _x2_literal_kind_into(d: _DagSession, profile: _DagProfile) raises LibError:
    """The rational literal kind alone, over the literal laws already declared (`_x2_literals_into` without the kind):
    where the algebraic power laws go between them."""
    var p = _DagProofs(d, profile, "scalar.x2.kind")
    var names = _literal_law_names()
    var sizes = [7, 7, 2, 4, 4]
    var laws = List[Tuple[LiteralLaw, DagFact]]()
    var code = 0
    for family in range(5):
        for number in range(1, sizes[family] + 1):
            laws.append((LiteralLaw(UInt8(family), UInt8(number)), d.fact(profile.name(names[code]))))
            code += 1
    var bindings = _literal_bindings(d, p)
    _ = _bound_by_code(bindings)
    var domain = d.import_symbol(profile.name("real"))
    _ = d.literal_kind("scalar.rationals", LiteralImpl.EXACT_RATIONAL, p.s.scalar, domain, bindings, laws)


def _group(d: _DagSession, var profile: _DagProfile, group: Int, with_kind: Bool = True) raises LibError -> _DagProfile:
    # One of X2's groups in its own transaction, committed inside the guarded block.
    var since = len(profile.entries)
    var tx = d.transaction()
    try:
        if group == 0:
            _x2_theorems_into(d, profile)
        elif group == 1:
            _x2_acu_into(d, profile)
        elif group == 2:
            _x2_domains_into(d, profile)
        else:
            _x2_literals_into(d, profile, with_kind)
        profile.commit(tx, since)
    except e:
        raise _abandon(tx, e^)
    return profile^


def _dag_build_x2(d: _DagSession, var profile: _DagProfile, with_kind: Bool = True) raises LibError -> _DagProfile:
    """Declare carrier theorems, ACU laws and operators, domain results, and rational literal laws in order, then
    declare the exact rational literal kind.

    All of it or nothing (G9): the groups' transactions nest in one outer transaction, committed inside the guarded
    block with every declared role retained.

    Args:
        d: The session with the scalar foundation.
        profile: Existing scalar roles; carrier, domain, and literal roles are added.
        with_kind: False to stop before the rational literal kind so power laws can be declared first; the kind is
            then declared after them.

    Returns:
        The profile with the new carrier, domain, and literal roles.

    Raises:
        LibError: What the session refuses; the failing group's transaction and then the outer one are discarded
            first, so none of the new declarations or roles remains.
    """
    var since = len(profile.entries)
    var outer = d.transaction()
    try:
        var result = profile^
        for group in range(4):
            result = _group(d, result^, group, with_kind)
        result.commit(outer, since)
        return result^
    except e:
        raise _abandon(outer, e^)
