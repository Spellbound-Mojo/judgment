"""All H-2 operation aliases and visible axiom/definition images, extended at each source stage.

Equation handles come from the corresponding retained profile. Names choose roles; checked owner, generation,
declaration and translated-statement validation determine evidence. No model formula is reconstructed here.
"""
from std.collections import Dict
from judgment_shell import (
    Expr, Fact, LibError, LibErrorKind, Session, Snapshot, TermView, TypeExpr, arrow as dag_arrow,
    interpretation_members as dag_interpretation_members, same_session as dag_same_session,
    shared_base as dag_shared_base, view as dag_view,
)
from judgment_store import TypeImage as DagTypeImage
from scalar._dag_classical import _MAX_TYPE_PARAMS, _DagProfile, _abandon, _charge, _import_constant
from scalar._dag_domains import _domain_definition_names
from scalar._dag_native_proofs import _dag_native_checked, _dag_native_profile
from scalar._handles import _cut_names, _elementary_names, _primitive_names
from scalar_tests.support.h2_positive_images import _transport, h2_definition_equation
from termbank import Budget
from termbank.dag import (
    DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_LITERAL_KIND, DECL_PROVEN,
    DECL_TYPE_CONSTRUCTOR,
)


def h2_definition_roles() -> List[String]:
    var roles: List[String] = ["nat0", "integer", "ite", "re", "im", "conj", "abs2", "pi"]
    roles.extend(_domain_definition_names())
    roles.extend(["sqrt", "surd"])
    roles.extend(_elementary_names())
    for cut in _cut_names():
        roles.append(String("offcut_", cut))
    return roles^


def h2_operation_roles() -> List[String]:
    var roles = _primitive_names()
    roles.extend(h2_definition_roles())
    return roles^


def h2_correspondence_role(role: String) -> Bool:
    return role == "re" or role == "im" or role == "pi" or role in _elementary_names()


def h2_no_scalar_axioms(fact: Fact, mut budget: Budget) raises LibError:
    for axiom in fact.axioms():
        _charge(budget, UInt64(axiom.byte_length()) + 1)
        if axiom.startswith("scalar."):
            raise LibError(LibErrorKind.SHAPE, "H2 evidence depends on a Scalar axiom")


def h2_model_profile(d: Session, profile: _DagProfile, mut budget: Budget) raises LibError -> TypeExpr:
    """Authenticate role indices, owner/lifetime and every separately supplied name against its captured handle."""
    for entry in profile.entries:
        _charge(budget, UInt64(entry.name.byte_length()) + 1)
        if Int(Bool(entry.expr)) + Int(Bool(entry.type_)) + Int(Bool(entry.fact)) != 1:
            raise LibError(LibErrorKind.SHAPE, "an H2 model entry requires exactly one captured handle")
    for role in profile.roles.items():
        _charge(budget, UInt64(role.key.byte_length()) + 1)
        if role.value < 0 or role.value >= len(profile.entries):
            raise LibError(LibErrorKind.SHAPE, "an H2 model role has an invalid entry index")
    _charge(budget, 72)
    var roles = h2_operation_roles()
    roles.append("carrier")
    for role in roles:
        var index = profile.roles.get(role)
        if not index:
            raise LibError(LibErrorKind.NO_MATCH, String("missing H2 model role: ", role))
        _charge(budget, UInt64(role.byte_length()) + 1)
        var expected = String("scalar.model.Scalar") if role == "carrier" else String("scalar.", role)
        if profile.entries[index.value()].name != expected:
            raise LibError(LibErrorKind.SHAPE, "an H2 role names another operation")
    _dag_native_profile(d, profile, budget)
    ref carrier_entry = profile.entries[profile.roles.get("carrier").value()]
    if not carrier_entry.type_:
        raise LibError(LibErrorKind.SHAPE, "the H2 carrier role requires a type")
    for entry in profile.entries:
        _charge(budget)
        if entry.type_:
            if not d.import_type(entry.name).same_as(entry.type_.value()):
                raise LibError(LibErrorKind.SHAPE, "an H2 type name resolves to another handle")
        elif entry.expr:
            var inspected = dag_view(d, entry.expr.value(), budget)
            if inspected.kind() != TermView.CONSTANT:
                raise LibError(LibErrorKind.SHAPE, "an H2 operation role is not a constant")
            ref constant = inspected.constant()
            if not d.import_symbol(entry.name, constant[1]).same_as(entry.expr.value()):
                raise LibError(LibErrorKind.SHAPE, "an H2 constant name resolves to another handle")
        else:
            var fact = entry.fact.value()
            # Fact headers can be absent for an inferred generic scheme, including after reopening a snapshot.
            _charge(budget, UInt64(_MAX_TYPE_PARAMS) + 1)
            var constant = dag_view(d, _import_constant(d, entry.name), budget)
            if constant.kind() != TermView.CONSTANT or constant._constant_id() != fact.declaration():
                raise LibError(LibErrorKind.SHAPE, "an H2 definition name resolves to another equation")
            _dag_native_checked(fact, entry.name, budget)
            h2_no_scalar_axioms(fact, budget)
    return carrier_entry.type_.value()


@fieldwise_init
struct H2FullAliases(Copyable, Movable):
    var carrier: TypeExpr
    var roles: Dict[String, Int]
    var actuals: List[Expr]
    var aliases: List[Expr]
    var forward: List[Tuple[Expr, Fact]]
    var backward: List[Tuple[Expr, Fact]]

    def at(self, role: String) raises LibError -> Expr:
        var index = self.roles.get(role)
        if not index or index.value() < 0 or index.value() >= len(self.aliases):
            raise LibError(LibErrorKind.NO_MATCH, String("missing H2 operation alias: ", role))
        return self.aliases[index.value()]

    def actual(self, role: String) raises LibError -> Expr:
        var index = self.roles.get(role)
        if not index or index.value() < 0 or index.value() >= len(self.actuals):
            raise LibError(LibErrorKind.NO_MATCH, String("missing H2 actual operation: ", role))
        return self.actuals[index.value()]


@fieldwise_init
struct H2FullImages(Copyable, Movable):
    var constants: List[Tuple[Expr, Expr]]
    var proofs: List[Tuple[Fact, Fact]]
    var types: List[DagTypeImage]


def h2_full_aliases(d: Session, model: _DagProfile, mut budget: Budget) raises LibError -> H2FullAliases:
    """Retain all 71 opaque aliases and both checked equation directions, including generic ite."""
    var tx = d.transaction()
    try:
        var captured_carrier = h2_model_profile(d, model, budget)
        _charge(budget, 142)
        var names = h2_operation_roles()
        if len(names) != 71:
            raise LibError(LibErrorKind.SHAPE, "H2 operation inventory changed")
        var carrier = captured_carrier
        var alpha = d.type_var("scalar.ite.a")
        var roles = Dict[String, Int]()
        var expressions = List[Expr]()
        var facts = List[Fact]()
        _charge(budget, UInt64(len(names)) * 5)
        for role in names:
            _charge(budget, UInt64(role.byte_length()) * 3 + 1)
            var parameters: List[TypeExpr] = [alpha] if role == "ite" else []
            var actual = d.import_symbol(model.name(role), parameters)
            var alias = d.define(String("scalar.model.image.", role), actual, transparent=False)
            var symbol = alias.symbol(parameters)
            var backward = alias.equation()
            var forward = d.prove_step(String("scalar.model.to_image.", role),
                d.eq_sym(d.cite(backward, parameters)))
            roles[role] = len(facts) // 2
            expressions.extend([actual, symbol])
            facts.extend([forward, backward])
        var kept = tx.commit(exprs=expressions, types=[carrier], facts=facts)
        var kept_exprs = kept.expressions()
        var kept_facts = kept.facts()
        var kept_types = kept.types()
        var actuals = List[Expr]()
        var aliases = List[Expr]()
        var forward = List[Tuple[Expr, Fact]]()
        var backward = List[Tuple[Expr, Fact]]()
        for i in range(len(names)):
            actuals.append(kept_exprs[2 * i])
            aliases.append(kept_exprs[2 * i + 1])
            forward.append((kept_exprs[2 * i], kept_facts[2 * i]))
            backward.append((kept_exprs[2 * i + 1], kept_facts[2 * i + 1]))
        return H2FullAliases(kept_types[0], roles^, actuals^, aliases^, forward^, backward^)
    except e:
        raise _abandon(tx, e^)


def h2_full_images(source: Session, target: Session, base: Snapshot, source_profile: _DagProfile,
                   model: _DagProfile, aliases: H2FullAliases, image_prefix: String,
                   mut budget: Budget) raises LibError -> H2FullImages:
    """Image the complete visible source plateau at a top-level, no-open-transactions boundary.

    Both public snapshots precede mutation; rollback restores full tables and preserves spent work. A fresh
    image_prefix is needed at a later plateau. The model setup must already be retained, outside a transaction.
    """
    if dag_same_session(source, target):
        raise LibError(LibErrorKind.SHAPE, "H2 needs distinct source and target sessions")
    var source_snapshot = source.snapshot()
    var target_snapshot = target.snapshot()
    try:
        var limit = dag_shared_base(source, target, base, budget)
        _ = h2_model_profile(target, model, budget)
        _charge(budget, 79)
        var definitions = h2_definition_roles()
        var primitives = _primitive_names()
        var axiom_roles: List[String] = ["G1", "G2", "G3", "G4", "G5", "G6a", "G7", "G6b"]
        var source_alpha = source.type_var("scalar.ite.a")
        var target_alpha = target.type_var("scalar.ite.a")
        var constants = List[Tuple[Expr, Expr]]()
        var proofs = List[Tuple[Fact, Fact]]()
        var types = List[DagTypeImage]()
        var axioms = 0
        var defined = 0
        var primitive = 0
        for declaration in dag_interpretation_members(source, limit, False, budget):
            _charge(budget, UInt64(declaration.name.byte_length()) + 1)
            if declaration.kind == DECL_PROVEN or declaration.kind == DECL_ACU_OPERATOR or (
                    declaration.kind == DECL_LITERAL_KIND):
                continue
            if declaration.kind == DECL_TYPE_CONSTRUCTOR:
                if declaration.name != "scalar.Scalar" or len(types):
                    raise LibError(LibErrorKind.SHAPE, "unexpected H2 source type constructor")
                _ = dag_arrow(aliases.carrier, target.prop_type())
                types.append(DagTypeImage(source.import_type_constructor(declaration.name), [], aliases.carrier))
                continue
            if not declaration.name.startswith("scalar."):
                raise LibError(LibErrorKind.SHAPE, "unexpected nonbase H2 source declaration")
            var role = String(declaration.name[byte=7:])
            var parameters: List[TypeExpr] = [source_alpha] if role == "ite" else []
            var instance: List[TypeExpr] = [target_alpha] if role == "ite" else []
            var original: Fact
            var evidence: Fact
            if declaration.kind == DECL_CONSTANT:
                if role not in primitives:
                    raise LibError(LibErrorKind.SHAPE, "unexpected H2 source primitive")
                primitive += 1
                _ = target.refl(aliases.at(role))
                constants.append((source.import_symbol(declaration.name, parameters), aliases.at(role)))
                continue
            if declaration.kind == DECL_DEFINITION:
                if defined >= len(definitions) or role != definitions[defined]:
                    raise LibError(LibErrorKind.SHAPE, "H2 source definition order changed")
                defined += 1
                var symbol = source.import_symbol(declaration.name, parameters)
                _ = target.refl(aliases.at(role))
                constants.append((symbol, aliases.at(role)))
                original = h2_definition_equation(source, source_profile, role, symbol, budget,
                                                   Optional(declaration.decl))
                evidence = target.fact(String("scalar.model.proved.", role, "_choice")) if (
                    h2_correspondence_role(role)) else h2_definition_equation(
                    target, model, role, aliases.actual(role), budget)
            elif declaration.kind == DECL_AXIOM:
                if axioms >= len(axiom_roles) or role != axiom_roles[axioms]:
                    raise LibError(LibErrorKind.SHAPE, "H2 source axiom order changed")
                axioms += 1
                original = source.fact(declaration.name)
                evidence = target.fact(String("scalar.model.proved.", role))
            else:
                raise LibError(LibErrorKind.SHAPE, "unexpected H2 source declaration kind")
            _dag_native_checked(evidence, role, budget)
            h2_no_scalar_axioms(evidence, budget)
            var moved = _transport(target, target.cite(evidence, instance), aliases.forward, budget)
            _charge(budget, UInt64(image_prefix.byte_length()) + UInt64(role.byte_length()) + 1)
            proofs.append((original, target.prove_step(String(image_prefix, role), moved)))
        if primitive != 17 or axioms != 8 or len(types) != 1 or (
                defined != 8 and defined != 14 and defined != 16 and defined != 54):
            raise LibError(LibErrorKind.SHAPE, "H2 image construction requires a complete source plateau")
        return H2FullImages(constants^, proofs^, types^)
    except e:
        source.rollback(source_snapshot)
        target.rollback(target_snapshot)
        raise e^
