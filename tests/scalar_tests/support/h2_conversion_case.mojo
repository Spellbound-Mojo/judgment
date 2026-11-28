"""One genuine staged H-2 conversion certificate; no target Scalar registrations or general proof eliminator.

B is checked native judgment_mathlib. Scalar is built after B, and its unit proof is replayed before source registrations.
The later INV(2) fold is certified by that retained law and returned through exact actual-model equations (C-6).
"""
from std.collections import Dict
from apn_mojo import Rational
from judgment_core import LiteralImpl, encoded_length
from judgment_shell import (
    Declaration, Expr, Fact, LibError, LibErrorKind, Session, Snapshot, TermView, TypeExpr,
    equality as dag_equality, forall as dag_forall, interpretation_members as dag_interpretation_members,
    literal_binding as dag_literal_binding, literal_identity as dag_literal_identity, read_equality,
    replace_definitions as dag_replace_definitions, shared_base as dag_shared_base, view as dag_view,
)
from judgment_store import reuse as dag_reuse
from scalar._dag_classical import _DagProfile, _abandon, _charge
from scalar._dag_model_carrier import _carrier
from scalar._dag_model_definitions import _model_definitions_into
from scalar._dag_native_proofs import _dag_native_checked, _dag_native_profile
from scalar._dag_x2 import _acu_law_names, _x2_literal_kind_into
from scalar_tests.support.h2_full_images import H2FullAliases, H2FullImages, h2_no_scalar_axioms
from scalar_tests.support.h2_full_stages import h2_profile_facts, h2_register_acu, h2_source_rational_laws
from scalar_tests.support.h2_positive_setup import h2_model_obligations, h2_natives, h2_obligations
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_AXIOM, DECL_LITERAL_KIND, NONE


def _source_role(profile: _DagProfile, role: String, mut budget: Budget) raises LibError -> Int:
    var index = profile.roles.get(role)
    if not index or index.value() < 0 or index.value() >= len(profile.entries):
        raise LibError(LibErrorKind.SHAPE, "conversion source profile has a missing or invalid role")
    ref entry = profile.entries[index.value()]
    _charge(budget, UInt64(entry.name.byte_length()) + UInt64(role.byte_length()) + 16)
    var expected = String("scalar.Scalar") if role == "carrier" else String("scalar.", role)
    if entry.name != expected:
        raise LibError(LibErrorKind.SHAPE, "conversion source profile names another role")
    return index.value()


def _source_carrier(source: Session, profile: _DagProfile, mut budget: Budget) raises LibError -> TypeExpr:
    ref entry = profile.entries[_source_role(profile, "carrier", budget)]
    if not entry.type_:
        raise LibError(LibErrorKind.SHAPE, "conversion source carrier requires a captured type")
    var actual = source.import_type(entry.name)
    if not actual.same_as(entry.type_.value()):
        raise LibError(LibErrorKind.SHAPE, "conversion source carrier name resolves to another captured type")
    return actual


def _source_symbol(source: Session, profile: _DagProfile, role: String,
                    mut budget: Budget) raises LibError -> Expr:
    ref entry = profile.entries[_source_role(profile, role, budget)]
    var actual = source.import_symbol(entry.name)
    if entry.expr:
        if not actual.same_as(entry.expr.value()):
            raise LibError(LibErrorKind.SHAPE, "conversion source symbol name resolves to another captured handle")
    elif entry.fact:
        var inspected = dag_view(source, actual, budget)
        if inspected.kind() != TermView.CONSTANT or inspected._constant_id() != entry.fact.value().declaration():
            raise LibError(LibErrorKind.SHAPE, "conversion source definition name resolves to another equation")
    else:
        raise LibError(LibErrorKind.SHAPE, "conversion source operation requires a captured symbol or equation")
    return actual


def h2_case_model(d: Session, roots: Dict[String, String], mut budget: Budget) raises LibError -> _DagProfile:
    """Retain the genuine model profile after exactly eleven checked native obligations; no model handle escapes."""
    var tx = d.transaction()
    try:
        var natives = h2_natives(d, budget)
        var model = _carrier(d, natives, budget)
        var profile = _DagProfile()
        _model_definitions_into(d, natives, model, profile)
        var obligations = h2_model_obligations(d, model, profile, roots, budget)
        var wanted = h2_obligations()
        if len(obligations) != 11:
            raise LibError(LibErrorKind.SHAPE, "conversion setup needs eleven x82 obligations")
        for i in range(len(wanted)):
            _charge(budget)
            if obligations[i][0] != wanted[i]:
                raise LibError(LibErrorKind.SHAPE, "conversion setup obligation order changed")
        _charge(budget, UInt64(len(profile.entries)) * 3)
        profile.commit(tx, 0)
        return profile^
    except e:
        raise _abandon(tx, e^)


def h2_case_plain_target(source: Session, target: Session, base: Snapshot,
                         mut budget: Budget) raises LibError:
    """Native B is unchanged; the model extension introduces neither axioms nor conversion registrations."""
    var limit = dag_shared_base(source, target, base, budget)
    for declaration in dag_interpretation_members(target, limit, False, budget):
        _charge(budget)
        if declaration.kind == DECL_AXIOM or declaration.kind == DECL_ACU_OPERATOR or (
                declaration.kind == DECL_LITERAL_KIND):
            raise LibError(LibErrorKind.SHAPE, "conversion case target must have no new axioms or registrations")


def h2_case_replay_unit(source: Session, target: Session, base: Snapshot, profile: _DagProfile,
                         theorem: Fact, images: H2FullImages, name: String,
                         mut budget: Budget) raises LibError -> Fact:
    """Complete X1 image validation and checked unit replay, at the pre-registration top-level boundary."""
    var source_snapshot = source.snapshot()
    var target_snapshot = target.snapshot()
    try:
        h2_case_plain_target(source, target, base, budget)
        var limit = dag_shared_base(source, target, base, budget)
        for declaration in dag_interpretation_members(source, limit, False, budget):
            _charge(budget)
            if declaration.kind == DECL_ACU_OPERATOR or declaration.kind == DECL_LITERAL_KIND:
                raise LibError(LibErrorKind.SHAPE, "unit replay must precede source Scalar registrations")
        var scope = source.transaction()
        try:
            _dag_native_profile(source, profile, budget)
            var scalar = _source_carrier(source, profile, budget)
            var x = source.bound_var("h2.conversion.unit.x", scalar)
            var times = _source_symbol(source, profile, "times", budget)
            var one = _source_symbol(source, profile, "one", budget)
            var expected = dag_forall(x, times(one, x) == x)
            var cited = source.cite(theorem)
            if cited.statement().node() != expected.node():
                raise LibError(LibErrorKind.SHAPE, "conversion case requires the exact source left-unit law")
            _dag_native_checked(theorem, "source multiplication unit", budget)
        except e:
            raise _abandon(scope, e^)
        scope.discard()
        var result = dag_reuse(source, target, base, theorem, name, images.constants, images.proofs,
                               budget, images.types)
        _dag_native_checked(result, "replayed multiplication unit", budget)
        h2_no_scalar_axioms(result, budget)
        return result
    except e:
        source.rollback(source_snapshot)
        target.rollback(target_snapshot)
        raise e^


def h2_case_source_laws(source: Session, var profile: _DagProfile,
                        mut budget: Budget) raises LibError -> _DagProfile:
    """Advance only source through its genuine six ACU and 24 rational laws.

    This dedicated case stops here. It does not continue the full X3 power-law/61/382 source sequence.
    """
    var snapshot = source.snapshot()
    try:
        var laws = h2_profile_facts(source, profile, _acu_law_names(), budget)
        _ = h2_register_acu(source, source.import_symbol(profile.name("plus")),
                            source.import_symbol(profile.name("zero")), source.import_symbol(profile.name("times")),
                            source.import_symbol(profile.name("one")), laws, budget)
        return h2_source_rational_laws(source, profile^)
    except e:
        source.rollback(snapshot)
        raise e^


def h2_case_source_kind(source: Session, profile: _DagProfile,
                        mut budget: Budget) raises LibError -> Declaration:
    var tx = source.transaction()
    try:
        _x2_literal_kind_into(source, profile)
        var kind = source.literal_kind_named("scalar.rationals")
        _charge(budget)
        return tx.commit(declarations=[kind]).declarations()[0]
    except e:
        raise _abandon(tx, e^)


def _literal_value(d: Session, term: Expr, kind: UInt32, numerator: Int, denominator: Int,
                   mut budget: Budget) raises LibError:
    var inspected = dag_view(d, term, budget)
    if inspected.kind() != TermView.LITERAL:
        raise LibError(LibErrorKind.SHAPE, "conversion case needs an actual literal atom")
    ref literal = inspected.literal()
    if inspected._literal_id() != kind or not literal[1]:
        raise LibError(LibErrorKind.SHAPE, "conversion case literal has another or unreadable kind")
    ref value = literal[1].value()
    var size: Int
    var rational: Rational
    try:
        size = encoded_length(LiteralImpl.EXACT_RATIONAL, value)
    except e:
        raise LibError(LibErrorKind.SHAPE, String("conversion value encoding: ", e))
    _charge(budget, UInt64(size) * 2 + 1)
    try:
        rational = value.rational()
    except e:
        raise LibError(LibErrorKind.SHAPE, String("conversion rational value: ", e))
    if rational.numerator() != numerator or rational.denominator() != denominator:
        raise LibError(LibErrorKind.SHAPE, "conversion case has another exact rational value")


def h2_case_source_fold(source: Session, profile: _DagProfile, kind: Declaration, operation: Expr,
                        two: Expr, half: Expr, mut budget: Budget) raises LibError:
    """Check the actual registered INV(2) fold, independently of a proposition canonicalized to True."""
    var scope = source.transaction()
    try:
        var identity = dag_literal_identity(source, kind, budget)
        _dag_native_profile(source, profile, budget)
        var binding = dag_literal_binding(source, identity, budget)
        if binding.implementation != LiteralImpl.EXACT_RATIONAL.code or binding.base != NONE or not binding.domain:
            raise LibError(LibErrorKind.SHAPE, "conversion source needs its exact rational domain kind")
        if not binding.carrier.same_as(_source_carrier(source, profile, budget)) or (
                not binding.domain.value().same_as(_source_symbol(source, profile, "real", budget))):
            raise LibError(LibErrorKind.SHAPE, "conversion source kind has another carrier or domain")
        _charge(budget, 10)
        var roles: List[String] = ["zero", "one", "plus", "times", "neg", "inv", "pow", "integer", "lt", "le"]
        if len(binding.operations) != len(roles):
            raise LibError(LibErrorKind.SHAPE, "conversion source kind has incomplete operation slots")
        for i in range(len(roles)):
            _charge(budget)
            if binding.operations[i][0] != i or not binding.operations[i][1].same_as(
                    _source_symbol(source, profile, roles[i], budget)):
                raise LibError(LibErrorKind.SHAPE, "conversion source kind has another operation binding")
        _ = source.refl(operation)
        if operation.node() != binding.operations[5][1].node():
            raise LibError(LibErrorKind.SHAPE, "conversion case operation is not the checked INV binding")
        _literal_value(source, two, identity, 2, 1, budget)
        _literal_value(source, half, identity, 1, 2, budget)
        var result = operation(two)
        _literal_value(source, result, identity, 1, 2, budget)
        if result.node() != half.node():
            raise LibError(LibErrorKind.SHAPE, "checked INV(2) did not produce the independent half literal")
        _ = dag_equality(source, result, half, source.eq_refl(source.base(), result))
    except e:
        raise _abandon(scope, e^)
    scope.discard()


def _return_case(target: Session, aliases: H2FullAliases, unit: Fact,
                  equations: List[Tuple[Expr, Fact]], name: String,
                  mut budget: Budget) raises LibError -> Fact:
    var tx = target.transaction()
    try:
        var frame = target.base()
        if len(equations) != 71 or len(aliases.aliases) != 71 or len(aliases.actuals) != 71:
            raise LibError(LibErrorKind.SHAPE, "conversion return requires the complete model equation family")
        _charge(budget, UInt64(len(equations)))
        for i in range(len(equations)):
            ref pair = equations[i]
            var key = dag_view(target, pair[0], budget)
            _ = target.refl(aliases.aliases[i])
            _ = target.refl(aliases.actuals[i])
            if key.kind() != TermView.CONSTANT or pair[0].node() != aliases.aliases[i].node():
                raise LibError(LibErrorKind.SHAPE, "conversion equation key has another operation")
            _charge(budget, UInt64(len(key.constant()[1])))
            var proof = target.use(frame, pair[1], type_args=key.constant()[1].copy())
            var equality = read_equality(proof)
            if equality.left.node() != pair[0].node() or equality.right.node() != aliases.actuals[i].node():
                raise LibError(LibErrorKind.SHAPE, "conversion equation has another actual-model endpoint")
            _dag_native_checked(pair[1], "conversion equation", budget)
            h2_no_scalar_axioms(pair[1], budget)
        var one = aliases.at("one")
        var plus = aliases.at("plus")
        var times = aliases.at("times")
        var inverse = aliases.at("inv")(plus(one, one))
        var half = times(one, inverse)
        if inverse.node() == half.node():
            raise LibError(LibErrorKind.SHAPE, "plain conversion certificate was erased by target normalization")
        _dag_native_checked(unit, "conversion unit", budget)
        h2_no_scalar_axioms(unit, budget)
        var certificate = target.eq_sym(target.use(frame, unit, [inverse]))
        certificate = dag_equality(target, inverse, half, certificate).proof
        var moved = dag_replace_definitions(target, frame, certificate.statement(), equations, budget,
                                             binary=[plus, times])
        var result = target.eq_mp(moved.proof, certificate)
        target._require_step_scope(result, frame)
        var actual_one = aliases.actual("one")
        var actual_inverse = aliases.actual("inv")(aliases.actual("plus")(actual_one, actual_one))
        var actual_half = aliases.actual("times")(actual_one, actual_inverse)
        result = dag_equality(target, actual_inverse, actual_half, result).proof
        var fact = target.prove_step(name, result)
        _dag_native_checked(fact, "actual conversion certificate", budget)
        h2_no_scalar_axioms(fact, budget)
        try:
            budget.charge(1)
        except e:
            raise LibError(LibErrorKind.LIMIT, String("retaining H2 conversion certificate: ", e))
        return tx.commit(facts=[fact]).facts()[0]
    except e:
        raise _abandon(tx, e^)


def h2_case_return(source: Session, target: Session, base: Snapshot, profile: _DagProfile,
                    kind: Declaration, operation: Expr, two: Expr, half: Expr,
                    aliases: H2FullAliases, unit: Fact, equations: List[Tuple[Expr, Fact]], name: String,
                    mut budget: Budget) raises LibError -> Fact:
    """At a retained top-level boundary, validate this fold and return its checked actual-model certificate."""
    var source_snapshot = source.snapshot()
    var target_snapshot = target.snapshot()
    try:
        h2_case_plain_target(source, target, base, budget)
        h2_case_source_fold(source, profile, kind, operation, two, half, budget)
        return _return_case(target, aliases, unit, equations, name, budget)
    except e:
        source.rollback(source_snapshot)
        target.rollback(target_snapshot)
        raise e^
