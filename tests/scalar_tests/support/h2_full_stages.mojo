"""Noncircular H-2 law replay and checked registrations, through the source rational-kind boundary.

All six ACU laws are replayed before either operator registration; all 24 rational laws before either kind.
Genuine source wrappers call the existing Scalar recipes. Toy controls exercise only the checked staging APIs.
"""
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp
from judgment_shell import (
    Declaration, Expr, Fact, LibError, LibErrorKind, Session, Snapshot,
    acu_binding as dag_acu_binding, interpretation_members as dag_interpretation_members,
    literal_binding as dag_literal_binding, shared_base as dag_shared_base,
)
from judgment_store import reuse as dag_reuse
from scalar._dag_acu import _dag_acu_proof
from scalar._dag_classical import _DagProfile, _abandon, _charge
from scalar._dag_native_proofs import _dag_native_checked
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import (
    _acu_law_names, _literal_law_names, _x2_domains_into, _x2_literal_kind_into, _x2_literals_into,
    _x2_theorems_into,
)
from scalar._dag_x3_recipes import _dag_x3_proof, _x3_names
from scalar_tests.support.h2_full_images import H2FullAliases, H2FullImages
from scalar_tests.support.h2_positive_setup import _foundation
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_LITERAL_KIND


def h2_source_acu_laws(d: Session, mut budget: Budget) raises LibError -> _DagProfile:
    """The genuine X1, eight initial theorems and six ACU proofs, with no Scalar registrations yet."""
    var tx = d.transaction()
    try:
        var profile = _dag_build_x1(d, _foundation(d, budget))
        _x2_theorems_into(d, profile)
        var p = _DagProofs(d, profile, "h2.full.acu")
        var names = _acu_law_names()
        for i in range(len(names)):
            _charge(budget, UInt64(names[i].byte_length()) + 1)
            var name = String("scalar.", names[i])
            profile.record(names[i], name, d.prove_step(name, _dag_acu_proof(d, p, i)))
        profile.commit(tx, 0)
        return profile^
    except e:
        raise _abandon(tx, e^)


def h2_source_rational_laws(d: Session, var profile: _DagProfile) raises LibError -> _DagProfile:
    """The genuine six domain definitions, twelve domain theorems and 24 laws, with no rational kind."""
    var tx = d.transaction()
    var since = len(profile.entries)
    try:
        _x2_domains_into(d, profile)
        _x2_literals_into(d, profile, with_kind=False)
        profile.commit(tx, since)
        return profile^
    except e:
        raise _abandon(tx, e^)


def h2_profile_facts(d: Session, profile: _DagProfile, names: List[String],
                     mut budget: Budget) raises LibError -> List[Fact]:
    _charge(budget, UInt64(len(names)))
    var facts = List[Fact]()
    for name in names:
        _charge(budget, UInt64(name.byte_length()) + 1)
        facts.append(d.fact(profile.name(name)))
    return facts^


def _stage(source: Session, target: Session, base: Snapshot, aliases: H2FullAliases,
           rational: Bool, mut budget: Budget) raises LibError:
    var limit = dag_shared_base(source, target, base, budget)
    var count = 0
    for item in dag_interpretation_members(source, limit, False, budget):
        _charge(budget)
        if item.kind == DECL_LITERAL_KIND:
            raise LibError(LibErrorKind.SHAPE, "H2 law bootstrap precedes the source literal kind")
        if item.kind == DECL_ACU_OPERATOR:
            count += 1
    if count != (2 if rational else 0):
        raise LibError(LibErrorKind.SHAPE, "H2 source ACU stage is out of order")
    var plus_term = aliases.at("plus")
    var times_term = aliases.at("times")
    _ = target.refl(plus_term)
    _ = target.refl(times_term)
    var plus = plus_term.node()
    var times = times_term.node()
    var target_count = 0
    for item in dag_interpretation_members(target, limit, False, budget):
        _charge(budget)
        if item.kind == DECL_ACU_OPERATOR:
            var binding = dag_acu_binding(target, item.decl, budget)
            if binding.operator.node() == plus or binding.operator.node() == times:
                target_count += 1
        elif item.kind == DECL_LITERAL_KIND:
            var binding = dag_literal_binding(target, item.decl, budget)
            for operation in binding.operations:
                _charge(budget)
                if operation[1].node() == plus or operation[1].node() == times:
                    raise LibError(LibErrorKind.SHAPE, "H2 law bootstrap precedes the target alias kind")
    if target_count != (2 if rational else 0):
        raise LibError(LibErrorKind.SHAPE, "H2 target alias ACU stage is out of order")


def h2_replay_laws(source: Session, target: Session, base: Snapshot, aliases: H2FullAliases,
                    images: H2FullImages, laws: List[Fact], rational: Bool, prefix: String,
                    mut budget: Budget) raises LibError -> List[Fact]:
    """Replay the entire six/24-law batch before any registration; a failed batch publishes no prefix."""
    var tx = target.transaction()
    try:
        _stage(source, target, base, aliases, rational, budget)
        var names = _literal_law_names() if rational else _acu_law_names()
        if len(laws) != len(names):
            raise LibError(LibErrorKind.SHAPE, "H2 law batch is incomplete")
        _charge(budget, UInt64(len(laws)))
        var results = List[Fact]()
        for i in range(len(laws)):
            _charge(budget, UInt64(prefix.byte_length()) + UInt64(names[i].byte_length()) + 1)
            var fact = dag_reuse(source, target, base, laws[i], String(prefix, names[i]), images.constants,
                                 images.proofs, budget, images.types)
            _dag_native_checked(fact, names[i], budget)
            results.append(fact)
        return tx.commit(facts=results).facts()
    except e:
        raise _abandon(tx, e^)


def h2_register_acu(d: Session, plus: Expr, zero: Expr, times: Expr, one: Expr,
                    laws: List[Fact], mut budget: Budget) raises LibError -> List[Declaration]:
    """Register both operators atomically using the complete ordered six checked facts."""
    var tx = d.transaction()
    try:
        if len(laws) != 6:
            raise LibError(LibErrorKind.SHAPE, "H2 ACU registration requires all six laws")
        for law in laws:
            _charge(budget)
            _ = d.cite(law)
            _dag_native_checked(law, "H2 ACU law", budget)
        var add = d.acu_operator(plus, zero, laws[0], laws[1], laws[2])
        var mul = d.acu_operator(times, one, laws[3], laws[4], laws[5])
        return tx.commit(declarations=[add, mul]).declarations()
    except e:
        raise _abandon(tx, e^)


def h2_register_rationals(d: Session, aliases: H2FullAliases, laws: List[Fact], name: String,
                          mut budget: Budget) raises LibError -> Declaration:
    """Register exactly the model carrier/domain/ten slots with all 24 checked rational law images."""
    var tx = d.transaction()
    try:
        if len(laws) != 24:
            raise LibError(LibErrorKind.SHAPE, "H2 rational registration requires all 24 laws")
        var roles: List[String] = ["zero", "one", "plus", "times", "neg", "inv", "pow", "integer", "lt", "le"]
        var bindings = List[Tuple[LiteralOp, Expr]]()
        _charge(budget, 34)
        for i in range(len(roles)):
            bindings.append((LiteralOp(UInt8(i)), aliases.at(roles[i])))
        var sizes = [7, 7, 2, 4, 4]
        var evidence = List[Tuple[LiteralLaw, Fact]]()
        var code = 0
        for family in range(len(sizes)):
            for number in range(1, sizes[family] + 1):
                _ = d.cite(laws[code])
                _dag_native_checked(laws[code], "H2 rational law", budget)
                evidence.append((LiteralLaw(UInt8(family), UInt8(number)), laws[code]))
                code += 1
        var kind = d.literal_kind(name, LiteralImpl.EXACT_RATIONAL, aliases.carrier, aliases.at("real"),
                                  bindings, evidence)
        return tx.commit(declarations=[kind]).declarations()[0]
    except e:
        raise _abandon(tx, e^)


def h2_complete_acu(source: Session, target: Session, base: Snapshot, profile: _DagProfile,
                     aliases: H2FullAliases, images: H2FullImages,
                     mut budget: Budget) raises LibError -> List[Fact]:
    """At top level, replay six, register target aliases, then source operators; failure restores full tables."""
    var source_snapshot = source.snapshot()
    var target_snapshot = target.snapshot()
    try:
        var laws = h2_profile_facts(source, profile, _acu_law_names(), budget)
        var moved = h2_replay_laws(source, target, base, aliases, images, laws, False,
                                   "scalar.model.bootstrap.", budget)
        _ = h2_register_acu(target, aliases.at("plus"), aliases.at("zero"), aliases.at("times"),
                            aliases.at("one"), moved, budget)
        _ = h2_register_acu(source, source.import_symbol(profile.name("plus")),
                            source.import_symbol(profile.name("zero")), source.import_symbol(profile.name("times")),
                            source.import_symbol(profile.name("one")), laws, budget)
        return moved^
    except e:
        source.rollback(source_snapshot)
        target.rollback(target_snapshot)
        raise e^


def h2_complete_rationals(source: Session, target: Session, base: Snapshot, var profile: _DagProfile,
                           aliases: H2FullAliases, images: H2FullImages,
                           mut budget: Budget) raises LibError -> Tuple[_DagProfile, Declaration]:
    """At top level, replay 24, register target kind, prove ten source power laws, then register source kind."""
    var source_snapshot = source.snapshot()
    var target_snapshot = target.snapshot()
    try:
        var laws = h2_profile_facts(source, profile, _literal_law_names(), budget)
        var moved = h2_replay_laws(source, target, base, aliases, images, laws, True,
                                   "scalar.model.bootstrap.", budget)
        var kind = h2_register_rationals(target, aliases, moved, "scalar.model.image.rationals", budget)
        var tx = source.transaction()
        var since = len(profile.entries)
        try:
            var names = _x3_names()
            var p = _DagProofs(source, profile, "h2.full.powers")
            for i in range(10):
                _charge(budget, UInt64(names[i].byte_length()) + 1)
                var name = String("scalar.", names[i])
                profile.record(names[i], name, source.prove_step(name, _dag_x3_proof(source, p, i)))
            _x2_literal_kind_into(source, profile)
            profile.commit(tx, since)
        except e:
            raise _abandon(tx, e^)
        return (profile^, kind)
    except e:
        source.rollback(source_snapshot)
        target.rollback(target_snapshot)
        raise e^
