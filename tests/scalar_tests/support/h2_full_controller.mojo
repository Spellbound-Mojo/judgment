"""Complete 382-theorem H-2 target controller using checked ACU + ExactRational conversion elimination.

Staged non-circular execution over one checked Library.snapshot:
1. Build genuine 35-obligation conservative model in target, plus 71 opaque aliases (`scalar.model.image.*`).
2. Stage 1 (0..14): X1 + 8 theorems + 6 ACU laws -> plain `dag_reuse` into target (gives checked target ACU laws
   on aliases; NO target ACU registrations); then register ACU in source only.
3. Stage 2 (14..50): 6 domain definitions + 12 domain theorems + 24 rational laws -> refresh images ->
   `dag_reuse_batch_eliminated` with ACU elimination (gives checked target proofs of all 24 rational laws on aliases;
   NO target literal registrations).
4. Stage 3 (50..60): 10 X3 power laws + source rational kind `scalar.rationals` ->
   `dag_reuse_batch_eliminated` with ACU + ExactRational elimination.
5. Stage 4a (60..61): roots (`sqrt`, `surd`, `sqrt_sq`) -> refresh images -> `dag_reuse_batch_eliminated`.
6. Stage 4b (61..382): 24 elementary + 14 cuts + 321 theorems (82 X4 + 96 axes + 96 quadrants + 8 endpoints + 39 X6) ->
   refresh images -> `dag_reuse_batch_eliminated`.
7. RETURN: unfold all 71 aliases (`aliases.backward`) on every replayed theorem and publish all 382 original theorem
   names (`scalar.<role>`) in target with zero target Scalar axioms, zero target ACU/literal registrations, and zero
   statement-only imports.
"""
from std.collections import Dict
from std.testing import assert_equal
from judgment_shell import (
    AcuLaws, DependencyClass, EliminationAcu, EliminationRational, Expr, Fact, LibError, LibErrorKind,
    Session, Snapshot, TypeExpr, interpretation_members as dag_interpretation_members,
    same_session as dag_same_session, shared_base as dag_shared_base,
)
from judgment_store import reuse_batch_eliminated as dag_reuse_batch_eliminated
from scalar._dag_classical import _DagProfile, _abandon, _charge
from scalar._dag_model_carrier import _carrier
from scalar._dag_model_definitions import _model_definitions_into
from scalar._dag_native_proofs import _dag_native_checked
from scalar._dag_x2 import _acu_law_names
from scalar_tests.support.h2_full_catalog import h2_source_facts, h2_source_names
from scalar_tests.support.h2_full_images import (
    H2FullAliases, H2FullImages, h2_full_aliases, h2_full_images, h2_no_scalar_axioms,
)
from scalar_tests.support.h2_full_setup import h2_full_model_obligations
from scalar_tests.support.h2_full_source import h2_source_complete, h2_source_elementary, h2_source_roots
from scalar_tests.support.h2_full_stages import (
    h2_profile_facts, h2_register_acu, h2_source_acu_laws, h2_source_rational_laws,
)
from scalar_tests.support.h2_genuine_source import h2_source_powers_and_kind
from scalar_tests.support.h2_positive_images import _transport
from scalar_tests.support.h2_positive_setup import h2_natives
from scalar_tests.support.h2_library_result import h2_qualify_library_result
from scalar_tests.support.h2_source_checks import (
    check_completed_source, check_continuation_refusal, check_elementary_definitions,
    check_powers_refusals, check_source_inventory, check_source_retained, check_source_sentinels,
    check_source_unit, expected_source_names, source_prefix,
)
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_AXIOM, DECL_LITERAL_KIND


@fieldwise_init
struct H2FullResult(Copyable, Movable):
    var names: List[String]
    var facts: List[Fact]
    var aliases: H2FullAliases


def _build_full_model(target: Session, roots: Dict[String, String],
                      mut budget: Budget) raises LibError -> _DagProfile:
    var tx = target.transaction()
    try:
        var natives = h2_natives(target, budget)
        var model = _carrier(target, natives, budget)
        var profile = _DagProfile()
        _model_definitions_into(target, natives, model, profile)
        var obligations = h2_full_model_obligations(target, model, profile, roots, budget)
        if len(obligations) != 35:
            raise LibError(LibErrorKind.SHAPE, "H2 full model requires all 35 x82 obligations")
        _charge(budget, UInt64(len(profile.entries)) * 3)
        profile.commit(tx, 0)
        return profile^
    except e:
        raise _abandon(tx, e^)


def _merge_proofs(base_proofs: List[Tuple[Fact, Fact]],
                  replayed: List[Tuple[Fact, Fact]]) -> List[Tuple[Fact, Fact]]:
    var out = base_proofs.copy()
    for pair in replayed:
        out.append(pair)
    return out^


def _source_role(names: List[String], idx: Int) -> String:
    return String("library.", names[idx]) if idx >= 343 else names[idx].copy()


def _batch_slice(source: Session, profile: _DagProfile, names: List[String],
                 begin: Int, end: Int, alias_prefix: String) raises LibError -> List[Tuple[Fact, String]]:
    var out = List[Tuple[Fact, String]](capacity=end - begin)
    for i in range(begin, end):
        var role = _source_role(names, i)
        var src_fact = source.fact(profile.name(role))
        out.append((src_fact, String(alias_prefix, role)))
    return out^


def h2_run_full_382(source: Session, target: Session, base: Snapshot,
                    roots: Dict[String, String], mut budget: Budget) raises -> H2FullResult:
    """Execute the full 382-theorem H-2 replay, RETURN, and publication with zero target Scalar axioms or registrations."""
    if dag_same_session(source, target):
        raise LibError(LibErrorKind.SHAPE, "H2 needs distinct source and target sessions")
    var names = h2_source_names(budget)
    var expected_names = expected_source_names()
    check_source_inventory(expected_names)
    var model = _build_full_model(target, roots, budget)
    var aliases = h2_full_aliases(target, model, budget)
    print("H2 full: 35 checked model obligations and 71 aliases retained")

    # Stage 1 (0..14): X1 + 8 theorems + 6 ACU laws, pre-ACU, pre-literal
    var profile = h2_source_acu_laws(source, budget)
    check_source_unit(source, profile)
    var retained = source_prefix(source, profile, expected_names, 14)
    var images_x1 = h2_full_images(source, target, base, profile, model, aliases, "h2.full.img.x1.", budget)
    var batch1_in = _batch_slice(source, profile, names, 0, 14, "scalar.model.alias.")
    var batch1_out = dag_reuse_batch_eliminated(
        source, target, base, batch1_in, images_x1.constants, images_x1.proofs, budget, images_x1.types,
    )
    var replayed_pairs = List[Tuple[Fact, Fact]](capacity=382)
    var alias_facts = List[Fact](capacity=382)
    for i in range(14):
        replayed_pairs.append((batch1_in[i][0], batch1_out[i]))
        alias_facts.append(batch1_out[i])
    var plus_acu = AcuLaws(aliases.at("plus"), List[TypeExpr](), aliases.at("zero"),
                              batch1_out[8], batch1_out[9], batch1_out[10])
    var times_acu = AcuLaws(aliases.at("times"), List[TypeExpr](), aliases.at("one"),
                               batch1_out[11], batch1_out[12], batch1_out[13])
    # Register ACU ONLY in source!
    var src_acu_laws = h2_profile_facts(source, profile, _acu_law_names(), budget)
    var src_acu_decls = h2_register_acu(
        source,
        source.import_symbol(profile.name("plus")), source.import_symbol(profile.name("zero")),
        source.import_symbol(profile.name("times")), source.import_symbol(profile.name("one")),
        src_acu_laws, budget,
    )
    var elim_acu: List[EliminationAcu] = [
        EliminationAcu(src_acu_decls[0].declaration(), plus_acu.copy()),
        EliminationAcu(src_acu_decls[1].declaration(), times_acu.copy()),
    ]
    print("H2 full: Stage 1 (0..14) replayed; source ACU registered; target ACU = 0")

    # Stage 2 (14..50): 6 domain defs + 12 domain theorems + 24 rational laws (eliminating ACU)
    profile = h2_source_rational_laws(source, profile^)
    check_source_retained(source, profile, expected_names, retained)
    retained = source_prefix(source, profile, expected_names, 50)
    var images_dom = h2_full_images(source, target, base, profile, model, aliases, "h2.full.img.dom.", budget)
    var batch2_in = _batch_slice(source, profile, names, 14, 50, "scalar.model.alias.")
    var batch2_out = dag_reuse_batch_eliminated(
        source, target, base, batch2_in, images_dom.constants,
        _merge_proofs(images_dom.proofs, replayed_pairs),
        budget, images_dom.types, elim_acu,
    )
    for i in range(len(batch2_out)):
        replayed_pairs.append((batch2_in[i][0], batch2_out[i]))
        alias_facts.append(batch2_out[i])
    var target_rat_laws = List[Fact](capacity=24)
    for i in range(12, 36):
        target_rat_laws.append(batch2_out[i])
    print("H2 full: Stage 2 (14..50) replayed (12 domain + 24 rational laws)")

    # Stage 3 (50..60): 10 X3 power laws + source rational kind `scalar.rationals`
    check_powers_refusals(source, profile, expected_names, retained)
    profile = h2_source_powers_and_kind(source, profile, budget)
    check_source_retained(source, profile, expected_names, retained)
    assert_equal(len(h2_source_facts(source, profile, 60, budget)), 60)
    retained = source_prefix(source, profile, expected_names, 60)
    var src_rat_decl = source.literal_kind_named("scalar.rationals").declaration()
    var rat_op_roles: List[String] = ["zero", "one", "plus", "times", "neg", "inv", "pow", "integer", "lt", "le"]
    var rat_ops = List[Expr](capacity=10)
    for role in rat_op_roles:
        rat_ops.append(aliases.at(role))
    var elim_rat: List[EliminationRational] = [
        EliminationRational(src_rat_decl, aliases.carrier, aliases.at("real"),
                               rat_ops^, target_rat_laws^, plus_acu.copy(), times_acu.copy())
    ]
    var batch3_in = _batch_slice(source, profile, names, 50, 60, "scalar.model.alias.")
    var batch3_out = dag_reuse_batch_eliminated(
        source, target, base, batch3_in, images_dom.constants,
        _merge_proofs(images_dom.proofs, replayed_pairs),
        budget, images_dom.types, elim_acu, elim_rat,
    )
    for i in range(len(batch3_out)):
        replayed_pairs.append((batch3_in[i][0], batch3_out[i]))
        alias_facts.append(batch3_out[i])
    print("H2 full: Stage 3 (50..60) replayed (10 power laws); source rational kind registered; target kind = 0")

    # Stage 4a (60..61): roots (`sqrt`, `surd`, `sqrt_sq`)
    check_continuation_refusal(source, profile, 0)
    profile = h2_source_roots(source, profile, budget)
    check_source_retained(source, profile, expected_names, retained)
    retained = source_prefix(source, profile, expected_names, 61)
    var images_roots = h2_full_images(source, target, base, profile, model, aliases, "h2.full.img.roots.", budget)
    var batch4a_in = _batch_slice(source, profile, names, 60, 61, "scalar.model.alias.")
    var batch4a_out = dag_reuse_batch_eliminated(
        source, target, base, batch4a_in, images_roots.constants,
        _merge_proofs(images_roots.proofs, replayed_pairs),
        budget, images_roots.types, elim_acu, elim_rat,
    )
    replayed_pairs.append((batch4a_in[0][0], batch4a_out[0]))
    alias_facts.append(batch4a_out[0])
    print("H2 full: Stage 4a (60..61) replayed (sqrt_sq)")

    # Stage 4b (61..382): elementary definitions + cuts + 321 theorems
    check_continuation_refusal(source, profile, 1)
    var before_definitions = len(profile.entries)
    profile = h2_source_elementary(source, profile, budget)
    check_source_retained(source, profile, expected_names, retained)
    check_elementary_definitions(profile, before_definitions)
    var images_full = h2_full_images(source, target, base, profile, model, aliases, "h2.full.img.full.", budget)
    check_continuation_refusal(source, profile, 2)
    profile = h2_source_complete(source, profile, budget)
    check_source_retained(source, profile, expected_names, retained)
    check_completed_source(source, profile, expected_names)
    check_source_sentinels(source, profile)
    h2_qualify_library_result(source, profile, False, budget)
    print("H2 full: source catalog, provenance, stage refusals, retention and library bundles checked")
    _ = h2_source_facts(source, profile, 382, budget)
    var batch4b_in = _batch_slice(source, profile, names, 61, 382, "scalar.model.alias.")
    var batch4b_out = dag_reuse_batch_eliminated(
        source, target, base, batch4b_in, images_full.constants,
        _merge_proofs(images_full.proofs, replayed_pairs),
        budget, images_full.types, elim_acu, elim_rat,
    )
    for i in range(len(batch4b_out)):
        replayed_pairs.append((batch4b_in[i][0], batch4b_out[i]))
        alias_facts.append(batch4b_out[i])
    print("H2 full: Stage 4b (61..382) replayed (all 321 elementary/axes/quadrants/endpoints/X6 theorems)")

    # RETURN: unfold all 71 aliases back to actual model operations and publish all 382 original theorem names!
    var pub_tx = target.transaction()
    var final_facts = List[Fact](capacity=382)
    try:
        for i in range(382):
            var role = _source_role(names, i)
            var pub_name = String("scalar.", role)
            var returned = _transport(target, target.cite(alias_facts[i]), aliases.backward, budget)
            var fact = target.prove_step(pub_name, returned)
            _dag_native_checked(fact, role, budget)
            h2_no_scalar_axioms(fact, budget)
            for dep in fact.dependencies():
                _charge(budget)
                if dep.cls == DependencyClass.IMPORTED_STATEMENT:
                    raise LibError(LibErrorKind.SHAPE, String("H2 theorem ", pub_name, " depends on an imported statement"))
            final_facts.append(fact)
        final_facts = pub_tx.commit(facts=final_facts).facts()
    except e:
        raise _abandon(pub_tx, e^)

    # Verify target catalog has 0 new axioms, 0 ACU registrations, 0 literal registrations!
    var limit = dag_shared_base(source, target, base, budget)
    for decl in dag_interpretation_members(target, limit, False, budget):
        if decl.kind == DECL_AXIOM or decl.kind == DECL_ACU_OPERATOR or decl.kind == DECL_LITERAL_KIND:
            raise LibError(LibErrorKind.SHAPE, String("unexpected target declaration kind ", decl.kind, " at ", decl.name))

    print("H2 full: RETURN complete; all 382 original theorem names published with 0 Scalar axioms and 0 target registrations")
    return H2FullResult(names^, final_facts^, aliases^)
