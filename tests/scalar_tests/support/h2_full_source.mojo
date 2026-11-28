"""The genuine H-2 source continuation after the staged six/24-law bootstrap.

These source-only stops retain roots, then all X4 definitions, then the remaining checked laws. The later target
controller must refresh images after each definition stop before replay, RETURN and publication. No B load, model
admission, target mutation, checkpoint trust or native qualification is performed here.
"""
from judgment_shell import LibError, LibErrorKind, Session, Step
from scalar._dag_classical import _DagProfile, _abandon, _charge
from scalar._dag_elementary import _elementary_definitions_into
from scalar._dag_elementary_quadrants import _dag_axes_proof
from scalar._dag_library_derivations import _dag_library_derivation, _library_kind
from scalar._dag_proofs import _DagProofs
from scalar._dag_roots import _root_definitions_into
from scalar._dag_sqrt_proofs import _sqrt_square
from scalar._dag_x4_recipes import _dag_x4_proof
from scalar_tests.support.h2_full_catalog import (
    h2_publish_source_batch, h2_source_facts, h2_source_names, h2_source_profile_charge,
)
from termbank import Budget


def h2_source_roots(d: Session, profile: _DagProfile, mut budget: Budget) raises LibError -> _DagProfile:
    """Retain sqrt/surd and sqrt_sq after exactly 60 laws and the rational kind; never rebuild the ten power laws.

    Top-level only, like the bootstrap. Public rollback restores caches as well as rows, preserving input handles
    and spent work. Success leaves a valid 61-law profile and complete visible source for the roots image refresh.
    """
    var snapshot = d.snapshot()
    try:
        _ = h2_source_facts(d, profile, 60, budget)
        _ = d.literal_kind_named("scalar.rationals")
        if "sqrt" in profile.roles or "surd" in profile.roles or "sin" in profile.roles or "poly.peval" in profile.roles:
            raise LibError(LibErrorKind.SHAPE, "H2 roots must follow the staged power/rational prefix")
        h2_source_profile_charge(profile, budget)
        var built = profile.copy()
        var since = len(built.entries)
        var tx = d.transaction()
        try:
            h2_source_profile_charge(built, budget)
            var roots = _DagProofs(d, built, "h2.full.roots")
            _root_definitions_into(d, roots, built)
            h2_source_profile_charge(built, budget)
            var p = _DagProofs(d, built, "h2.full.sqrt")
            # Same existing kind-10 recipe, with the caller's allowance rather than its dispatcher-local MAX budget.
            h2_source_profile_charge(p.profile, budget)
            var step = _sqrt_square(d, p, budget)
            built = h2_publish_source_batch(d, built^, ["sqrt_sq"], [step], False, budget)
            _ = h2_source_facts(d, built, 61, budget)
            h2_source_profile_charge(built, budget)
            built.commit(tx, since)
            return built^
        except e:
            raise _abandon(tx, e^)
    except e:
        d.rollback(snapshot)
        raise e^


def h2_source_elementary(d: Session, profile: _DagProfile, mut budget: Budget) raises LibError -> _DagProfile:
    """Retain the 24 elementary definitions and 14 cuts; stop before X4 proofs for the complete 71/62-image refresh."""
    var snapshot = d.snapshot()
    try:
        _ = h2_source_facts(d, profile, 61, budget)
        if "sqrt" not in profile.roles or "surd" not in profile.roles or "sin" in profile.roles or "poly.peval" in profile.roles:
            raise LibError(LibErrorKind.SHAPE, "H2 elementary definitions require the roots stop")
        h2_source_profile_charge(profile, budget)
        var built = profile.copy()
        h2_source_profile_charge(built, budget)
        var p = _DagProofs(d, built, "h2.full.elementary")
        # This existing builder owns its transaction and retains every captured equation. The outer public
        # snapshot also covers the adapter's imports and caches, including a refusal before that transaction.
        h2_source_profile_charge(built, budget)
        _elementary_definitions_into(d, p, built)
        _ = h2_source_facts(d, built, 61, budget)
        return built^
    except e:
        d.rollback(snapshot)
        raise e^


def h2_source_complete(d: Session, profile: _DagProfile, mut budget: Budget) raises LibError -> _DagProfile:
    """Retain X4's 82+96+96+8 proofs and X6's 39, ending at the exact non-polynomial 382-law source index.

    All proofs use the existing checked recipes. The 36 old builder quadrant helpers are not public index entries;
    these DAG quadrant recipes construct their checked premises directly. This source wrapper does not certify
    their native runtime cost. Both earlier definition/image refresh boundaries must be handled by the controller.
    """
    var snapshot = d.snapshot()
    try:
        _ = h2_source_facts(d, profile, 61, budget)
        if "offcut_arccsch" not in profile.roles or "poly.peval" in profile.roles:
            raise LibError(LibErrorKind.SHAPE, "H2 source completion requires the non-polynomial X4 definitions")
        h2_source_profile_charge(profile, budget)
        var built = profile.copy()
        var names = h2_source_names(budget)
        var since = len(built.entries)
        var tx = d.transaction()
        try:
            var starts: List[Int] = [61, 143, 239, 335, 343]
            for group in range(4):
                h2_source_profile_charge(built, budget)
                var p = _DagProofs(d, built, String("h2.full.x4.", group))
                var steps = List[Step]()
                var selected = List[String]()
                _charge(budget, UInt64(starts[group + 1] - starts[group]) * 2)
                for i in range(starts[group], starts[group + 1]):
                    _charge(budget, UInt64(names[i].byte_length()) + 1)
                    selected.append(names[i])
                    # Each dispatched recipe copies p.profile; zero endpoints also call an X4 recipe.
                    h2_source_profile_charge(p.profile, budget)
                    if (i >= 335 and i < 339) or i == 141 or i == 142:
                        # Zero endpoints dispatch one X4 recipe; the last two X4 identities copy in their helper.
                        h2_source_profile_charge(p.profile, budget)
                    if i >= 239 and i < 335:
                        # Each quadrant constructs both coordinate-uniqueness proofs before its value proof.
                        h2_source_profile_charge(p.profile, budget)
                        h2_source_profile_charge(p.profile, budget)
                    if group == 0:
                        steps.append(_dag_x4_proof(d, p, i - 61, budget))
                    else:
                        steps.append(_dag_axes_proof(d, p, i - 143, budget))
                built = h2_publish_source_batch(d, built^, selected, steps, False, budget)
            _ = h2_source_facts(d, built, 343, budget)
            h2_source_profile_charge(built, budget)
            var library = _DagProofs(d, built, "h2.full.library")
            var steps = List[Step]()
            var selected = List[String]()
            _charge(budget, 2 * 39)
            for i in range(39):
                _charge(budget, UInt64(names[343 + i].byte_length()) + 1)
                selected.append(names[343 + i])
                var kind = _library_kind(i, False)
                if kind >= 35 and kind <= 38:
                    h2_source_profile_charge(library.profile, budget)
                steps.append(_dag_library_derivation(d, library, kind, budget))
            built = h2_publish_source_batch(d, built^, selected, steps, True, budget)
            _ = h2_source_facts(d, built, 382, budget)
            h2_source_profile_charge(built, budget)
            built.commit(tx, since)
            return built^
        except e:
            raise _abandon(tx, e^)
    except e:
        d.rollback(snapshot)
        raise e^
