"""Scalar library laws over a proof-DAG session: each proved by `_dag_library_derivation` and declared
`scalar.library.<name>` in one transaction, recorded as the role `library.<name>`.

The law bundles are `_dag_library_bundles._dag_law_bundles`'s, over judgment_shell's session bundles.
"""
from termbank import Budget
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Session as _DagSession
from ._dag_classical import _DagProfile, _abandon
from ._dag_library_derivations import _dag_library_derivation, _library_kind, _library_names
from ._dag_proofs import _DagProofs


def _dag_build_library(d: _DagSession, var profile: _DagProfile, mut budget: Budget) raises LibError -> _DagProfile:
    """Declare Scalar library laws over a profile with elementary definitions, including polynomial laws when present.

    Args:
        d: The session, with elementary function definitions and optionally the polynomial theory.
        profile: The roles so far; the library's are added.
        budget: The derivations' allowance.

    Returns:
        The profile with the library roles.

    Raises:
        LibError: `UNSUPPORTED` without elementary definitions; what a derivation or the session refuses. The transaction is
            discarded first and no library role remains.
    """
    if "offcut_arccsch" not in profile.roles:
        raise LibError(LibErrorKind.UNSUPPORTED, "the library requires the X4 profile")
    var poly = "poly.peval" in profile.roles
    var since = len(profile.entries)
    var tx = d.transaction()
    try:
        var p = _DagProofs(d, profile, "scalar.library")
        var names = _library_names(poly)
        for i in range(len(names)):
            var name = String("scalar.library.", names[i])
            var law = d.prove_step(name, _dag_library_derivation(d, p, _library_kind(i, poly), budget))
            profile.record(String("library.", names[i]), name, law)
        profile.commit(tx, since)
        return profile^
    except e:
        raise _abandon(tx, e^)
