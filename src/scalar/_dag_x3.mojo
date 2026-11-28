"""Power, root, and square-root results over a proof-DAG session, in declaration order: literal laws, ten algebraic
power laws, the rational literal kind, then `scalar.sqrt`, `scalar.surd`, and `sqrt_sq`.

`sqrt_sq` builds rational literals of the kind declared just before (`_rational_literal`); `with_sqrt_sq=False` stops
before it.
"""
from judgment_shell import LibError
from judgment_shell import Session as _DagSession
from ._dag_classical import _DagProfile, _abandon
from ._dag_proofs import _DagProofs
from ._dag_roots import _root_definitions_into
from ._dag_x2 import _x2_literal_kind_into
from ._dag_x3_recipes import _dag_x3_proof, _x3_names


def _dag_build_x3(d: _DagSession, var profile: _DagProfile, with_sqrt_sq: Bool = True) raises LibError -> _DagProfile:
    """Declare power and root results over a profile that does not yet contain the rational literal kind.

    All of it or nothing (G9): one transaction, committed with every new role retained.

    Args:
        d: The session with the carrier laws and literal laws.
        profile: Existing roles; power, root, and literal-kind roles are added.
        with_sqrt_sq: False to stop before `sqrt_sq`.

    Returns:
        The profile with the new power and root roles.

    Raises:
        LibError: What the session refuses; the transaction is discarded first and no new role remains.
    """
    var since = len(profile.entries)
    var tx = d.transaction()
    try:
        var names = _x3_names()
        var p = _DagProofs(d, profile, "scalar.x3")
        for kind in range(10):
            var name = String("scalar.", names[kind])
            profile.record(names[kind], name, d.prove_step(name, _dag_x3_proof(d, p, kind)))
        _x2_literal_kind_into(d, profile)
        var roots = _DagProofs(d, profile, "scalar.x3.roots")
        _root_definitions_into(d, roots, profile)
        if with_sqrt_sq:
            var q = _DagProofs(d, profile, "scalar.x3.sqrt")
            var name = String("scalar.", names[10])
            profile.record(names[10], name, d.prove_step(name, _dag_x3_proof(d, q, 10)))
        profile.commit(tx, since)
        return profile^
    except e:
        raise _abandon(tx, e^)
