"""Scalar's proof builders over a proof-DAG session: the shared adapter.

A context is a `DagFrame` (an assumption's frame is also its hypothesis), a judgment a `DagStep`, a local a
`DagExpr`, and a declaration a role of the profile, resolved by name. The adapter only calls the session's operations
and judgment_shell's derived rules; it never builds a step itself: `assume(d, c, φ)` gives the assumption's frame,
`fix(d, c, τ, n)` fixes a local under a fresh label and a reserved name (D10), and `clause` and `g2` instantiate a role's axiom clause.
"""
from std.collections import Dict
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Declaration as DagDeclaration, Expr as DagExpr, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Session as _DagSession,
)
from judgment_shell import conjunct as _conjunct, conjunction as _conjunction
from ._dag_classical import _DagProfile, _Fresh
from ._dag_x1 import _DagSyntax, _dag_syntax


struct _DagProofs(Movable):
    """The profile's roles, its syntax, and fresh names for one construction."""

    var profile: _DagProfile
    var s: _DagSyntax
    var fresh: _Fresh
    var held: Dict[Int, Int]
    """`H(F)` over every frame: each local this object has fixed (D10)."""
    var rationals: Optional[DagDeclaration]
    """The rational literal kind, found by name at the construction's first literal (`_rational_literal`)."""

    def __init__(out self, d: _DagSession, profile: _DagProfile, prefix: String) raises LibError:
        """Start a construction over a profile.

        Args:
            d: The session.
            profile: The roles declared so far.
            prefix: The construction's prefix for fresh names.

        Raises:
            LibError: `NO_MATCH` for a profile without the carrier or a primitive.
        """
        self.profile = profile.copy()
        self.s = _dag_syntax(d, profile)
        self.fresh = _Fresh(prefix)
        self.held = Dict[Int, Int]()
        self.rationals = None

    def assume(self, d: _DagSession, frame: DagFrame, proposition: DagExpr) raises LibError -> DagFrame:
        """Assume a proposition over a frame: the assumption frame is both the context and the hypothesis."""
        return d.assume(frame, proposition)

    def hypothesis(self, d: _DagSession, assumed: DagFrame, at: DagFrame) raises LibError -> DagStep:
        """The assumption of `assumed`, under `at`, a frame on its chain."""
        return d.hypothesis(assumed, at)

    def fix(mut self, d: _DagSession, frame: DagFrame, kind: DagType,
            hint: String) raises LibError -> Tuple[DagFrame, DagExpr]:
        """Fix a variable over a frame under the reserved name `variant(F, τ, ·prefix.hint, H(F))`, `H(F)` the locals
        this object has fixed over `F`, labelled `prefix.hint.n` and skipping labels the session has used (as
        `_Fresh`)."""
        var local_name = String("·", self.fresh.prefix, ".", hint)
        for _ in range(65_536):
            self.fresh.count += 1
            try:
                return d._fix_internal(frame, String(self.fresh.prefix, ".", hint, ".", self.fresh.count), local_name,
                                       kind, self.held)
            except e:
                # The internal entry refuses SHAPE only for a used label.
                if e.kind != LibErrorKind.SHAPE:
                    raise e^
        raise LibError(LibErrorKind.LIMIT, "fresh local name retries exhausted")

    def fact(self, d: _DagSession, role: String) raises LibError -> DagStep:
        """A role's fact at the base frame, as `k.use(root, D, [], [])`."""
        return d.use(d.base(), d.fact(self.profile.name(role)))

    def clause(self, d: _DagSession, frame: DagFrame, role: String, index: Int, count: Int,
               terms: List[DagExpr]) raises LibError -> DagStep:
        """A conjunct of a role's axiom, its leading universals instantiated at the terms."""
        var proof = _conjunct(d, d.use(frame, d.fact(self.profile.name(role))), index, count)
        for t in terms:
            proof = d.forall_elim(proof, t)
        return proof

    def g2(self, d: _DagSession, frame: DagFrame, index: Int, terms: List[DagExpr],
           facts: List[DagStep]) raises LibError -> DagStep:
        """A G2 clause at the terms, its guard discharged by the facts."""
        var proof = self.clause(d, frame, "G2", index, 15, terms)
        if len(facts):
            proof = d.imp_elim(proof, _conjunction(d, frame, facts))
        return proof

    def congr(self, d: _DagSession, frame: DagFrame, op: Int, equalities: List[DagStep]) raises LibError -> DagStep:
        """Congruence of a primitive over argument equalities."""
        return d.congruence(d.eq_refl(frame, self.s.op(op, [])), equalities)
