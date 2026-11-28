"""The Isabelle foundation on a proof DAG, assembled with fixed names and statements (ST1.4, Definition I-2).

The Isabelle profile is scalar's classical layer, the standard-names layer's logic and definitions, and the Isabelle
layer's class, description, set and natural-number declarations with its 22 foundation `Proven` schemes.
`_build_isabelle_foundation` declares them through the construction engine: `_Foundation`'s declarations and the
proofs of `_isabelle_foundation_proofs`, with the guards `class.HOL.type(TYPE[α]) ⇒ …`. Their names and statements
fix their ST1.4 identities, which a library written over the profile records. Each foundation scheme is mapped from
its Isabelle source, so an article's sourced axiom is derived from it; ∀'s defining equation specializes the binders.

All 53 declarations; the set and natural-number ones are `_isabelle_foundation_sets`'.
"""
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import (
    DagWriter, NodeId, RULE_APP_THM, RULE_DEFINE_CONST, RULE_EQ_MP, RULE_REFL, RULE_SUBST, RULE_SYM, RULE_TRUTH,
)
from ._construction_types import Derivations
from judgment_core import DagCheckView, ScratchLimits
from .errors import StoreError, StoreErrorKind, _context
from ._construction_dag import _DagConstruction
from ._isabelle_foundation_dag import _Foundation
from ._isabelle_foundation_sets import define_member, define_set, natural_law, set_law, set_parameter, specify_naturals
from ._isabelle_foundation_proofs import (
    Expansion, _Nd, and_definition, description_law, equal_intr, eta, expand, false_definition, forall_definition, guard,
    imp_definition, imp_identity, member, or_definition, pure, reflection, some_i, substitution, true_definition,
    true_or_false, use,
)
from ._producer import _NONE

comptime _RELEASE = "Isabelle2025-2"


def _decl(f: _Foundation, name: StaticString) raises StoreError -> UInt64:
    var found = f.decls.get(String(name))
    if not found:
        raise StoreError(StoreErrorKind.LIBRARY, String("the foundation has no ", name))
    return found.value()


def _logic(mut f: _Foundation, mut n: _Nd, mut budget: Budget) raises StoreError -> List[Expansion]:
    """The standard-names layer's `Proven`s: η and the native definitions of T, ∀, F, ∧, ⇒ and ∨.

    Returns:
        The definitions of ∀, ⇒, ∧ and T, which the `expanded` forms unfold.
    """
    n.funext_decl = UInt32(_decl(f, "classical.funext"))
    n.em_decl = UInt32(_decl(f, "classical.excluded_middle"))
    f.proven("judgment_store.hol.eta", eta(n, f.e, f.t, budget), budget)
    var truth = true_definition(n, f.e, f.t, budget)
    var forall = forall_definition(n, f.e, f.t, budget)
    f.proven("judgment_store.hol.definition.Data.Bool.T", truth, budget)
    f.proven("judgment_store.hol.definition.Data.Bool.!", forall, budget)
    f.proven("judgment_store.hol.definition.Data.Bool.F", false_definition(n, f.e, f.t, budget), budget)
    var conjunction = and_definition(n, f.e, f.t, budget)
    var implication = imp_definition(n, f.e, f.t, budget)
    f.proven("judgment_store.hol.definition.Data.Bool./\\\\", conjunction, budget)
    f.proven("judgment_store.hol.definition.Data.Bool.==>", implication, budget)
    f.proven("judgment_store.hol.definition.Data.Bool.\\\\/", or_definition(n, f.e, f.t, budget), budget)
    var none = List[UInt64]()
    var alpha: List[UInt64] = [f.t.tvar(f.e, "A", budget)]
    var defs = List[Expansion]()
    defs.append(Expansion(UInt32(f.e.constant(f.t.name("Data.Bool.!", budget), budget)), UInt32(forall), alpha.copy()))
    defs.append(Expansion(UInt32(f.e.constant(f.t.name("Data.Bool.==>", budget), budget)), UInt32(implication), none.copy()))
    defs.append(Expansion(UInt32(f.e.constant(f.t.name("Data.Bool./\\", budget), budget)), UInt32(conjunction), none.copy()))
    defs.append(Expansion(UInt32(f.e.constant(f.t.name("Data.Bool.T", budget), budget)), UInt32(truth), none.copy()))
    return defs^


def _proven(mut f: _Foundation, name: StaticString, proof: UInt64, mut budget: Budget) raises StoreError:
    """`f.proven` of a proof placed on the engine's chain: a natural-deduction row at a frame off the chain (a rebase
    of an earlier frame) is moved to the top by ∧I with ⊤ and ∧E₁, so the key form's `inst` row may cite it."""
    var top = _Nd.top(f.e)
    var site: UInt32
    try:
        site = DagCheckView(f.w[].view()).proof_context(UInt32(proof))
    except e:
        raise _context(e, String(name, ": "))
    f.proven(name, proof if site == top else UInt64(_Nd.at(f.e, top, UInt32(proof), budget)), budget)


def _expanded(mut f: _Foundation, mut n: _Nd, defs: List[Expansion], mut budget: Budget) raises StoreError:
    """`judgment_store.hol.expanded.0` and `.1`: η and the choice axiom with ∀, ⇒, ∧ and T unfolded."""
    _proven(f, "judgment_store.hol.expanded.0", expand(n, f.e, f.t, UInt32(eta(n, f.e, f.t, budget)), defs, budget), budget)
    var choice = _Nd.row_axiom(f.e, UInt32(_decl(f, "classical.choice")), budget)
    _proven(f, "judgment_store.hol.expanded.1", expand(n, f.e, f.t, choice, defs, budget), budget)


def _itself(mut f: _Foundation, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    var args: List[UInt64] = [type]
    return f.e.type_application(f.e.type_operator(f.t.name("core.itself", budget), budget), Span(args), budget)


def _universal(mut f: _Foundation, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    """`class.HOL.type(TYPE[τ])` from the class predicate's definition: its equation at τ applied
    to `TYPE[τ]` is `… = True`. Its rows are sequent rows on the engine's chain, so they hold wherever the chain's
    top is (natural-deduction rows at an earlier rebase frame may not see later declarations)."""
    var constant = f.e.constant(f.t.name("class.HOL.type", budget), budget)
    var d = f.e.definition_theorem(constant, budget)
    var ops: List[UInt64] = [d.declaration, d.part]
    var row = f.commit(RULE_DEFINE_CONST, ops, budget)
    var alpha: UInt64
    var equation = f.conclusion_of(row)
    try:
        # The equation `of_class[α] = …`: α is its left side's type argument.
        var view = f.w[].view()
        var lhs = view.child(NodeId(UInt32(equation)), 1)
        alpha = UInt64(view.child(lhs, 0).index)
    except e:
        raise _context(e, String("the class predicate's equation: "))
    if alpha != type:
        ops = [row, 1, alpha, type, 0]
        row = f.commit(RULE_SUBST, ops, budget)
    # Sequent rows: appThm at `TYPE[τ]` gives `of_class(TYPE[τ]) = True`; sym, and eqMp with `truth`.
    var witness = f.t.const(f.e, "core.TYPE", _itself(f, type, budget), budget)
    ops = [witness]
    var refl = f.commit(RULE_REFL, ops, budget)
    ops = [row, refl]
    var x = f.e.app_argument(row, refl, budget)
    ops.append(UInt64(0) if x == _NONE else UInt64(1))
    if x != _NONE:
        ops.append(x)
    var applied = f.commit(RULE_APP_THM, ops, budget)
    ops = [applied]
    var sym = f.commit(RULE_SYM, ops, budget)
    ops = [0]
    var truth = f.commit(RULE_TRUTH, ops, budget)
    ops = [sym, truth]
    return f.commit(RULE_EQ_MP, ops, budget)


def _property(mut f: _Foundation, ind: UInt64, successor: UInt64, zero: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    """`(∀x y. s x = s y ⇒ x = y) ∧ (∀x. ¬(s x = z))`, the infinite property of `s` and `z`."""
    var x = f.t.local(f.e, "x", ind, budget)
    var y = f.t.local(f.e, "y", ind, budget)
    var sx = f.t.app(f.e, successor, f.t.var(f.e, x, budget), budget)
    var sy = f.t.app(f.e, successor, f.t.var(f.e, y, budget), budget)
    var injective = f.t.binary(f.e, "Data.Bool.==>", f.t.eq(f.e, ind, sx, sy, budget),
                               f.t.eq(f.e, ind, f.t.var(f.e, x, budget), f.t.var(f.e, y, budget), budget), budget)
    injective = f.t.quantifier(f.e, "Data.Bool.!", x, ind, f.t.quantifier(f.e, "Data.Bool.!", y, ind, injective, budget), budget)
    var outside = f.t.quantifier(f.e, "Data.Bool.!", x, ind, f.t.not_(f.e, f.t.eq(f.e, ind, sx, zero, budget), budget), budget)
    return f.t.binary(f.e, "Data.Bool./\\", injective, outside, budget)


def _infinity_witness(mut f: _Foundation, mut budget: Budget) raises StoreError:
    """`judgment_mathlib.infinity_witness`: `∃s z. (∀x y. s x = s y ⇒ x = y) ∧
    (∀x. ¬(s x = z))`, from `classical.infinity` with `classical.successor` as `s` and its missing point as `z`."""
    var ind = f.e.type_application(f.e.type_operator(f.t.name("classical.ind", budget), budget), Span(List[UInt64]()), budget)
    var function_type = f.t.arrow(f.e, ind, ind, budget)
    var successor = f.t.const(f.e, "classical.successor", function_type, budget)
    var infinity = _Nd.row_axiom(f.e, UInt32(_decl(f, "classical.infinity")), budget)
    var injective = _Nd.row(f.e, 0x46, [UInt64(infinity)], budget)
    var missing = _Nd.row(f.e, 0x47, [UInt64(infinity)], budget)
    # ∃E on the missing point: fix it, assume ∀u. ¬(s u = point).
    var point = _Nd.fix(f.e, f.t, _Nd.site(f.e, missing), "missing", ind, budget)
    var u = f.t.local(f.e, "u", ind, budget)
    var no_preimage = f.t.quantifier(f.e, "Data.Bool.!", u, ind, f.t.not_(f.e, f.t.eq(
        f.e, ind, f.t.app(f.e, successor, f.t.var(f.e, u, budget), budget), point[2], budget), budget), budget)
    var h = _Nd.assume(f.e, point[1], no_preimage, budget)
    var both = _Nd.row(f.e, 0x45, [UInt64(_Nd.at(f.e, h, injective, budget)), UInt64(_Nd.hypothesis(f.e, h, h, budget))], budget)
    # ∃I at the point, then at the successor.
    var zero = f.t.local(f.e, "zero", ind, budget)
    var zero_predicate = f.e.abstraction(zero, _property(f, ind, successor, f.t.var(f.e, zero, budget), budget), budget)
    var s = f.t.local(f.e, "successor", function_type, budget)
    var exists_zero = f.t.quantifier(f.e, "Data.Bool.?", zero, ind,
                                     _property(f, ind, f.t.var(f.e, s, budget), f.t.var(f.e, zero, budget), budget), budget)
    var function_predicate = f.e.abstraction(s, exists_zero, budget)
    var proof: UInt32
    try:
        proof = Derivations.exists_intro(f.e.engine, zero_predicate, ind, point[2], both, budget)
        proof = Derivations.exists_intro(f.e.engine, function_predicate, function_type, successor, proof, budget)
        proof = Derivations.exists_elim(f.e.engine, missing, point[0], h, proof, budget)
    except e:
        raise _context(e, String("judgment_mathlib.infinity_witness: "))
    _proven(f, "judgment_mathlib.infinity_witness", UInt64(proof), budget)


def _scheme(mut f: _Foundation, name: StaticString, session: StaticString, theory: StaticString, theorem: StaticString,
            proof: UInt64, mut budget: Budget) raises StoreError:
    """A foundation scheme: a `Proven` named `judgment_store.isabelle.foundation.<theorem>`, mapped
    from its Isabelle source."""
    f.proven(name, proof, budget)
    var source: List[UInt64] = [f.t.name("Isabelle", budget), f.t.name(_RELEASE, budget), f.t.name(session, budget),
                                f.t.name(theory, budget), f.t.name(theorem, budget)]
    f.e.map_source(source, _decl(f, name))


def _schemes(mut f: _Foundation, mut n: _Nd, mut budget: Budget) raises StoreError:
    """The Pure schemes and the HOL schemes but the set and natural-number laws, in a fixed order, with the guards
    `class.HOL.type(TYPE[α]) ⇒ …`."""
    comptime p: StaticString = "Pure"
    _scheme(f, "judgment_store.isabelle.foundation.Pure.reflexive", p, p, "Pure.reflexive", pure(n, f.e, f.t, 0, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Pure.symmetric", p, p, "Pure.symmetric", pure(n, f.e, f.t, 1, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Pure.transitive", p, p, "Pure.transitive", pure(n, f.e, f.t, 2, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Pure.equal_intr", p, p, "Pure.equal_intr", equal_intr(n, f.e, f.t, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Pure.equal_elim", p, p, "Pure.equal_elim", pure(n, f.e, f.t, 4, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Pure.abstract_rule", p, p, "Pure.abstract_rule", pure(n, f.e, f.t, 5, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Pure.combination", p, p, "Pure.combination", pure(n, f.e, f.t, 6, budget), budget)
    var alpha = f.t.tvar(f.e, "A", budget)
    var beta = f.t.tvar(f.e, "B", budget)
    var a: List[UInt64] = [member(f.e, f.t, alpha, budget)]
    var ab: List[UInt64] = [member(f.e, f.t, alpha, budget), member(f.e, f.t, beta, budget)]
    var choice = UInt32(_decl(f, "classical.choice"))
    comptime h: StaticString = "HOL"
    comptime hol: StaticString = "HOL.HOL"
    _scheme(f, "judgment_store.isabelle.foundation.HOL.refl", h, hol, "HOL.refl",
            guard(f.e, a, UInt32(pure(n, f.e, f.t, 0, budget)), budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.HOL.eq_reflection", h, hol, "HOL.eq_reflection",
            guard(f.e, a, UInt32(reflection(n, f.e, f.t, budget)), budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.HOL.ext", h, hol, "HOL.ext",
            guard(f.e, ab, UInt32(pure(n, f.e, f.t, 5, budget)), budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.HOL.fun_arity", h, hol, "HOL.fun_arity",
            guard(f.e, ab, UInt32(_universal(f, f.t.arrow(f.e, alpha, beta, budget), budget)), budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.HOL.itself_arity", h, hol, "HOL.itself_arity",
            guard(f.e, a, UInt32(_universal(f, _itself(f, alpha, budget), budget)), budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.HOL.impI", h, hol, "HOL.impI", imp_identity(n, f.e, f.t, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.HOL.mp", h, hol, "HOL.mp", imp_identity(n, f.e, f.t, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.HOL.subst", h, hol, "HOL.subst",
            guard(f.e, a, UInt32(substitution(n, f.e, f.t, budget)), budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.HOL.True_or_False", h, hol, "HOL.True_or_False",
            true_or_false(n, f.e, f.t, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.HOL.the_eq_trivial", h, hol, "HOL.the_eq_trivial",
            guard(f.e, a, UInt32(description_law(n, f.e, f.t, choice, UInt32(_decl(f, "HOL.The")), budget)), budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Hilbert_Choice.someI", h, "HOL.Hilbert_Choice", "Hilbert_Choice.someI",
            guard(f.e, a, UInt32(some_i(n, f.e, f.t, choice, budget)), budget), budget)


def _laws(mut f: _Foundation, mut n: _Nd, set_decl: UInt64, member_decl: UInt64, spec: UInt64,
          mut budget: Budget) raises StoreError:
    """The set laws, guarded at the type definition's parameter, and the natural-number laws, in a fixed order."""
    var guards: List[UInt64] = [member(f.e, f.t, set_parameter(f.e, set_decl), budget)]
    comptime h: StaticString = "HOL"
    comptime s: StaticString = "HOL.Set"
    comptime nat: StaticString = "HOL.Nat"
    _scheme(f, "judgment_store.isabelle.foundation.Set.Collect_mem_eq", h, s, "Set.Collect_mem_eq",
            guard(f.e, guards, UInt32(set_law(n, f.e, f.t, set_decl, member_decl, True, budget)), budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Set.mem_Collect_eq", h, s, "Set.mem_Collect_eq",
            guard(f.e, guards, UInt32(set_law(n, f.e, f.t, set_decl, member_decl, False, budget)), budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Nat.Suc_Rep_inject", h, nat, "Nat.Suc_Rep_inject",
            natural_law(f.e, spec, True, budget), budget)
    _scheme(f, "judgment_store.isabelle.foundation.Nat.Suc_Rep_not_Zero_Rep", h, nat, "Nat.Suc_Rep_not_Zero_Rep",
            natural_law(f.e, spec, False, budget), budget)


def _alias(mut f: _Foundation, article: StaticString, constant: StaticString, mut budget: Budget) raises StoreError:
    f.e.alias_constant(f.t.name(article, budget), f.e.constant(f.t.name(constant, budget), budget))


def _mapped(mut f: _Foundation, article: StaticString, constant: StaticString, proven: StaticString,
            mut budget: Budget) raises StoreError:
    # The article's constant is the foundation's, which `proven` defines: for its `defineConst` and `definitionThm`.
    var head = f.e.constant(f.t.name(constant, budget), budget)
    var d = _decl(f, proven)
    f.e.map_definition(f.t.name(article, budget), head, d)
    f.e.define_by(head, d)


def _names(mut f: _Foundation, mut budget: Budget) raises StoreError:
    """The name map: article names of the foundation's constants, whose article definitions and `definitionThm`
    are the foundation's equations."""
    _alias(f, "select", "classical.epsilon", budget)
    comptime d = "judgment_store.hol.definition."
    _mapped(f, "Data.Bool.T", "Data.Bool.T", d + "Data.Bool.T", budget)
    _mapped(f, "Data.Bool.!", "Data.Bool.!", d + "Data.Bool.!", budget)
    _mapped(f, "Data.Bool.F", "Data.Bool.F", d + "Data.Bool.F", budget)
    _mapped(f, "Data.Bool./\\", "Data.Bool./\\", d + "Data.Bool./\\\\", budget)
    _mapped(f, "Data.Bool.==>", "Data.Bool.==>", d + "Data.Bool.==>", budget)
    _mapped(f, "Data.Bool.\\/", "Data.Bool.\\/", d + "Data.Bool.\\\\/", budget)
    _mapped(f, "Data.Bool.~", "Data.Bool.~", d + "Data.Bool.~", budget)
    _mapped(f, "Data.Bool.?", "Data.Bool.?", d + "Data.Bool.?", budget)
    _mapped(f, "Data.Bool.?!", "judgment_store.hol.Data.Bool.?!", d + "Data.Bool.?!", budget)
    _mapped(f, "Data.Bool.cond", "judgment_store.hol.Data.Bool.cond", d + "Data.Bool.cond", budget)


comptime PROFILE_NONE = 0
"""No foundation: the core only."""
comptime PROFILE_CLASSICAL = 1
"""The classical profile, an OpenTheory article's parent: scalar's classical layer and the standard-names layer."""
comptime PROFILE_ISABELLE = 2
"""The Isabelle profile, an Isabelle article's parent: the classical profile, `judgment_mathlib.infinity_witness` and
the Isabelle layer."""


def _build_classical_profile(mut f: _Foundation, mut n: _Nd, mut budget: Budget) raises StoreError:
    """The classical profile: scalar's classical layer and the standard-names layer's declarations, its name map
    (`select` and the ten bool constants), ∀'s definition for SPEC, and the assumptions unmapped sourced axioms may
    instantiate."""
    f.classical(budget)
    var defs = _logic(f, n, budget)
    f.definitions(budget)
    f.definition_equations(budget)
    _expanded(f, n, defs, budget)
    _names(f, budget)
    f.e.set_forall_definition(_decl(f, "judgment_store.hol.definition.Data.Bool.!"))
    f.e.add_candidate(_decl(f, "judgment_store.hol.eta"))
    f.e.add_candidate(_decl(f, "classical.choice"))
    f.e.add_candidate(_decl(f, "judgment_store.hol.expanded.0"))
    f.e.add_candidate(_decl(f, "judgment_store.hol.expanded.1"))
    f.e.add_candidate(_decl(f, "classical.excluded_middle"))
    f.e.add_candidate(_decl(f, "classical.funext"))
    f.e.add_candidate(_decl(f, "classical.infinity"))


def _build_isabelle_foundation(mut f: _Foundation, mut budget: Budget) raises StoreError:
    """The Isabelle profile: the classical profile, then `infinity_witness` and the Isabelle layer's declarations,
    each scheme mapped from its source. Identities do not depend on the order."""
    var n = _Nd()
    _build_classical_profile(f, n, budget)
    _infinity_witness(f, budget)
    f.isabelle_definitions(budget)
    f.proven("judgment_store.isabelle.universal_type", _universal(f, f.t.tvar(f.e, "A", budget), budget), budget)
    # The Set and natural-number declarations; the engine names their witnesses set.nonempty and ind.witness.
    var set_decl = define_set(f.e, f.t, budget)
    f.decls["Set.set"] = set_decl
    var member_decl = define_member(f.e, f.t, budget)
    f.decls["Set.member"] = member_decl
    var spec = specify_naturals(f.e, f.t, _decl(f, "judgment_mathlib.infinity_witness"), _decl(f, "classical.choice"), budget)
    f.decls["Nat"] = spec
    _schemes(f, n, budget)
    _laws(f, n, set_decl, member_decl, spec, budget)
    # The name map's `Nat.ind`: the type the infinity witness and the natural-number constants are over.
    f.e.alias_type_operator(f.t.name("Nat.ind", budget), f.e.type_operator(f.t.name("classical.ind", budget), budget))


def _foundation_engine(w: ArcPointer[DagWriter], limits: ScratchLimits, profile: Int,
                       mut budget: Budget) raises StoreError -> _DagConstruction:
    """The construction engine over a bank whose core prefix is committed, with a profile declared and published and
    its name and source maps installed: the bank prefix both a library's writer and its loader build (a manifest
    profile). The profile's declarations are one segment, closed, so the article's own start a new one.

    Args:
        w: The bank's writer.
        limits: The engine's scratch limits.
        profile: `PROFILE_NONE`, `PROFILE_CLASSICAL` or `PROFILE_ISABELLE`.
        budget: Charged.

    Returns:
        The engine, for the producer.

    Raises:
        StoreError: `LIBRARY` for an unknown profile; what the foundation's declarations raise.
    """
    if profile < PROFILE_NONE or profile > PROFILE_ISABELLE:
        raise StoreError(StoreErrorKind.LIBRARY, String("unknown foundation profile ", profile))
    var f = _Foundation(w, limits, budget)
    if profile == PROFILE_CLASSICAL:
        var n = _Nd()
        _build_classical_profile(f, n, budget)
    elif profile == PROFILE_ISABELLE:
        _build_isabelle_foundation(f, budget)
    # The profile is one segment: the article's own declarations open a fresh one over the profile's theory.
    f.e.engine.close_segment()
    _ = w[].publish()
    return f^.into_engine()
