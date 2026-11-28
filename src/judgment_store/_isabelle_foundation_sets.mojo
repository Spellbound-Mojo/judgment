"""The Isabelle foundation's set type and natural representation on a proof DAG, from checked rows only.

The type definition `Set.set`, the definition `Set.member` and the set laws, and `judgment_mathlib.infinity_witness`
and the naturals' representation, over the construction engine. Type definitions and specifications go through the
engine's K2.6 entry points with fixed witness names, so each declaration has a fixed identity (ST1.4, Definition
I-2). Proof functions return the committed proof row of the scheme's statement, closed; the caller declares it
`Proven` and adds its guards.
"""
from termbank import Budget
from ._construction_types import Derivations
from judgment_core import DagCheckView
from .errors import StoreError, StoreErrorKind, _context
from ._construction_dag import _DagConstruction
from ._isabelle_foundation_dag import _Terms
from ._isabelle_foundation_proofs import _Nd, _identity, use
from termbank.dag import (
    RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_APP_THM, RULE_ASSUME, RULE_AXIOM, RULE_DEFINE_CONST,
    RULE_DEFINE_CONST_LIST, RULE_DEFINE_TYPE_OP, RULE_EQ_MP, RULE_REFL, RULE_SYM,
)


def _library(e: StoreError) -> StoreError:
    return _context(e, "foundation proof: ")


def _set_type(mut e: _DagConstruction, mut t: _Terms, alpha: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    # Set.set(α).
    var args: List[UInt64] = [alpha]
    return e.type_application(e.type_operator(t.name("Set.set", budget), budget), Span(args), budget)


def define_set(mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """`Set.set`: the type definition of `λP:α → bool. True` with witness `λx. True`.

    Its witness `judgment_store.isabelle.set.nonempty` (`∃P. True`) is derived by the engine from `⊢ True`, the
    predicate applied to the witness; `abs` is `Set.Collect` and `rep` is `judgment_store.isabelle.set.rep`.

    Args:
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The type definition.

    Raises:
        StoreError: What the engine raises.
    """
    var alpha = t.tvar(e, "A", budget)
    var prop = t.prop(e, budget)
    var truth = t.const(e, "Data.Bool.T", prop, budget)
    var p = t.local(e, "P", t.arrow(e, alpha, prop, budget), budget)
    var predicate = e.abstraction(p, truth, budget)
    var x = t.local(e, "x", alpha, budget)
    var witness = e.abstraction(x, truth, budget)
    var proof = _Nd.truth(e, _Nd.top(e), budget)
    var params: List[UInt64] = [t.name("A", budget)]
    var name = t.name("Set.set", budget)
    var abs = t.name("Set.Collect", budget)
    var rep = t.name("judgment_store.isabelle.set.rep", budget)
    var witness_name = t.name("judgment_store.isabelle.set.nonempty", budget)
    try:
        var d = e.engine.define_type_operator(name, abs, rep, Span(params), UInt64(proof), budget,
                                              witness_name=witness_name, predicate=predicate, argument=witness)
        return UInt64(d[0].index)
    except err:
        raise _library(err)


def define_member(mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """`Set.member`, defined as `λx A. rep A x`.

    Args:
        e: The engine; `Set.set` is defined.
        t: Term building.
        budget: Charged.

    Returns:
        The definition.

    Raises:
        StoreError: What the engine raises.
    """
    var alpha = t.tvar(e, "A", budget)
    var prop = t.prop(e, budget)
    var set_t = _set_type(e, t, alpha, budget)
    var x = t.local(e, "x", alpha, budget)
    var a = t.local(e, "A", set_t, budget)
    var rep = t.const(e, "judgment_store.isabelle.set.rep", t.arrow(e, set_t, t.arrow(e, alpha, prop, budget), budget), budget)
    var body = t.app2(e, rep, t.var(e, a, budget), t.var(e, x, budget), budget)
    var lam = e.abstraction(x, e.abstraction(a, body, budget), budget)
    return e.define_constant(t.name("Set.member", budget), lam, budget).declaration


def set_parameter(e: _DagConstruction, set_decl: UInt64) raises StoreError -> UInt64:
    """The type definition's parameter as declared (its key form), at which the set laws are proved.

    Args:
        e: The engine.
        set_decl: `Set.set`.

    Returns:
        The type variable.

    Raises:
        StoreError: What the view raises.
    """
    try:
        return UInt64(DagCheckView(e.engine.w[].view()).decl_param(UInt32(set_decl), 0))
    except err:
        raise _library(err)


def set_law(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, set_decl: UInt64, member_decl: UInt64, abstraction: Bool,
            mut budget: Budget) raises StoreError -> UInt64:
    """`Set.Collect_mem_eq` (`abstraction`) or `Set.mem_Collect_eq` before its guard.

    `∀A. Collect (λx. member x A) = A` from the type definition's first fact and the definition of `member` by
    extensionality; `∀a P. member a (Collect P) = P a` from its second fact. Stated at the type definition's own
    parameter (`set_parameter`); the `Proven` the caller declares is keyed.

    Args:
        n: The natural-deduction steps; the extensionality axiom is set.
        e: The engine.
        t: Term building.
        set_decl: `Set.set`.
        member_decl: `Set.member`.
        abstraction: Which law.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var alpha = set_parameter(e, set_decl)
    var prop = t.prop(e, budget)
    var set_t = _set_type(e, t, alpha, budget)
    var pred_t = t.arrow(e, alpha, prop, budget)
    var rep = t.const(e, "judgment_store.isabelle.set.rep", t.arrow(e, set_t, pred_t, budget), budget)
    var collect = t.const(e, "Set.Collect", t.arrow(e, pred_t, set_t, budget), budget)
    var member = t.const(e, "Set.member", t.arrow(e, alpha, t.arrow(e, set_t, prop, budget), budget), budget)
    var types: List[UInt64] = [alpha]
    if abstraction:
        var a = _Nd.fix(e, t, _Nd.top(e), "A", set_t, budget)
        var x = _Nd.fix(e, t, a[1], "x", alpha, budget)
        var lhs = e.abstraction(UInt64(x[0]), t.app2(e, member, x[2], a[2], budget), budget)
        var rhs = t.app(e, rep, a[2], budget)
        var defining = use(e, RULE_DEFINE_CONST, UInt32(member_decl), types, budget)
        var equation = n.eq_apply(e, defining, [n.eq_refl(e, x[2], alpha, budget), n.eq_refl(e, a[2], set_t, budget)], budget)
        var equal_functions = n.funext(e, lhs, rhs, x[0], alpha, prop, equation, budget)
        var applied = n.eq_apply(e, n.eq_refl(e, collect, t.arrow(e, pred_t, set_t, budget), budget), [equal_functions], budget)
        var fact = _Nd.forall_elim(e, _Nd.row(e, RULE_DEFINE_TYPE_OP, [set_decl, 3], budget), a[2], budget)
        return UInt64(_Nd.forall_intro(e, a[0], n.eq_trans(e, applied, fact, budget), budget))
    var a = _Nd.fix(e, t, _Nd.top(e), "a", alpha, budget)
    var p = _Nd.fix(e, t, a[1], "P", pred_t, budget)
    var collected = t.app(e, collect, p[2], budget)
    var defining = use(e, RULE_DEFINE_CONST, UInt32(member_decl), types, budget)
    var equation = n.eq_apply(e, defining, [n.eq_refl(e, a[2], alpha, budget), n.eq_refl(e, collected, set_t, budget)], budget)
    var fact = _Nd.forall_elim(e, _Nd.row(e, RULE_DEFINE_TYPE_OP, [set_decl, 4], budget), p[2], budget)
    var equal_functions = n.eq_subst(e, _identity(e, t, budget), fact, _Nd.truth(e, p[1], budget), budget)
    var applied = n.eq_apply(e, equal_functions, [n.eq_refl(e, a[2], alpha, budget)], budget)
    var result = n.eq_trans(e, equation, applied, budget)
    return UInt64(_Nd.forall_intro(e, a[0], _Nd.forall_intro(e, p[0], result, budget), budget))


def _ind(mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    # classical.ind.
    return e.type_application(e.type_operator(t.name("classical.ind", budget), budget), Span(List[UInt64]()), budget)


def _property(mut e: _DagConstruction, mut t: _Terms, ind: UInt64, successor: UInt64, zero: UInt64,
              mut budget: Budget) raises StoreError -> UInt64:
    # The infinite property: (∀x y. s x = s y ⇒ x = y) ∧ (∀x. ¬(s x = z)).
    var x = t.local(e, "x", ind, budget)
    var y = t.local(e, "y", ind, budget)
    var xv = t.var(e, x, budget)
    var yv = t.var(e, y, budget)
    var sx = t.app(e, successor, xv, budget)
    var injective = t.binary(e, "Data.Bool.==>", t.eq(e, ind, sx, t.app(e, successor, yv, budget), budget),
                             t.eq(e, ind, xv, yv, budget), budget)
    injective = t.quantifier(e, "Data.Bool.!", x, ind, t.quantifier(e, "Data.Bool.!", y, ind, injective, budget), budget)
    var outside = t.quantifier(e, "Data.Bool.!", x, ind, t.not_(e, t.eq(e, ind, sx, zero, budget), budget), budget)
    return t.binary(e, "Data.Bool./\\", injective, outside, budget)


def _infinity_predicate(mut e: _DagConstruction, mut t: _Terms, ind: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    # The infinity predicate: λs. ∃z. property(s, z).
    var ft = t.arrow(e, ind, ind, budget)
    var f = t.local(e, "successor", ft, budget)
    var z = t.local(e, "zero", ind, budget)
    var property = _property(e, t, ind, t.var(e, f, budget), t.var(e, z, budget), budget)
    return e.abstraction(f, t.quantifier(e, "Data.Bool.?", z, ind, property, budget), budget)


def infinity_witness(mut e: _DagConstruction, mut t: _Terms, infinity: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    """`judgment_mathlib.infinity_witness`'s proof: `∃s z. property(s, z)`.

    `classical.successor` is the first witness and the point `classical.infinity` says it misses the second.

    Args:
        e: The engine.
        t: Term building.
        infinity: The axiom `classical.infinity`, made through the engine.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var ind = _ind(e, t, budget)
    var ft = t.arrow(e, ind, ind, budget)
    var successor = t.const(e, "classical.successor", ft, budget)
    var original = _Nd.row_axiom(e, UInt32(infinity), budget)
    var missing = _Nd.row(e, RULE_AND_RIGHT, [UInt64(original)], budget)
    var point = _Nd.fix(e, t, _Nd.top(e), "missing", ind, budget)
    var u = t.local(e, "u", ind, budget)
    var no_preimage = t.quantifier(e, "Data.Bool.!", u, ind,
        t.not_(e, t.eq(e, ind, t.app(e, successor, t.var(e, u, budget), budget), point[2], budget), budget), budget)
    var h = _Nd.assume(e, point[1], no_preimage, budget)
    var left = _Nd.at(e, h, _Nd.row(e, RULE_AND_LEFT, [UInt64(original)], budget), budget)
    var conjunction = _Nd.row(e, RULE_AND_INTRO, [UInt64(left), UInt64(_Nd.hypothesis(e, h, h, budget))], budget)
    var z = t.local(e, "zero", ind, budget)
    var concrete = e.abstraction(z, _property(e, t, ind, successor, t.var(e, z, budget), budget), budget)
    try:
        var proof = Derivations.exists_intro(e.engine, concrete, ind, point[2], conjunction, budget)
        proof = Derivations.exists_intro(e.engine, _infinity_predicate(e, t, ind, budget), ft, successor, proof, budget)
        return UInt64(Derivations.exists_elim(e.engine, missing, point[0], h, proof, budget))
    except err:
        raise _library(err)


def _choose(mut e: _DagConstruction, mut t: _Terms, choice: UInt32, type: UInt64, predicate: UInt64, existence: UInt32,
            mut budget: Budget) raises StoreError -> Tuple[UInt64, UInt32]:
    # (ε P, ⊢ P (ε P)) from ⊢ ∃x. P x, by the choice axiom under ∃E.
    var prop = t.prop(e, budget)
    var epsilon = t.const(e, "classical.epsilon", t.arrow(e, t.arrow(e, type, prop, budget), type, budget), budget)
    var chosen = t.app(e, epsilon, predicate, budget)
    var x = _Nd.fix(e, t, _Nd.site(e, existence), "witness", type, budget)
    var h = _Nd.assume(e, x[1], t.app(e, predicate, x[2], budget), budget)
    var types: List[UInt64] = [type]
    var rule = use(e, RULE_AXIOM, choice, types, budget)
    rule = _Nd.forall_elim(e, _Nd.forall_elim(e, rule, predicate, budget), x[2], budget)
    var branch = _Nd.imp_elim(e, rule, _Nd.hypothesis(e, h, h, budget), budget)
    try:
        return (chosen, Derivations.exists_elim(e.engine, existence, x[0], h, branch, budget))
    except err:
        raise _library(err)


def specify_naturals(mut e: _DagConstruction, mut t: _Terms, witness: UInt64, choice: UInt64,
                     mut budget: Budget) raises StoreError -> UInt64:
    """`Nat.Suc_Rep` and `Nat.Zero_Rep`: chosen by ε from the infinity witness.

    The specification's theorem `{s = ε…, z = ε…} ⊢ property(s, z)` rewrites the chosen pair's property at each
    hypothesis (`appThm`, `eqMp`); its witness is `judgment_store.isabelle.ind.witness`.

    Args:
        e: The engine.
        t: Term building.
        witness: `judgment_mathlib.infinity_witness`, made through the engine.
        choice: The profile's choice axiom (`classical.choice`).
        budget: Charged.

    Returns:
        The specification.

    Raises:
        StoreError: What the engine raises.
    """
    var ind = _ind(e, t, budget)
    var ft = t.arrow(e, ind, ind, budget)
    var existence = _Nd.row(e, RULE_AXIOM, [witness, 0], budget)
    var successor = _choose(e, t, UInt32(choice), ft, _infinity_predicate(e, t, ind, budget), existence, budget)
    var zl = t.local(e, "zero", ind, budget)
    var zero_predicate = e.abstraction(zl, _property(e, t, ind, successor[0], t.var(e, zl, budget), budget), budget)
    var zero = _choose(e, t, UInt32(choice), ind, zero_predicate, successor[1], budget)
    var s = t.local(e, "s", ft, budget)
    var z = t.local(e, "z", ind, budget)
    var sv = t.var(e, s, budget)
    var zv = t.var(e, z, budget)
    var hs = _Nd.row(e, RULE_ASSUME, [t.eq(e, ft, sv, successor[0], budget)], budget)
    var hz = _Nd.row(e, RULE_ASSUME, [t.eq(e, ind, zv, zero[0], budget)], budget)
    var sf = t.local(e, "successor", ft, budget)
    var motive_f = e.abstraction(sf, _property(e, t, ind, t.var(e, sf, budget), zero[0], budget), budget)
    var congruence = _Nd.row(e, RULE_APP_THM, [UInt64(_Nd.row(e, RULE_REFL, [motive_f], budget)),
                                           UInt64(_Nd.row(e, RULE_SYM, [UInt64(hs)], budget)), 0], budget)
    var proof = _Nd.row(e, RULE_EQ_MP, [UInt64(congruence), UInt64(zero[1])], budget)
    var sz = t.local(e, "zero", ind, budget)
    var motive_z = e.abstraction(sz, _property(e, t, ind, sv, t.var(e, sz, budget), budget), budget)
    congruence = _Nd.row(e, RULE_APP_THM, [UInt64(_Nd.row(e, RULE_REFL, [motive_z], budget)),
                                       UInt64(_Nd.row(e, RULE_SYM, [UInt64(hz)], budget)), 0], budget)
    proof = _Nd.row(e, RULE_EQ_MP, [UInt64(congruence), UInt64(proof)], budget)
    var names: List[UInt64] = [t.name("Nat.Suc_Rep", budget), t.name("Nat.Zero_Rep", budget)]
    var locals: List[UInt64] = [s, z]
    var witness_name = t.name("judgment_store.isabelle.ind.witness", budget)
    try:
        return UInt64(e.engine.define_constant_list(Span(names), Span(locals), UInt64(proof), budget,
                                                    witness_name=witness_name)[0].index)
    except err:
        raise _library(err)


def natural_law(mut e: _DagConstruction, specification: UInt64, injective: Bool, mut budget: Budget) raises StoreError -> UInt64:
    """`Nat.Suc_Rep_inject` (`injective`) or `Nat.Suc_Rep_not_Zero_Rep`: a conjunct of the specification's theorem.

    Args:
        e: The engine.
        specification: The naturals' specification.
        injective: Which conjunct.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var law = _Nd.row(e, RULE_DEFINE_CONST_LIST, [specification, 3], budget)
    return UInt64(_Nd.row(e, RULE_AND_LEFT if injective else RULE_AND_RIGHT, [UInt64(law)], budget))
