"""Human-readable checked proofs and the extended complex scalar profile.

Use Session for expressions, goal-first proofs, targeted rewrites, and
calculation chains. Mathematical profiles are explicit: build_scalar and
its related builders declare the Scalar theory through judgment_core.
Persistence is available separately through the optional judgment_store.
"""
from judgment_shell import (
    Arithmetic, ArithmeticLaws, AxiomBuilder, BinderFocus, Calculation, Candidate, Checkpoint, ClaimAttachment,
    ClaimSnapshot, ClaimTable, Class, ClassBuilder, Constant, ConstantBuilder, DagNode, Declaration, Definition,
    DefinitionBuilder, Dependency, DependencyClass, EvidenceLabel, EvidenceLevel, Expr, ExprData, ExprView, Fact,
    Focus, Frame, Goal, GoalData, InstanceDefinitionBuilder, Proof, ProofRecipe, Refinement, Retained, Session,
    Snapshot, Specification, Step, Subset, SubsetBuilder, Suggestion, Tactic, TacticData, TacticReport, Tactics,
    TheorySnapshot, Transaction, Transformation, TypeConstructor, TypeData, TypeExpr, TypeExprView, acu_operators,
    arrow, assume_claim, compare, discharge, eq, exists, export_claims, expr_type, forall, hole, iff, implies,
    inspect_dag, inspect_expr, inspect_type, label, lambda_, let_value, not_, open_binder, open_binder_at, recipe,
)
from scalar import (
    ClassCase, ExactPoint, ExactValue, FilterConfig, FilterVerdict, GuardDecision, InfiniteClass, ModelTheory,
    NativeNames, NumericValue, PolyTheory, ProfileLevel, Reified, ScalarAtom, ScalarLibrary, ScalarProfile,
    ScalarRelation, TransferResult, build_analysis, build_bridges, build_classes, build_classical, build_library,
    build_model, build_scalar, build_scalar_poly, class_split, decide, default_context, evaluate, identity,
    is_generic, literal_facts, refute, reify, session, to_guard, transfer,
)
