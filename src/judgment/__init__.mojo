"""Human-readable checked proofs and the extended complex scalar profile.

Use Session for expressions, goal-first proofs, targeted rewrites, and
calculation chains. Mathematical profiles are explicit: build_scalar and
its related builders declare the Scalar theory through judgment_core.
Persistence is available separately through the optional judgment_store.
"""
from judgment_shell import (
    Arithmetic, ArithmeticLaws, AxiomBuilder, BinderFocus, Calculation, Candidate, Checkpoint, Class,
    ClassBuilder, Constant, ConstantBuilder, Definition, DefinitionBuilder, Expr, ExprData, Fact, Focus,
    Frame, Goal, GoalData, InstanceDefinitionBuilder, Proof, ProofRecipe, Refinement, Retained, Session,
    Snapshot, Specification, Step, Subset, SubsetBuilder, Suggestion, Tactic, TacticData, TacticReport,
    Tactics, TheorySnapshot, Transaction, Transformation, TypeConstructor, TypeData, TypeExpr, arrow, eq,
    exists, forall, hole, iff, implies, lambda_, not_, recipe,
)
from scalar import (
    ClassCase, ExactPoint, ExactValue, FilterConfig, FilterVerdict, GuardDecision, InfiniteClass, ModelTheory,
    NativeNames, NumericValue, PolyTheory, ProfileLevel, Reified, ScalarAtom, ScalarLibrary, ScalarProfile,
    ScalarRelation, TransferResult, build_analysis, build_bridges, build_classes, build_classical, build_library,
    build_model, build_scalar, build_scalar_poly, class_split, decide, default_context, evaluate, identity,
    is_generic, literal_facts, refute, reify, session, to_guard, transfer,
)
