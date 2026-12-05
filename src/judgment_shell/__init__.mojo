"""Proof-building infrastructure on the stateless judgment kernel.

Provides session authoring, proof construction, term views, derived rules,
recipes, theorem lookup, equality conversions, and a checked engine protocol.
Concurrent scheduling is provided by client applications.
"""

from .errors import LibError, LibErrorKind, from_refusal
from .dependency_class import DependencyClass, EvidenceLevel
from ._theorem_ids import TheoremId
from .tactic_data import Candidate, ExprData, GoalData, TacticData, TypeData
from .stop import StopSignal
from .tactic_status import TacticStatus
from ._ws_snapshots import (
    ExportImport, ExportRow, ImportBase, ImportedLayer, ProfileMarker, REF_CORE, REF_IMPORT, REF_OWN, REF_PROFILE,
    Snapshot, SnapshotRows, TheoremExport, TheoremIdentity, TheoremSource, export_ref, snapshot_rows, valid_theorem_name,
)
from ._ws_rows import TypeExpr
from ._ws_details import Dependency
from ._ws_handles import (
    ClaimAttachment, Class, Declaration, Definition, Expr, Fact, Frame, InstanceDefinitionBuilder, Specification, Step,
    Subset, SubsetBuilder, TypeConstructor, acu_constants, acu_operators, compare, forall, implies,
)
from .ws_fork import ForkProof, ForkUnit
from ._ws_transactions import Retained, TheorySnapshot, Transaction
from ._ws_handles import ClassBuilder
from .ws_session import Session
from ._dag_proof import Calculation, Proof, Refinement
from ._dag_proof_rules import BinderFocus, Focus, Suggestion, Transformation
from ._dag_proof_state import Goal
from ._dag_proof_tactics import Checkpoint, Tactic, TacticReport, Tactics
from ._dag_refinement import (
    ProofRecipe, hole, recipe,
)
from ._dag_arithmetic import Arithmetic, ArithmeticLaws
from ._dag_authoring_builders import AxiomBuilder, DefinitionBuilder
from ._dag_constants import Constant, ConstantBuilder
from ._dag_views import (
    DagNode, DeclInfo, ExprView, HeadIndex, TermView, TypeExprView, TypeView, core_declarations, inspect_dag,
    inspect_expr, inspect_type, let_value, open_binder, open_binder_at, view_at,
)
from ._dag_recipes import (
    CertificateStep, CiteStep, ContextArg, DeclArg, DeclList, DerivedStep, EngineRegistry, ExpanderInfo,
    ExpanderRegistry, FactId, FactSnapshot, FactTable, HypArg, LocalArg, Operand, OperandVisitor, Recipe,
    RecipeEngine, RecipeExpander, RecipeOperandForm, RecipeStep, RecipeStepForm, RecipeStepRef, RuleStep,
    SearchStep, StoredStep, TermArg, TermPath, TermPaths, TheoremStep, TypeArg, visit_operand,
)
from ._dag_run import RunFailure, RunResult
from ._dag_connective_laws import (
    ConnectiveLaws, connective_laws,
)
from ._dag_claims import (
    ClaimSnapshot, ClaimTable, assume_claim, discharge, export_claims,
)
from ._dag_labels import (
    EvidenceLabel, label, label_unchecked,
)
from ._dag_matching import (
    Match, Pattern, match_terms,
)
from ._dag_metavars import (
    MetaId, MetaStore, instantiate,
)
from ._dag_guards import (
    Guard, GuardProofs, meaning, normalize,
)
from ._dag_supports import Activation, SupportBucket, SupportEntry
from ._dag_store import (
    GuardedTheorem, TheoremStore,
)
from ._dag_bundle_records import (
    BundleSchema, LawBundle, StatementPattern, StatementPatternBuilder, TypePattern, TypePatternBuilder,
)
from ._dag_propositions import (
    PropositionDecision, decide_proposition, simplify_proposition,
)
from ._dag_equalities import (
    Equality, abstract_equality, apply_equalities, expr_type_unchecked, read_equality, reflexivity, substitute,
    symmetric, transitive,
)
from ._dag_acu_proofs import (
    AcuLaws, acu_congruence, acu_law, acu_merge, acu_normalize, acu_right, acu_split,
)
from ._dag_conversion_core import Conversion, Converted
from ._dag_conversions import OrElse, Repeat, RewriteWith, Then, Try, UnderBinder, UnderHead
from ._dag_protocol_records import (
    Capability, ConversionCandidate, EngineDelta, EngineDescriptor, EngineEvent, EvidenceCandidate,
    ExternalClaim, GoalRequest, TransformResult,
)
from ._dag_query import QueryView
from ._dag_protocol import (
    Engine, engine_recipe, run_one,
)
from ._dag_syntax_dag import (
    SyntaxDAG, SyntaxNode, SyntaxSelector, syntax_dag,
)
from ._dag_conv_elim import (
    ConversionEliminator, EliminationAcu, EliminationRational, encode_rational,
)
from ._dag_conversion_bindings import (
    AcuBinding, LiteralBinding, acu_binding, interpretation_members, literal_binding, relation_endpoints,
)
from ._dag_replay import (
    ReplaySyntax, fact_statement_frame, replay_closed, theorem_statement,
)
from ._dag_public import (
    EqualityWalker, arrow, cases, chain, contradiction, declarations, eq, equality, exists, iff, lambda_, not_,
    query_view, register_derived_rules, replay_closed_eliminated, rewrite, run, run_persistent, type_view, view,
    walk_equalities,
)
from ._dag_builders import (
    Props, Terms,
)
from ._dag_index import (
    DiscriminationIndex,
)
from ._dag_show import (
    show,
)
from ._dag_bundles import (
    acu_declaration, bundle_from_instance, schemas, validate,
)
from ._dag_conditionals import (
    conditional_body, conditional_branch,
)
from ._dag_derived import (
    apply_theorem, by_contradiction, classical_cases, conditional_branch_fast, congruence, conjunct, conjunction,
    contradiction_convertible, disjunction_elim, equal_of_iff, exists_elim, exists_elim_closed, exists_intro,
    fresh_name, funext_of, guarded_export, iff_intro, iff_left, iff_right, move_to, not_intro, step_part,
)
from ._dag_function_acu import (
    function_acu_move,
)
from ._dag_interpret_port import (
    InterpretationScope, base_literal_kind, constant_key, expr_type, let_, literal_at, literal_identity,
    rebuild_constant, rebuild_type, require_closed, require_scope, same_session, scoped_expression, scoped_type,
    shared_base, transport_fix, type_constructor_identity,
)
from ._dag_transport import (
    replace_definitions, unfold_definition,
)
