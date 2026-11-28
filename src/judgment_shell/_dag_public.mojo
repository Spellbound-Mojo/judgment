"""Public expression builders, views, derived rules, traversal and recipe execution for `judgment_shell`.

Every public entry point here takes `Session` handles, never raw storage types, and calls the module that
implements it: `_dag_views`, `_dag_derived`, `_dag_equalities`, `_dag_traversal`, `_dag_query`, `_dag_run` and
`_dag_replay`.
"""
from std.collections import Dict
from termbank import Budget
from .errors import (
    LibError,
)
from ._ws_snapshots import Snapshot
from ._ws_rows import TypeExpr
from ._ws_handles import Declaration, Expr, Fact, Frame, Step, dag_arrow, dag_exists, dag_iff, dag_lambda
from .ws_session import Session
from .ws_session import Session
from ._dag_bundle_records import (
    LawBundle,
)
from ._dag_conv_elim import (
    ConversionEliminator,
)
from ._dag_derived import (
    _cases, _chain, _contradiction, _rewrite,
)
from ._dag_equalities import (
    Equality, dag_equality,
)
from ._dag_protocol import (
    Engine,
)
from ._dag_query import QueryView, dag_query_view
from ._dag_recipes import (
    EngineRegistry, ExpanderInfo, ExpanderRegistry, FactTable, Recipe,
)
from ._dag_replay import (
    ReplaySyntax, _replay_closed_eliminated,
)
from ._dag_run import RunFailure, RunResult, dag_register_derived_rules, dag_run, dag_run_persistent
from ._dag_store import (
    TheoremStore,
)
from ._dag_traversal import EqualityWalker, dag_walk_equalities
from ._dag_views import (
    HeadIndex, DeclInfo, TermView, TypeView, dag_declarations, dag_type_view, dag_view,
)


# ---------------------------------------------------------------------------
# Pure syntax & proof-recipe constructors
# ---------------------------------------------------------------------------


def arrow(domain: TypeExpr, codomain: TypeExpr) raises LibError -> TypeExpr:
    """Build the function type `domain → codomain`.

    Args:
        domain: Argument type.
        codomain: Result type.

    Returns:
        Checked function type expression.

    Raises:
        LibError: On invalid handles or exhaustion.
    """
    return dag_arrow(domain, codomain)


def eq(left: Expr, right: Expr) raises LibError -> Expr:
    """Build the equality proposition `left = right`.

    Args:
        left: Left-hand expression.
        right: Right-hand expression of the same type.

    Returns:
        Checked equality proposition.

    Raises:
        LibError: On type mismatch, invalid handles, or exhaustion.
    """
    return left == right


def not_(proposition: Expr) raises LibError -> Expr:
    """Build the negation `¬proposition`.

    Args:
        proposition: Proposition expression.

    Returns:
        Checked negation proposition.

    Raises:
        LibError: On non-proposition, invalid handle, or exhaustion.
    """
    return ~proposition


def iff(left: Expr, right: Expr) raises LibError -> Expr:
    """Build the biconditional `left ↔ right`.

    Args:
        left: Left proposition.
        right: Right proposition.

    Returns:
        Checked equivalence proposition.

    Raises:
        LibError: On non-propositions, invalid handles, or exhaustion.
    """
    return dag_iff(left, right)


def lambda_(variable: Expr, body: Expr) raises LibError -> Expr:
    """Build the lambda abstraction `λvariable. body`.

    Args:
        variable: Bound variable expression.
        body: Abstraction body.

    Returns:
        Checked lambda expression.

    Raises:
        LibError: On invalid variable or exhaustion.
    """
    return dag_lambda(variable, body)


def exists(variable: Expr, body: Expr) raises LibError -> Expr:
    """Build the existential quantification `∃variable. body`.

    Args:
        variable: Bound variable expression.
        body: Quantified proposition.

    Returns:
        Checked existential proposition.

    Raises:
        LibError: On invalid variable, non-proposition body, or exhaustion.
    """
    return dag_exists(variable, body)


def register_derived_rules(mut registry: ExpanderRegistry, mut budget: Budget) raises LibError:
    """Register the standard derived-rule expanders in `registry`.

    Args:
        registry: Expander registry to populate.
        budget: Work allowance.

    Raises:
        LibError: On duplicate registration or exhaustion.
    """
    dag_register_derived_rules(registry, budget)


# ---------------------------------------------------------------------------
# Equality traversal, views, derived rules and recipe execution
# ---------------------------------------------------------------------------


# ---------------------------------------------------------------------------
# Views, printing, derived rules, equalities, ACU, transport, bundles, replay
# ---------------------------------------------------------------------------


def view(session: Session, e: Expr, mut budget: Budget) raises LibError -> TermView:
    """Inspect the top-level structure of `e` in `session`.

    Args:
        session: Owning session.
        e: Expression to inspect.
        budget: Work allowance.

    Returns:
        Structural `TermView`.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    return dag_view(session, e, budget)


def view(session: Session, index: HeadIndex, e: Expr, mut budget: Budget) raises LibError -> TermView:
    """Inspect `e` using a pre-built `HeadIndex`.

    Args:
        session: Owning session.
        index: Head index.
        e: Expression to inspect.
        budget: Work allowance.

    Returns:
        Structural `TermView`.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    return dag_view(session, index, e, budget)


def type_view(session: Session, t: TypeExpr, mut budget: Budget) raises LibError -> TypeView:
    """Inspect the top-level structure of type `t` in `session`.

    Args:
        session: Owning session.
        t: Type expression.
        budget: Work allowance.

    Returns:
        Structural `TypeView`.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    return dag_type_view(session, t, budget)


def type_view(session: Session, index: HeadIndex, t: TypeExpr, mut budget: Budget) raises LibError -> TypeView:
    """Inspect type `t` using a pre-built `HeadIndex`.

    Args:
        session: Owning session.
        index: Head index.
        t: Type expression.
        budget: Work allowance.

    Returns:
        Structural `TypeView`.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    return dag_type_view(session, index, t, budget)


def declarations(session: Session, mut budget: Budget) raises LibError -> List[DeclInfo]:
    """List declarations visible in `session` past the core prefix.

    Args:
        session: Owning session.
        budget: Work allowance.

    Returns:
        Declaration metadata entries in declaration order.

    Raises:
        LibError: On closed session or exhaustion.
    """
    return dag_declarations(session, budget)


def chain(session: Session, steps: List[Step]) raises LibError -> Step:
    """Chain a non-empty list of equalities or implications.

    Args:
        session: Owning session.
        steps: Steps to chain in order.

    Returns:
        Chained checked step.

    Raises:
        LibError: On empty list, mismatched endpoints, or exhaustion.
    """
    return _chain(session, steps)


def contradiction(session: Session, negative: Step, positive: Step) raises LibError -> Step:
    """Derive `False` from `¬P` and `P`.

    Args:
        session: Owning session.
        negative: Proof of `¬P`.
        positive: Proof of `P`.

    Returns:
        Checked step concluding `False`.

    Raises:
        LibError: On mismatch or exhaustion.
    """
    return _contradiction(session, negative, positive)


def cases(session: Session, disjunction: Step, left_frame: Frame, left: Step,
          right_frame: Frame, right: Step) raises LibError -> Step:
    """Eliminate `P ∨ Q` using case frames `left_frame` and `right_frame`.

    Args:
        session: Owning session.
        disjunction: Proof of `P ∨ Q`.
        left_frame: Assumption frame for `P`.
        left: Proof of `C` under `left_frame`.
        right_frame: Assumption frame for `Q`.
        right: Proof of `C` under `right_frame`.

    Returns:
        Checked step concluding `C`.

    Raises:
        LibError: On mismatch or exhaustion.
    """
    return _cases(session, disjunction, left_frame, left, right_frame, right)


def rewrite(session: Session, equation: Step, step: Step, positions: List[List[Int]]) raises LibError -> Step:
    """Rewrite selected canonical `positions` of `step` using `equation`.

    Args:
        session: Owning session.
        equation: Checked equality step.
        step: Target step.
        positions: Non-overlapping canonical slot paths.

    Returns:
        Rewritten checked step.

    Raises:
        LibError: On invalid paths or exhaustion.
    """
    return _rewrite(session, equation, step, positions)


def equality(session: Session, left: Expr, right: Expr, proof: Step) raises LibError -> Equality:
    """Construct a checked `Equality` verifying `proof` concludes `left = right`.

    Args:
        session: Owning session.
        left: Left-hand expression.
        right: Right-hand expression.
        proof: Checked equality step.

    Returns:
        Checked `Equality`.

    Raises:
        LibError: On mismatch or exhaustion.
    """
    return dag_equality(session, left, right, proof)


def walk_equalities[W: EqualityWalker](session: Session, frame: Frame, term: Expr, mut policy: W,
                                       mut budget: Budget, functions: Bool = True) raises LibError -> Equality:
    """Walk `term` recursively with `policy`, assembling a checked equality.

    Parameters:
        W: Traversal policy implementing `EqualityWalker`.

    Args:
        session: Owning session.
        frame: Proof frame.
        term: Expression to rewrite.
        policy: Traversal policy.
        budget: Work allowance.
        functions: Whether to descend into application heads.

    Returns:
        Checked `Equality`.

    Raises:
        LibError: On policy failure or exhaustion.
    """
    return dag_walk_equalities(session, frame, term, policy, budget, functions)


def query_view[
    store_origin: Origin[mut=False],
    facts_origin: Origin[mut=False],
    bundles_origin: Origin[mut=False],
    expanders_origin: Origin[mut=False],
    engines_origin: Origin[mut=False],
](session: Session, ref[store_origin] store: TheoremStore, ref[facts_origin] facts: FactTable,
  ref[bundles_origin] bundles: List[LawBundle], ref[expanders_origin] expanders: ExpanderRegistry,
  ref[engines_origin] engines: EngineRegistry) -> QueryView[
    store_origin, facts_origin, bundles_origin, expanders_origin, engines_origin
]:
    """Build a read-only `QueryView` over a session's theorem store, facts, bundles, and registries.

    Parameters:
        store_origin: Origin of `store`.
        facts_origin: Origin of `facts`.
        bundles_origin: Origin of `bundles`.
        expanders_origin: Origin of `expanders`.
        engines_origin: Origin of `engines`.

    Args:
        session: Owning session.
        store: Theorem store.
        facts: Fact table.
        bundles: Law bundles.
        expanders: Expander registry.
        engines: Engine registry.

    Returns:
        Read-only `QueryView`.
    """
    return dag_query_view(session, store, facts, bundles, expanders, engines)


def run(session: Session, recipe: Recipe, facts: FactTable, expanders: ExpanderRegistry,
        engines: EngineRegistry, mut budget: Budget) raises RunFailure -> RunResult:
    """Execute `recipe` atomically on `session` and return its checked step.

    Args:
        session: Owning session.
        recipe: Proof recipe.
        facts: Provisional fact table.
        expanders: Expander registry.
        engines: Engine registry.
        budget: Work allowance.

    Returns:
        Checked `RunResult`.

    Raises:
        RunFailure: On recipe failure or exhaustion.
    """
    return dag_run(session, recipe, facts, expanders, engines, budget)


def run_persistent(session: Session, recipe: Recipe, facts: FactTable, expanders: ExpanderRegistry,
                   mut budget: Budget) raises RunFailure -> Tuple[RunResult, List[ExpanderInfo]]:
    """Execute `recipe` deterministically for persistence, recording used expander versions.

    Args:
        session: Owning session.
        recipe: Proof recipe.
        facts: Provisional fact table.
        expanders: Expander registry.
        budget: Work allowance.

    Returns:
        `(RunResult, used_expanders)`.

    Raises:
        RunFailure: On nondeterministic expander, recipe failure, or exhaustion.
    """
    return dag_run_persistent(session, recipe, facts, expanders, budget)


# ---------------------------------------------------------------------------
# Interpretation, conversion-binding, and replay helpers (used by Store & Scalar)
# ---------------------------------------------------------------------------


def replay_closed_eliminated[M: ReplaySyntax](
    source: Session, target: Session, base: Snapshot, theorem: Fact, expected: Expr, name: String,
    images: List[Tuple[Fact, Fact, Step]], definitions: Dict[UInt32, Tuple[Expr, Fact]],
    mut syntax: M, mut eliminator: ConversionEliminator, mut work: Budget,
) raises LibError -> Fact:
    """Replay a closed theorem's proof from `source` into `target`, eliminating ACU/rational conversions.

    Parameters:
        M: Translation provider implementing `ReplaySyntax`.

    Args:
        source: Source session.
        target: Target session (with an open transaction).
        base: Common immutable snapshot.
        theorem: Source theorem to replay.
        expected: Expected translated conclusion in `target`.
        name: Publication name in `target`.
        images: Checked proof images.
        definitions: Mapped definition equations.
        syntax: Term/type/conversion translator.
        eliminator: Conversion eliminator for ACU and exact rationals.
        work: Work allowance.

    Returns:
        Newly checked theorem `Fact` in `target`.

    Raises:
        LibError: On translation or proof rejection, or exhaustion.
    """
    return _replay_closed_eliminated(
        source, target, base, theorem, expected, name, images, definitions, syntax, eliminator, work,
    )
