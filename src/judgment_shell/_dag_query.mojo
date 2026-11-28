"""Immutable engine workspace queries over a checked construction-time session theory."""
from .errors import _charge as _charge_work

from std.memory import ArcPointer, Pointer
from termbank import Budget

from .errors import LibError, LibErrorKind
from ._ws_state import _DagState
from ._ws_rows import _same
from ._ws_handles import Step
from .ws_session import Session
from ._dag_bundle_records import LawBundle
from ._dag_recipes import EngineRegistry, ExpanderRegistry, FactId, FactTable, Recipe, RecipeStep
from ._dag_run import _undo, dag_run
from ._dag_store import TheoremStore
from ._dag_theory import DagTheory


comptime _charge = _charge_work["engine query work: ", True]


struct QueryView[
    store_origin: Origin[mut=False], facts_origin: Origin[mut=False], bundles_origin: Origin[mut=False],
    expanders_origin: Origin[mut=False], engines_origin: Origin[mut=False],
]:
    """Borrow a caller-selected workspace without exposing mutation, as `QueryView`.

    The caller supplies only facts and bundles eligible for its request's
    evidence policy. This view has no scheduler or publication authority.
    Fact reads execute their recipes and validate their advertised statements.
    Borrowed structures must outlive this view; handles are checked when read.

    Parameters:
        store_origin: The immutable origin of the theorem store.
        facts_origin: The immutable origin of the provisional fact table.
        bundles_origin: The immutable origin of the bundle list.
        expanders_origin: The immutable origin of the expander registry.
        engines_origin: The immutable origin of the recipe engine registry.
    """

    var _theory: DagTheory
    var _state: ArcPointer[_DagState]
    var _store: Pointer[TheoremStore, Self.store_origin]
    var _facts: Pointer[FactTable, Self.facts_origin]
    var _bundles: Pointer[List[LawBundle], Self.bundles_origin]
    var _expanders: Pointer[ExpanderRegistry, Self.expanders_origin]
    var _engines: Pointer[EngineRegistry, Self.engines_origin]

    def __init__(out self, d: Session, ref[Self.store_origin] store: TheoremStore,
                 ref[Self.facts_origin] facts: FactTable, ref[Self.bundles_origin] bundles: List[LawBundle],
                 ref[Self.expanders_origin] expanders: ExpanderRegistry,
                 ref[Self.engines_origin] engines: EngineRegistry):
        """Borrow the workspace and execution registries without copying them.

        Args:
            d: The workspace owner.
            store: The visible theorem store.
            facts: The caller-selected fact recipes and advertised statements.
            bundles: Caller-selected law bundle records.
            expanders: The authorized recipe expansion callbacks.
            engines: The authorized L2 SEARCH callbacks.
        """
        self = Self(d, DagTheory(d), store, facts, bundles, expanders, engines)

    def __init__(out self, d: Session, theory: DagTheory, ref[Self.store_origin] store: TheoremStore,
                 ref[Self.facts_origin] facts: FactTable, ref[Self.bundles_origin] bundles: List[LawBundle],
                 ref[Self.expanders_origin] expanders: ExpanderRegistry,
                 ref[Self.engines_origin] engines: EngineRegistry):
        """Borrow the workspace and execution registries without copying them.

        Args:
            d: The workspace owner.
            theory: The fixed checked theory, validated when read.
            store: The visible theorem store.
            facts: The caller-selected fact recipes and advertised statements.
            bundles: Caller-selected law bundle records.
            expanders: The authorized recipe expansion callbacks.
            engines: The authorized L2 SEARCH callbacks.
        """
        self._theory = theory
        self._state = d._state.copy()
        self._store = Pointer(to=store)
        self._facts = Pointer(to=facts)
        self._bundles = Pointer(to=bundles)
        self._expanders = Pointer(to=expanders)
        self._engines = Pointer(to=engines)

    def theory(self, d: Session, mut budget: Budget) raises LibError -> DagTheory:
        """Read the checked construction-time theory.

        Args:
            d: The owning session.
            budget: Shared validation allowance.

        Returns:
            The fixed checked theory handle.

        Raises:
            LibError: Ownership, stale capture or budget refusal.
        """
        self._check(d, budget)
        return self._theory

    def _check(self, d: Session, mut budget: Budget) raises LibError:
        _charge(budget)
        _same(self._state, d._state)
        _same(self._store[]._claims._state, d._state)
        _same(self._facts[]._state, d._state)
        self._theory._check(d)

    def store(self) -> ref[Self.store_origin] TheoremStore:
        """Borrow the theorem store immutably.

        Returns:
            A read-only store for lookup and records.
        """
        return self._store[]

    def fact_count(self) -> Int:
        """Count the caller-selected provisional facts.

        Returns:
            The number of valid table-local slots; use `fact` to check one.
        """
        return len(self._facts[]._facts)

    def _run(self, d: Session, recipe: Recipe, mut budget: Budget) raises LibError -> Step:
        self._check(d, budget)
        var transaction = d.transaction()
        try:
            var result: Step
            try:
                result = dag_run(d, recipe, self._facts[], self._expanders[], self._engines[], budget).step
            except failure:
                raise failure.error.copy()
            self._check(d, budget)
            self._theory._step(d, result, budget)
            var retained = transaction.commit(steps=[result])
            return retained._steps[0]
        except error:
            raise _undo(transaction, error^)

    def fact(self, d: Session, id: FactId, mut budget: Budget) raises LibError -> Step:
        """Read a fact only after checking its recipe and advertised conclusion.

        Args:
            d: The owning session.
            id: A table-local fact identifier.
            budget: Shared allowance for citation and recipe execution.

        Returns:
            The session step, validated at its advertised frame's entry.

        Raises:
            LibError: Invalid ids (`FORMAT`), false fact claims (`SHAPE`), recipe errors, ownership, liveness and
                budget refusals, preserving kernel kinds.
        """
        self._check(d, budget)
        if id.index < 0 or id.index >= len(self._facts[]._facts):
            raise LibError(LibErrorKind.FORMAT, "Invalid query fact index")
        ref advertised = self._facts[]._facts[id.index]
        self._theory._frame(d, advertised.frame, budget)
        self._theory._expr(d, advertised.proposition, budget)
        var recipe = Recipe(d)
        recipe.root = recipe.add(RecipeStep.cite(id))
        return self._run(d, recipe, budget)

    def bundle_count(self) -> Int:
        """Count the caller-selected bundle records.

        Returns:
            The number of list-indexed bundles.
        """
        return len(self._bundles[])

    def bundle(self, d: Session, at: Int, mut budget: Budget) raises LibError -> LawBundle:
        """Copy one live bundle record for validation against an engine's schema.

        Args:
            d: The owning session.
            at: The zero-based bundle index.
            budget: Shared allowance for names, type arguments, and copying.

        Returns:
            An independent record. The engine still calls `dag_validate` with the schema it requires before relying
            on the bundle's law patterns.

        Raises:
            LibError: `FORMAT` for an invalid slot, `WRONG_KERNEL` for a foreign bundle or handle, `KERNEL` for a
                stale handle, or `LIMIT`.
        """
        self._check(d, budget)
        if at < 0 or at >= len(self._bundles[]):
            raise LibError(LibErrorKind.FORMAT, "Invalid query bundle index")
        ref bundle = self._bundles[][at]
        _same(bundle._state, d._state)
        bundle._theory._check(d)
        self._theory._includes(bundle._theory._theory, budget)
        _charge(budget, UInt64(bundle.schema.byte_length()) + 1)
        for slot in bundle.constants:
            _charge(budget, UInt64(slot[0].byte_length()) + 1)
            _same(slot[1]._state, d._state)
            slot[1]._check()
            self._theory._expr(d, slot[1], budget)
        for slot in bundle.laws:
            _charge(budget, UInt64(slot[0].byte_length()) + 1)
            _same(slot[1]._state, d._state)
            slot[1]._check()
            self._theory._declaration(slot[1]._decl, budget)
        for slot in bundle.acu_laws:
            _charge(budget, UInt64(slot[0].byte_length()) + 1)
            _same(slot[1]._state, d._state)
            slot[1]._check()
            self._theory._declaration(slot[1]._decl, budget)
        for slot in bundle.law_type_args:
            _charge(budget, UInt64(slot[0].byte_length() + len(slot[1])) + 1)
            for t in slot[1]:
                _same(t._state, d._state)
                self._theory._type(d, t, budget)
        return bundle.copy()


def dag_query_view[
    store_origin: Origin[mut=False], facts_origin: Origin[mut=False], bundles_origin: Origin[mut=False],
    expanders_origin: Origin[mut=False], engines_origin: Origin[mut=False],
](d: Session, ref[store_origin] store: TheoremStore, ref[facts_origin] facts: FactTable,
        ref[bundles_origin] bundles: List[LawBundle], ref[expanders_origin] expanders: ExpanderRegistry,
        ref[engines_origin] engines: EngineRegistry) -> QueryView[store_origin, facts_origin, bundles_origin, expanders_origin, engines_origin]:
    """Borrow an engine workspace over a captured theory.

    Parameters:
        store_origin: Immutable store origin.
        facts_origin: Immutable facts origin.
        bundles_origin: Immutable bundles origin.
        expanders_origin: Immutable expanders origin.
        engines_origin: Immutable engines origin.

    Args:
        d: Workspace owner.
        store: Visible theorem records.
        facts: Selected fact recipes.
        bundles: Selected law bundles.
        expanders: Authorized expansion callbacks.
        engines: Authorized recipe engines.

    Returns:
        A borrowed query; construction performs no catalog scan.
    """
    return QueryView[store_origin, facts_origin, bundles_origin, expanders_origin, engines_origin](d, store, facts, bundles, expanders, engines)


def dag_query_view[
    store_origin: Origin[mut=False], facts_origin: Origin[mut=False], bundles_origin: Origin[mut=False],
    expanders_origin: Origin[mut=False], engines_origin: Origin[mut=False],
](d: Session, theory: DagTheory, ref[store_origin] store: TheoremStore, ref[facts_origin] facts: FactTable,
        ref[bundles_origin] bundles: List[LawBundle], ref[expanders_origin] expanders: ExpanderRegistry,
        ref[engines_origin] engines: EngineRegistry) -> QueryView[store_origin, facts_origin, bundles_origin, expanders_origin, engines_origin]:
    """Borrow an engine workspace over a captured theory.

    Parameters:
        store_origin: Immutable store origin.
        facts_origin: Immutable facts origin.
        bundles_origin: Immutable bundles origin.
        expanders_origin: Immutable expanders origin.
        engines_origin: Immutable engines origin.

    Args:
        d: Workspace owner.
        theory: A fixed checked theory from this owner.
        store: Visible theorem records.
        facts: Selected fact recipes.
        bundles: Selected law bundles.
        expanders: Authorized expansion callbacks.
        engines: Authorized recipe engines.

    Returns:
        A borrowed query; construction performs no catalog scan.
    """
    return QueryView[store_origin, facts_origin, bundles_origin, expanders_origin, engines_origin](d, theory, store, facts, bundles, expanders, engines)
