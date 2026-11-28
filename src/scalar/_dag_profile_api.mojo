"""Construction and access helpers for the owning Scalar profile.

The builder accounts for session work, metadata, and sealing within the caller's finite allowance. A failed build
returns unspent work and does not expose a partial profile.
"""
from std.memory import ArcPointer
from termbank import BankError, BankErrorKind, Budget
from termbank.dag import DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_PROVEN, DagBank, DagWriter
from judgment_core import (
    Chunk, DagCheckView, Refusal, RefusalKind, Scratch, ScratchLimits, check_dag_chunk, check_theory, core_prefix,
    rows_verdict,
)
from judgment_shell import LibError, LibErrorKind, from_refusal
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Snapshot, Session as _DagSession, ImportedLayer,
)
from judgment_shell import shared_base as dag_shared_base
from judgment_shell import DeclInfo as DagDeclInfo, TermView as DagTermView, declarations as dag_declarations, view as dag_view
from ._dag_classical import _DagProfile, _abandon, _charge, _dag_build_classical, _import_constant
from ._dag_x1_axioms import _dag_build_x1
from ._dag_x2 import _dag_x2_theorems


comptime _CORE_SETUP_WORK: UInt64 = 1 << 20
"""The fixed core-reading allowance of _ws_export._open_slot; prepaid separately from its work argument."""


comptime _X1_METADATA_WORK: UInt64 = (
    # Three owned name tables: 49 records, and the one 41-entry _DagProofs copy before the eight laws.
    3 * (49 + 41) * 65
    # Three retention batches, their empty list headers and replacement visits.
    + 2 * 49 + 9
    # Five primitive-name catalogs, four syntax lists, and 15 carrier helper copies of the 17-entry syntax.
    + 5 * 17 * 65 + 4 * 17 + 15 * 17
    # _dag_table runs 11 times across carrier kinds 0--5: copy 57 bounded names, then scan at most 57 comparisons.
    + 2 * 11 * 57 * 65
    # Closed-call trace: 142 profile-name reads, 56 Scalar _Fresh candidates and four fresh-prefix copies.
    + (142 + 56 + 4) * 65
    # Five G-name and eight theorem-name entries; 64 explicit qualified/unqualified Scalar name constructions.
    + (5 + 8 + 64) * 65
    # Initial/copied profile 3+3, primitive 5, syntax 4+15, G6a 11, and short-name 2+1 collection headers.
    + 44
)
"""Metadata reservation for the fixed profile construction, including each slot and bounded name storage.

These bounds concern the internally generated classical foundation and initial recipe schedule only: no caller-supplied profile
or name enters it. Mathematical rows and traversal/list work remain paid by Session. Generated G6a name copies are
separate from proof operations; the first two conditional proofs do not copy that catalog. A recipe/catalog
change must review this schedule. Output catalog and accessor-input copies are charged separately and exactly.
"""


def _scalar_profile_level(code: UInt8) raises LibError -> UInt8:
    """Normalize a supported profile extent code.

    The complete-profile alias maps to the elementary-function profile; zero and unknown codes are refused.
    """
    if code == 9:
        return 4
    if code >= 1 and code <= 4:
        return code
    raise LibError(
        LibErrorKind.UNSUPPORTED,
        "supported Scalar profile levels are FOUNDATION through ELEMENTARY_FUNCTIONS; ALL means ELEMENTARY_FUNCTIONS",
    )


def _bank_failure(var error: BankError) -> LibError:
    if error.kind == BankErrorKind.LIMIT:
        return LibError(LibErrorKind.LIMIT, error.message)
    return LibError(LibErrorKind.KERNEL, String("building the Scalar core: ", error))


def _core_refusal(refusal: Refusal) -> LibError:
    var result = from_refusal(refusal)
    if refusal.kind == RefusalKind.LIMIT:
        result.kind = LibErrorKind.LIMIT
    return result^


def _checked_core(mut budget: Budget) raises LibError -> Snapshot:
    # The fresh bank is never observable on failure. Both checking APIs report the charged units even on LIMIT.
    _charge(budget, bare=True)
    var bank: DagBank
    var writer: ArcPointer[DagWriter]
    try:
        bank = DagBank()
        writer = ArcPointer(bank.writer())
        _ = core_prefix(writer[], budget)
    except e:
        raise _bank_failure(e^)
    var view = writer[].view()
    var top = view.top()
    var scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var theory = check_theory(view, view.theory_mark(), top, Budget(budget.remaining), scratch)
    _charge(budget, theory.steps, bare=True)
    if theory.stop:
        raise _core_refusal(theory.stop.value())
    # The fixed core's verdict submission visits at most its row range, as seal's row-accounting contract does.
    _charge(budget, top + 1, bare=True)
    try:
        _ = bank.submit(theory^.take())
    except e:
        raise _bank_failure(e^)
    var checked = bank.check_view()
    var rows = check_dag_chunk(DagCheckView(checked), Chunk(0, top), Budget(budget.remaining), scratch)
    _charge(budget, rows.steps, bare=True)
    if len(rows.refused):
        raise _core_refusal(rows.refused[0])
    if rows.stop:
        raise _core_refusal(rows.stop.value())
    if rows.passed_end != top:
        raise LibError(LibErrorKind.KERNEL, "the Scalar core was not completely checked")
    _charge(budget, UInt64(len(rows.facts) + len(rows.answers)) + top + 1, bare=True)
    try:
        _ = bank.submit(rows_verdict(checked, rows))
    except e:
        raise _bank_failure(e^)
    _charge(budget, bare=True)
    return ImportedLayer.snapshot(bank^, writer, 0, top)


def _catalog(d: _DagSession, profile: _DagProfile) raises LibError -> List[DagDeclInfo]:
    # The known generated catalog gives the query's exact slot/name bound before any output copying. The query
    # also charges the session for bytes it reads. Its prepaid allowance is unavailable to concurrent session work.
    var cost = UInt64(len(profile.order)) + 1
    for name in profile.order:
        d.spend(1)
        cost += UInt64(name.byte_length())
    d.spend(cost)
    var query = Budget(cost)
    var result: List[DagDeclInfo]
    try:
        result = dag_declarations(d, query)
    except e:
        d.add_work(query.remaining)
        raise e^
    d.add_work(query.remaining)
    d.spend(UInt64(len(profile.order)) + 1)
    if len(result) != 49 or len(result) != len(profile.order):
        raise LibError(LibErrorKind.SHAPE, "the FOUNDATION profile must contain exactly its 49 ordered declarations")
    for i in range(len(result)):
        d.spend(UInt64(result[i].name.byte_length() + profile.order[i].byte_length()))
        if result[i].name != profile.order[i]:
            raise LibError(LibErrorKind.SHAPE, "the FOUNDATION profile's declaration order differs from its role order")
    return result^


def _catalog_entry(d: _DagSession, snapshot: Snapshot, declarations: List[DagDeclInfo], name: String,
                   qualify: Bool) raises LibError -> Int:
    # The catalog index of the name, after the checked shared-prefix guard; with `qualify`, an unqualified name is
    # also tried with the `scalar.` prefix. Every comparison is charged.
    d.spend(1)
    var identity = Budget(1)
    _ = dag_shared_base(d, d, snapshot, identity)
    d.spend(UInt64(name.byte_length()) + 1)
    for i in range(len(declarations)):
        d.spend(UInt64(name.byte_length() + declarations[i].name.byte_length()) + 1)
        if declarations[i].name == name:
            return i
    if qualify and not name.startswith("scalar.") and not name.startswith("classical."):
        var qualified = String("scalar.", name)
        for i in range(len(declarations)):
            d.spend(UInt64(qualified.byte_length() + declarations[i].name.byte_length()) + 1)
            if declarations[i].name == qualified:
                return i
    raise LibError(LibErrorKind.NO_MATCH, String("the owning Scalar profile has no such declaration: ", name))


def _checked_constant(d: _DagSession, snapshot: Snapshot, declarations: List[DagDeclInfo], name: String,
                      qualify: Bool = True) raises LibError -> DagExpr:
    # A catalog constant at its generic formal type, checked against the snapshot in a live descendant.
    ref entry = declarations[_catalog_entry(d, snapshot, declarations, name, qualify)]
    if entry.kind != DECL_CONSTANT and entry.kind != DECL_DEFINITION:
        raise LibError(LibErrorKind.SHAPE, "the Scalar role is not a constant or definition")
    var tx = d.transaction()
    try:
        var expression = _import_constant(d, entry.name)
        # _import_constant's generic actuals are empty-sort type variables `reopen.<i>` (eight bytes each).
        var cost = 1 + UInt64(max(entry.params, 0)) * 9
        d.spend(cost)
        var query = Budget(cost)
        var view: DagTermView
        try:
            view = dag_view(d, expression, query)
        except e:
            d.add_work(query.remaining)
            raise e^
        d.add_work(query.remaining)
        if view.kind() != DagTermView.CONSTANT or view._constant_id() != entry.decl:
            raise LibError(LibErrorKind.SHAPE, "the Scalar name no longer identifies its captured declaration")
        d.spend(1)
        var kept = tx.commit(exprs=[expression])
        return kept.expressions()[0]
    except e:
        raise _abandon(tx, e^)


def _checked_fact(d: _DagSession, snapshot: Snapshot, declarations: List[DagDeclInfo], name: String,
                  qualify: Bool = True) raises LibError -> DagFact:
    # A catalog axiom, theorem or definition equation, with the receiving session's lifetime.
    ref entry = declarations[_catalog_entry(d, snapshot, declarations, name, qualify)]
    if entry.kind != DECL_AXIOM and entry.kind != DECL_PROVEN and entry.kind != DECL_DEFINITION:
        raise LibError(LibErrorKind.SHAPE, "the Scalar role has no fact")
    var tx = d.transaction()
    try:
        var fact = d.snapshot_fact(entry.name)
        if fact.declaration() != entry.decl:
            raise LibError(LibErrorKind.SHAPE, "the Scalar fact name no longer identifies its captured declaration")
        d.spend(1)
        var kept = tx.commit(facts=[fact])
        return kept.facts()[0]
    except e:
        raise _abandon(tx, e^)


def _escrow(snapshot: Snapshot, mut budget: Budget) raises LibError -> _DagSession:
    # A session over the snapshot holding the caller's whole remaining allowance, after the fixed core setup; the
    # builder returns what it leaves with `budget.remaining = d.work_remaining()`, also on failure.
    _charge(budget, _CORE_SETUP_WORK, bare=True)
    var d = _DagSession.open(snapshot, work=budget.remaining)
    budget.remaining = 0
    return d^


@fieldwise_init
struct _DagScalarProfile(Movable):
    """An owning checked Snapshot and inert catalog; no handle from the closed construction session is retained.

    Accessors take exact qualified declaration names. Catalog indices are comparisons only, meaningful after the
    checked shared-prefix guard; they never manufacture a handle. Returned handles belong to the receiving session.
    """
    var snapshot: Snapshot
    var _declarations: List[DagDeclInfo]

    def constant(self, d: _DagSession, name: String) raises LibError -> DagExpr:
        """A profile constant at its generic formal type, checked against this Snapshot in a live descendant."""
        return _checked_constant(d, self.snapshot, self._declarations, name, qualify=False)

    def fact(self, d: _DagSession, name: String) raises LibError -> DagFact:
        """A checked profile axiom, theorem or definition equation, with the receiving session's lifetime."""
        return _checked_fact(d, self.snapshot, self._declarations, name, qualify=False)


def _build_owned_x1(d: _DagSession) raises LibError -> _DagScalarProfile:
    var profile = _dag_build_classical(d)
    profile = _dag_build_x1(d, profile^)
    profile = _dag_x2_theorems(d, profile^)
    var catalog = _catalog(d, profile)
    # Nothing fallible or size-dependent follows publication: move the already checked metadata into the result.
    var sealed = d.seal()
    return _DagScalarProfile(sealed^, catalog^)


def _dag_build_scalar_x1(mut budget: Budget) raises LibError -> _DagScalarProfile:
    """Build and seal the foundational profile and its eight initial laws, owning rows until success.

The caller funds the core's construction/checks, the fixed session core setup, fixed foundation metadata, every session
    operation and seal, and output metadata. Remaining work is escrowed, never simultaneously spent in two ledgers.
    A failure returns only unspent session work; no partially constructed profile or live builder handle escapes.
    """
    var core = _checked_core(budget)
    _charge(budget, _CORE_SETUP_WORK, bare=True)
    # Fixed X1-only metadata admission is defined alongside the closed recipe schedule; no external profile enters.
    _charge(budget, _X1_METADATA_WORK, bare=True)
    var d = _DagSession.open(core, work=budget.remaining)
    budget.remaining = 0
    try:
        return _build_owned_x1(d)
    finally:
        budget.remaining = d.work_remaining()
