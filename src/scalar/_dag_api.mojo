"""The owning public Scalar API over `DagSession` and `Snapshot`.

Every profile, polynomial theory, library, and model owns its checked `Snapshot` and an inert declaration/role
catalog without retaining handles from closed construction sessions. All session operations take a live `DagSession`
and `ScalarProfile` and return checked `DagExpr`, `DagFact`, `DagStep`, or value types, with no raw storage type in
any public signature.
"""
from std.collections import Dict
from std.memory import Pointer
from apn_mojo import Rational
from fp.adt import Cases, Choice, Data, Value
from fp.matching import `match` as _match
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_PROVEN

from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Declaration as DagDeclaration, Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Snapshot, Session as DagSession,
)
from judgment_shell import shared_base as dag_shared_base
from judgment_shell import DeclInfo as DagDeclInfo, TermView as DagTermView, declarations as dag_declarations, view as dag_view
from ._dag_analysis_proofs import _dag_admit_analysis_proofs
from ._dag_bridge_proofs import _dag_admit_bridge_proofs
from ._dag_class_split import ClassCase, _dag_class_split
from ._dag_classical import _DagProfile, _abandon, _dag_build_classical, _import_constant
from ._dag_elementary import _elementary_definitions_into
from ._dag_elementary_axes import _axis_names
from ._dag_elementary_endpoints import _endpoint_names
from ._dag_elementary_quadrants import _dag_axes_proof, _quadrant_names
from ._dag_guards import _dag_to_guard
from ._dag_library import _dag_build_library
from ._dag_library_result import _DagLibraryResult, _dag_library_result, _library_group
from ._dag_literal_facts import _literal_facts
from ._dag_model_carrier import _carrier
from ._dag_model_classes import _dag_admit_model_classes
from ._dag_model_definitions import _model_definitions_into
from ._dag_model_proofs import _dag_admit_model_proofs
from ._dag_natives import _DagNatives
from ._dag_numeric_api import ExactPoint, FilterVerdict, _dag_decide_at, _dag_evaluate_at, _dag_refute_at
from ._dag_poly import _dag_build_poly
from ._dag_poly_reify import _dag_identity, _dag_reify
from ._dag_profile_api import _checked_constant, _checked_core, _checked_fact, _scalar_profile_level, _escrow
from ._dag_proofs import _DagProofs
from ._dag_transfer import _dag_transfer
from ._dag_x1_axioms import _dag_build_x1
from ._dag_x2 import _dag_build_x2, _dag_x2_theorems
from ._dag_x3 import _dag_build_x3
from ._dag_x4_recipes import _dag_x4_proof, _x4_names
from ._filter_core import FilterConfig
from ._numeric_types import ExactValue, GuardDecision, NumericValue


@fieldwise_init
struct ProfileLevel(Equatable, ImplicitlyCopyable):
    """The requested extent of a Scalar profile built by `build_scalar`."""

    var code: UInt8
    """The profile extent code; use the named constants when calling the builder."""
    comptime FOUNDATION = Self(1)
    """The carrier, foundational axioms, and carrier case proofs."""
    comptime EXACT_ARITHMETIC = Self(2)
    """Associativity, commutativity, and unit laws; exact rational literals and domain theorems."""
    comptime POWERS_AND_ROOTS = Self(3)
    """Power and root definitions with their algebraic and transfer lemmas."""
    comptime ELEMENTARY_FUNCTIONS = Self(4)
    """Elementary functions."""
    comptime POLYNOMIALS = Self(5)
    """The polynomial theory, constructed separately with `build_scalar_poly`."""
    comptime LIBRARY = Self(6)
    """The lemma library and bundles, constructed separately with `build_library`."""
    comptime NUMERIC = Self(7)
    """Numeric semantics and the filter, supplied by the numeric API."""
    comptime HOL_MODEL = Self(8)
    """HOL models and bridges over an imported library, constructed by the model APIs."""
    comptime ALL = Self(9)
    """The complete axiomatic profile, including elementary function definitions."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two profile extent tags.

        Args:
            other: ProfileLevel to compare with.

        Returns:
            True when both carry the same extent code.
        """
        return self.code == other.code


@fieldwise_init
struct ScalarRelation(Equatable, ImplicitlyCopyable):
    """Allowed comparisons for real and imaginary coordinates."""

    var code: UInt8
    """The comparison tag: LT, LE, or EQ."""
    comptime LT = Self(0)
    """Strict comparison."""
    comptime LE = Self(1)
    """Nonstrict comparison."""
    comptime EQ = Self(2)
    """Equality."""

    def __eq__(self, other: Self) -> Bool:
        """Compare relation tags.

        Args:
            other: Relation to compare with.

        Returns:
            True when both tags agree.
        """
        return self.code == other.code


struct ScalarAtom(Copyable):
    """A scalar guard atom over checked session expressions."""

    var kind: UInt8
    """One of the named atom tags."""
    var operands: List[DagExpr]
    """One Scalar expression, or two for comparisons and coordinate bounds."""
    var relation: ScalarRelation
    """Comparison used only for RE and IM."""
    var function: Optional[String]
    """Profile function short name (e.g. `log`, `arcsin`), required only for OFFCUT."""
    comptime FINITE = UInt8(0)
    """Finiteness of the operand."""
    comptime NONZERO = UInt8(1)
    """The operand differs from zero."""
    comptime REAL = UInt8(2)
    """The operand is a finite real."""
    comptime INTEGER = UInt8(3)
    """The operand is an integer."""
    comptime LT = UInt8(4)
    """Strict order on two operands."""
    comptime LE = UInt8(5)
    """Nonstrict order on two operands."""
    comptime RE = UInt8(6)
    """Compare the real coordinate with a rational or rational multiple of pi."""
    comptime IM = UInt8(7)
    """Compare the imaginary coordinate with a rational or rational multiple of pi."""
    comptime OFFCUT = UInt8(8)
    """The operand is outside the function's F-1 branch cut."""
    comptime UNWOUND = UInt8(9)
    """The imaginary coordinate lies in (-pi, pi]."""

    def __init__(out self, kind: UInt8, var operands: List[DagExpr],
                 relation: ScalarRelation = ScalarRelation.EQ,
                 function: Optional[String] = None):
        """Construct a scalar guard atom over session expressions.

        Args:
            kind: One of the named atom tags.
            operands: Checked Scalar expressions of one session.
            relation: Comparison tag for coordinate atoms.
            function: Function short name for an off-cut atom.
        """
        self.kind = kind
        self.operands = operands^
        self.relation = relation
        self.function = function


def is_generic(atom: ScalarAtom) -> Bool:
    """Classify the two generic atom forms of Definition X-6.

    Args:
        atom: The atom to classify.

    Returns:
        True exactly for `FINITE` and `NONZERO`.
    """
    return atom.kind == ScalarAtom.FINITE or atom.kind == ScalarAtom.NONZERO


@fieldwise_init
struct _TransferProved(Copyable):
    var guard: List[DagExpr]
    var step: DagStep


@fieldwise_init
struct _TransferNotEqual(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _TransferUnsupported(ImplicitlyCopyable):
    pass


struct _TransferOutcomeForm(Data):
    comptime Layer[R: Value] = Cases[_TransferProved, _TransferNotEqual, _TransferUnsupported]


comptime _TransferOutcome = Choice[_TransferOutcomeForm]


struct TransferResult(Movable):
    """Outcome of checking rational-function equality under its generic guard."""

    var _outcome: _TransferOutcome
    comptime PROVED = UInt8(0)
    """The result carries its exact generic guard propositions and checked implication step."""
    comptime NOT_EQUAL = UInt8(1)
    """The two supported expressions represent different rational functions."""
    comptime UNSUPPORTED = UInt8(2)
    """An expression is outside Definition X-5 or has a zero denominator polynomial."""

    def __init__(out self, var outcome: _TransferOutcome):
        """Internal constructor from a decoded transfer outcome.

        Args:
            outcome: Closed transfer outcome variant.
        """
        self._outcome = outcome^

    def kind(self) -> UInt8:
        """Read the outcome tag.

        Returns:
            `PROVED`, `NOT_EQUAL`, or `UNSUPPORTED`.
        """
        return _match(
            self._outcome,
            lambda (p: _TransferProved) -> UInt8: Self.PROVED,
            lambda (n: _TransferNotEqual) -> UInt8: Self.NOT_EQUAL,
            lambda (u: _TransferUnsupported) -> UInt8: Self.UNSUPPORTED,
        )

    def guard(self) raises LibError -> List[DagExpr]:
        """Read the generic guard propositions of a proved result.

        Returns:
            Guard propositions in deterministic order.

        Raises:
            LibError: `SHAPE` unless the result is `PROVED`.
        """
        return _match(
            self._outcome,
            lambda (p: _TransferProved) raises LibError -> List[DagExpr]: p.guard.copy(),
            lambda (n: _TransferNotEqual) raises LibError -> List[DagExpr]: _no_guard(),
            lambda (u: _TransferUnsupported) raises LibError -> List[DagExpr]: _no_guard(),
        )

    def step(self) raises LibError -> DagStep:
        """Read the checked step proving `guard → lhs = rhs`.

        Returns:
            The checked implication step.

        Raises:
            LibError: `SHAPE` unless the result is `PROVED`.
        """
        return _match(
            self._outcome,
            lambda (p: _TransferProved) raises LibError -> DagStep: p.step,
            lambda (n: _TransferNotEqual) raises LibError -> DagStep: _no_step(),
            lambda (u: _TransferUnsupported) raises LibError -> DagStep: _no_step(),
        )


def _no_guard() raises LibError -> List[DagExpr]:
    raise LibError(LibErrorKind.SHAPE, "transfer result has no guard")


def _no_step() raises LibError -> DagStep:
    raise LibError(LibErrorKind.SHAPE, "transfer result has no proof step")


@fieldwise_init
struct Reified(Movable):
    """Formal polynomial reification result over a session."""

    var polynomial: DagExpr
    """Canonical formal polynomial literal."""
    var environment: DagExpr
    """Shared atom environment term."""
    var atoms: List[DagExpr]
    """Distinct opaque atoms in first-occurrence order."""
    var step: DagStep
    """Checked step proving `finite atoms → expr = peval(polynomial, environment)`."""


@fieldwise_init
struct _ExprRoleKind(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _TypeRoleKind(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _FactRoleKind(ImplicitlyCopyable):
    pass


struct _RoleKindForm(Data):
    comptime Layer[R: Value] = Cases[_ExprRoleKind, _TypeRoleKind, _FactRoleKind]


comptime _RoleKind = Choice[_RoleKindForm]


@fieldwise_init
struct _RoleEntry(Copyable, Movable):
    var role: String
    var name: String
    var kind: _RoleKind


def _capture_template(profile: _DagProfile) -> List[_RoleEntry]:
    var role_of = List[String](capacity=len(profile.entries))
    for _ in range(len(profile.entries)):
        role_of.append(String())
    for item in profile.roles.items():
        role_of[item.value] = item.key
    var out = List[_RoleEntry](capacity=len(profile.entries))
    for i in range(len(profile.entries)):
        ref entry = profile.entries[i]
        var kind = (
            _RoleKind(_FactRoleKind())
            if entry.fact
            else (_RoleKind(_TypeRoleKind()) if entry.type_ else _RoleKind(_ExprRoleKind()))
        )
        out.append(_RoleEntry(role_of[i].copy(), entry.name.copy(), kind))
    return out^


@fieldwise_init
struct _ReopenCtx[do: ImmOrigin, ro: MutOrigin, bo: MutOrigin, eo: ImmOrigin](ImplicitlyCopyable):
    var d: Pointer[DagSession, Self.do]
    var result: Pointer[_DagProfile, Self.ro]
    var budget: Pointer[Budget, Self.bo]
    var entry: Pointer[_RoleEntry, Self.eo]


def _reopen_expr[do: ImmOrigin, ro: MutOrigin, bo: MutOrigin, eo: ImmOrigin](
    k: _ExprRoleKind, ctx: _ReopenCtx[do, ro, bo, eo]
) raises LibError -> NoneType:
    var constant = _import_constant(ctx.d[], ctx.entry[].name)
    _ = dag_view(ctx.d[], constant, ctx.budget[])
    ctx.result[].record(ctx.entry[].role, ctx.entry[].name, constant)
    return None


def _reopen_type[do: ImmOrigin, ro: MutOrigin, bo: MutOrigin, eo: ImmOrigin](
    k: _TypeRoleKind, ctx: _ReopenCtx[do, ro, bo, eo]
) raises LibError -> NoneType:
    var kind = ctx.d[].import_type(ctx.entry[].name)
    ctx.result[].record(ctx.entry[].role, ctx.entry[].name, kind)
    return None


def _reopen_fact[do: ImmOrigin, ro: MutOrigin, bo: MutOrigin, eo: ImmOrigin](
    k: _FactRoleKind, ctx: _ReopenCtx[do, ro, bo, eo]
) raises LibError -> NoneType:
    var fact = ctx.d[].snapshot_fact(ctx.entry[].name)
    ctx.result[].record(ctx.entry[].role, ctx.entry[].name, fact)
    return None


def _reopen_template(d: DagSession, template: List[_RoleEntry]) raises LibError -> _DagProfile:
    var tx = d.transaction()
    try:
        var result = _DagProfile()
        var budget = Budget(UInt64.MAX)
        for i in range(len(template)):
            ref entry = template[i]
            var ctx = _ReopenCtx(Pointer(to=d), Pointer(to=result), Pointer(to=budget), Pointer(to=entry))
            _ = _match(
                entry.kind,
                _reopen_expr[origin_of(d), origin_of(result), origin_of(budget), origin_of(entry)],
                _reopen_type[origin_of(d), origin_of(result), origin_of(budget), origin_of(entry)],
                _reopen_fact[origin_of(d), origin_of(result), origin_of(budget), origin_of(entry)],
                context=ctx,
            )
        result.commit(tx, 0)
        return result^
    except e:
        raise _abandon(tx, e^)


def _snapshot_catalog(d: DagSession) raises LibError -> List[DagDeclInfo]:
    var before = d.work_remaining()
    var query = Budget(before)
    var result: List[DagDeclInfo]
    try:
        result = dag_declarations(d, query)
    except e:
        var query_spent = before - query.remaining
        var d_spent = before - d.work_remaining()
        var extra = query_spent - d_spent if query_spent > d_spent else UInt64(0)
        var rem = d.work_remaining()
        var bill = extra if extra < rem else rem
        if bill > 0:
            try:
                d.spend(bill)
            except:
                pass
        raise e^
    var query_spent = before - query.remaining
    var d_spent = before - d.work_remaining()
    var extra = query_spent - d_spent if query_spent > d_spent else UInt64(0)
    if extra > 0:
        d.spend(extra)
    return result^


@fieldwise_init
struct ScalarProfile(Movable):
    """Owning Scalar profile holding a sealed `Snapshot` and inert declaration catalog."""

    var snapshot: Snapshot
    """Sealed checked snapshot of the requested Scalar profile."""
    var level: ProfileLevel
    """Completed profile extent, from the carrier foundation through elementary functions."""
    var _declarations: List[DagDeclInfo]
    var _template: List[_RoleEntry]
    var _definitions: List[String]
    var _theorems: List[String]
    var _has_literal_kind: Bool

    def constant(self, session: DagSession, name: String) raises LibError -> DagExpr:
        """Read a profile constant or definition in a live session descended from this profile.

        Args:
            session: Live session opened over this profile's snapshot.
            name: Short role name (e.g. `plus`) or qualified declaration name (`scalar.plus`).

        Returns:
            Checked constant expression owned by `session`.

        Raises:
            LibError: On unrelated session, missing/non-constant name, or exhaustion.
        """
        return _checked_constant(session, self.snapshot, self._declarations, name)

    def fact(self, session: DagSession, name: String) raises LibError -> DagFact:
        """Read a profile axiom, theorem, or definition equation in a live session.

        Args:
            session: Live session opened over this profile's snapshot.
            name: Short role name (e.g. `G1`, `ite_true`) or qualified name (`scalar.G1`).

        Returns:
            Checked fact owned by `session`.

        Raises:
            LibError: On unrelated session, missing/non-fact name, or exhaustion.
        """
        return _checked_fact(session, self.snapshot, self._declarations, name)

    def scalar_type(self, session: DagSession) raises LibError -> DagType:
        """Read the `scalar.Scalar` carrier type in a live session.

        Args:
            session: Live session opened over this profile's snapshot.

        Returns:
            The `Scalar` type handle.

        Raises:
            LibError: On unrelated session or exhaustion.
        """
        var identity = Budget(1)
        _ = dag_shared_base(session, session, self.snapshot, identity)
        return session.import_type("scalar.Scalar")

    def literal_kind(self, session: DagSession) raises LibError -> DagDeclaration:
        """Read the exact rational literal kind in a live session.

        Args:
            session: Live session opened over this profile's snapshot.

        Returns:
            The `scalar.rationals` literal-kind declaration handle.

        Raises:
            LibError: `NO_MATCH` if this profile has no rational literal kind, or session errors.
        """
        if not self._has_literal_kind:
            raise LibError(LibErrorKind.NO_MATCH, "the FOUNDATION profile has no rational literal kind")
        var identity = Budget(1)
        _ = dag_shared_base(session, session, self.snapshot, identity)
        return session.literal_kind_named("scalar.rationals")

    def definitions(self) -> List[String]:
        """Conservative Scalar definition names in declaration order.

        Returns:
            Unqualified definition names.
        """
        return self._definitions.copy()

    def theorems(self) -> List[String]:
        """Proven Scalar theorem names in declaration order.

        Returns:
            Unqualified theorem names.
        """
        return self._theorems.copy()

    def has_literal_kind(self) -> Bool:
        """Report whether this profile includes the exact rational literal kind.

        Returns:
            True when this profile contains the rational literal kind.
        """
        return self._has_literal_kind

    def sealed_snapshot(self) -> Snapshot:
        """Return a copy of this profile's sealed checked `Snapshot`.

        Returns:
            The sealed snapshot for opening sessions or publishing to a library.
        """
        return self.snapshot.copy()

    def _proofs(self, session: DagSession, tag: String) raises LibError -> _DagProofs:
        var identity = Budget(1)
        _ = dag_shared_base(session, session, self.snapshot, identity)
        var reopened = _reopen_template(session, self._template)
        return _DagProofs(session, reopened, tag)


def _dag_build_x4_into(d: DagSession, mut profile: _DagProfile) raises LibError:
    var since = len(profile.entries)
    var tx = d.transaction()
    var sub_start = UInt64(0)
    var sub = Budget(0)
    try:
        var p_def = _DagProofs(d, profile, "scalar.x4.defs")
        _elementary_definitions_into(d, p_def, profile)
        var x4_names = _x4_names()
        var p_x4 = _DagProofs(d, profile, "scalar.x4.ident")
        sub_start = d.work_remaining()
        sub = Budget(sub_start)
        for i in range(len(x4_names)):
            var name = String("scalar.", x4_names[i])
            var step = _dag_x4_proof(d, p_x4, i, sub)
            profile.record(x4_names[i], name, d.prove_step(name, step))
        var axis_names = _axis_names()
        var quad_names = _quadrant_names()
        var end_names = _endpoint_names()
        var all_axes = List[String](capacity=len(axis_names) + len(quad_names) + len(end_names))
        all_axes.extend(axis_names.copy())
        all_axes.extend(quad_names.copy())
        all_axes.extend(end_names.copy())
        var p_axes = _DagProofs(d, profile, "scalar.x4.axes")
        for i in range(len(all_axes)):
            var name = String("scalar.", all_axes[i])
            var step = _dag_axes_proof(d, p_axes, i, sub)
            profile.record(all_axes[i], name, d.prove_step(name, step))
        var sub_spent = sub_start - sub.remaining
        if sub_spent > 0:
            d.spend(sub_spent)
            sub_start = sub.remaining
        profile.commit(tx, since)
    except e:
        var unbilled = sub_start - sub.remaining
        var rem = d.work_remaining()
        var bill = unbilled if unbilled < rem else rem
        if bill > 0:
            try:
                d.spend(bill)
            except:
                pass
        raise _abandon(tx, e^)


def _build_profile_in(d: DagSession, level_code: UInt8) raises LibError -> ScalarProfile:
    var profile = _dag_build_classical(d)
    profile = _dag_build_x1(d, profile^)
    if level_code == 1:
        profile = _dag_x2_theorems(d, profile^)
    else:
        profile = _dag_build_x2(d, profile^, with_kind=(level_code == 2))
    if level_code >= 3:
        profile = _dag_build_x3(d, profile^, with_sqrt_sq=True)
    if level_code >= 4:
        _dag_build_x4_into(d, profile)
    var catalog = _snapshot_catalog(d)
    var template = _capture_template(profile)
    var defs = List[String]()
    var thms = List[String]()
    for entry in catalog:
        if entry.name.startswith("scalar."):
            var short = String(entry.name[byte=7:])
            if entry.kind == DECL_DEFINITION:
                defs.append(short^)
            elif entry.kind == DECL_PROVEN:
                thms.append(short^)
    var sealed = d.seal()
    return ScalarProfile(sealed^, ProfileLevel(level_code), catalog^, template^, defs^, thms^, level_code >= 2)


def build_scalar(mut budget: Budget, upto: ProfileLevel = ProfileLevel.ALL) raises LibError -> ScalarProfile:
    """Build and seal a Scalar profile through the requested extent.

    Args:
        budget: Finite construction allowance funding core, session work, and sealing.
        upto: Target extent, from the carrier foundation through the elementary functions.

    Returns:
        An owning `ScalarProfile` holding a sealed checked `Snapshot`.

    Raises:
        LibError: `UNSUPPORTED` for unsupported extent codes, `LIMIT` on exhaustion, or kernel errors.
    """
    var level_code = _scalar_profile_level(upto.code)
    var core = _checked_core(budget)
    var d = _escrow(core, budget)
    try:
        return _build_profile_in(d, level_code)
    finally:
        budget.remaining = d.work_remaining()


def session(profile: ScalarProfile, symbols: List[String] = List[String](),
                       work: UInt64 = 100000000) raises LibError -> DagSession:
    """Open a Scalar session declaring finite session symbols and nominating their default context frame.

    The returned session's `base()` frame carries `scalar.finite(sym)` for each declared symbol in order.

    Args:
        profile: Owning Scalar profile.
        symbols: Fresh symbol names of type `scalar.Scalar` to declare with default finiteness hypotheses.
        work: Initial work allowance for the session.

    Returns:
        A live `DagSession` whose `base()` is the finite-hypothesis default frame.

    Raises:
        LibError: On duplicate/invalid symbol names or exhaustion.
    """
    var s = DagSession.open(profile.snapshot, work=work)
    if len(symbols) == 0:
        return s^
    var scalar_ty = profile.scalar_type(s)
    var finite = profile.constant(s, "finite")
    var created = List[DagExpr](capacity=len(symbols))
    for name in symbols:
        created.append(s.symbol(name, scalar_ty))
    var frame = s.root()
    for sym in created:
        frame = s.assume(frame, finite(sym))
    s.select_default_frame(frame)
    return s^


def default_context(session: DagSession) raises LibError -> DagFrame:
    """Read a Scalar session's default context frame (`session.base()`).

    Args:
        session: Live Scalar session opened via `session`.

    Returns:
        The session's default base frame.

    Raises:
        LibError: On closed session or exhaustion.
    """
    return session.base()


@fieldwise_init
struct PolyTheory(Movable):
    """Owning formal polynomial theory extending a Scalar profile."""

    var snapshot: Snapshot
    """Sealed checked snapshot containing the profile and polynomial extension."""
    var _declarations: List[DagDeclInfo]
    var _template: List[_RoleEntry]

    def constant(self, session: DagSession, name: String) raises LibError -> DagExpr:
        """Read a polynomial or profile constant in a live session descended from this theory.

        Args:
            session: Live session opened over this theory's snapshot.
            name: Qualified or `scalar.`-short name.

        Returns:
            Checked constant expression owned by `session`.

        Raises:
            LibError: On unrelated session, missing name, or exhaustion.
        """
        return _checked_constant(session, self.snapshot, self._declarations, name)

    def fact(self, session: DagSession, name: String) raises LibError -> DagFact:
        """Read a polynomial or profile fact in a live session descended from this theory.

        Args:
            session: Live session opened over this theory's snapshot.
            name: Qualified or `scalar.`-short name.

        Returns:
            Checked fact owned by `session`.

        Raises:
            LibError: On unrelated session, missing name, or exhaustion.
        """
        return _checked_fact(session, self.snapshot, self._declarations, name)

    def sealed_snapshot(self) -> Snapshot:
        """Return a copy of this polynomial theory's sealed checked `Snapshot`.

        Returns:
            The sealed snapshot containing the profile and polynomial extension.
        """
        return self.snapshot.copy()

    def literal_kind(self, session: DagSession) raises LibError -> DagDeclaration:
        """Read the formal polynomial literal kind in a live session descended from this theory.

        Args:
            session: Live session opened over this theory's snapshot.

        Returns:
            The `scalar.poly.polynomials` literal-kind declaration handle.

        Raises:
            LibError: On unrelated session, missing literal kind, or exhaustion.
        """
        var identity = Budget(1)
        _ = dag_shared_base(session, session, self.snapshot, identity)
        return session.literal_kind_named("scalar.poly.polynomials")

    def theorems(self) -> List[String]:
        """Proven profile theorem names in declaration order.

        Formal polynomial extension laws are declared as profile axioms; call `PolyTheory.polynomial_laws` to list them.

        Returns:
            Short names accepted by `PolyTheory.fact` (`scalar.` prefix stripped).
        """
        var out = List[String]()
        for entry in self._declarations:
            if entry.kind == DECL_PROVEN and entry.name.startswith("scalar."):
                out.append(String(entry.name[byte=7:]))
        return out^

    def polynomial_laws(self) -> List[String]:
        """Formal polynomial extension law names in declaration order.

        Returns:
            Short names accepted by `PolyTheory.fact` (`scalar.` prefix stripped, e.g. `poly.padd_comm`).
        """
        var out = List[String]()
        for entry in self._declarations:
            if entry.kind == DECL_AXIOM and entry.name.startswith("scalar.poly."):
                out.append(String(entry.name[byte=7:]))
        return out^

    def _proofs(self, session: DagSession, tag: String) raises LibError -> _DagProofs:
        var identity = Budget(1)
        _ = dag_shared_base(session, session, self.snapshot, identity)
        var reopened = _reopen_template(session, self._template)
        return _DagProofs(session, reopened, tag)


def build_scalar_poly(profile: ScalarProfile, mut budget: Budget) raises LibError -> PolyTheory:
    """Build and seal the formal polynomial theory over a Scalar profile.

    Args:
        profile: Owning Scalar profile with exact rational literals.
        budget: Finite construction allowance.

    Returns:
        An owning `PolyTheory` holding a sealed checked `Snapshot`.

    Raises:
        LibError: On missing prerequisites, exhaustion, or kernel error.
    """
    var d = _escrow(profile.snapshot, budget)
    try:
        var live = _reopen_template(d, profile._template)
        var built = _dag_build_poly(d, live^)
        var catalog = _snapshot_catalog(d)
        var template = _capture_template(built)
        var sealed = d.seal()
        return PolyTheory(sealed^, catalog^, template^)
    finally:
        budget.remaining = d.work_remaining()


comptime LibraryIndex = _DagLibraryResult
"""Live-session indexed theorem store, groups, and validated law bundles."""


@fieldwise_init
struct ScalarLibrary(Movable):
    """Owning Scalar theorem library holding a sealed `Snapshot` and inert catalog."""

    var snapshot: Snapshot
    """Sealed checked snapshot containing the profile, optional polynomial extension, and theorem library."""
    var _declarations: List[DagDeclInfo]
    var _template: List[_RoleEntry]
    var has_poly: Bool
    """Whether polynomial theorems are included."""

    def constant(self, session: DagSession, name: String) raises LibError -> DagExpr:
        """Read a constant in a live session descended from this library.

        Args:
            session: Live session opened over this library's snapshot.
            name: Qualified or short name.

        Returns:
            Checked constant expression.

        Raises:
            LibError: On unrelated session, missing name, or exhaustion.
        """
        return _checked_constant(session, self.snapshot, self._declarations, name)

    def fact(self, session: DagSession, name: String) raises LibError -> DagFact:
        """Read a library or profile fact in a live session descended from this library.

        Args:
            session: Live session opened over this library's snapshot.
            name: Qualified or short name.

        Returns:
            Checked fact.

        Raises:
            LibError: On unrelated session, missing name, or exhaustion.
        """
        return _checked_fact(session, self.snapshot, self._declarations, name)

    def sealed_snapshot(self) -> Snapshot:
        """Return a copy of this library's sealed checked `Snapshot`.

        Returns:
            The sealed snapshot containing the profile, optional polynomial extension, and theorem library.
        """
        return self.snapshot.copy()

    def has_polynomials(self) -> Bool:
        """Report whether this library includes the formal polynomial extension.

        Returns:
            True when polynomial theorems are included.
        """
        return self.has_poly

    def theorems(self) -> List[String]:
        """Proven Scalar library and profile theorem names in declaration order.

        Returns:
            Short names accepted by `ScalarLibrary.fact` (`scalar.` prefix stripped).
        """
        var out = List[String]()
        for entry in self._declarations:
            if entry.kind == DECL_PROVEN and entry.name.startswith("scalar."):
                out.append(String(entry.name[byte=7:]))
        return out^

    def groups(self) -> List[String]:
        """Return the canonical Scalar library theorem group names.

        Returns:
            Ordered list of group names accepted by `ScalarLibrary.group_theorems`.
        """
        var out = List[String](capacity=9)
        for name in ["arithmetic", "order", "domains", "infinity", "powers", "exp-log", "trig",
                     "law-adapters", "polynomials"]:
            out.append(String(name))
        return out^

    def group_theorems(self, group: String) raises LibError -> List[String]:
        """Return the proven theorem names belonging to `group`, in declaration order.

        Args:
            group: One of the group names returned by `ScalarLibrary.groups`.

        Returns:
            Short names accepted by `ScalarLibrary.fact` (`scalar.` prefix stripped).

        Raises:
            LibError: `NO_MATCH` for an unknown group name.
        """
        var target = -1
        var names: List[StaticString] = [
            "arithmetic", "order", "domains", "infinity", "powers", "exp-log", "trig",
            "law-adapters", "polynomials",
        ]
        for i in range(len(names)):
            if group == String(names[i]):
                target = i
                break
        if target < 0:
            raise LibError(LibErrorKind.NO_MATCH, String("unknown Scalar library group: ", group))
        var out = List[String]()
        for entry in self._declarations:
            if entry.kind != DECL_PROVEN or not entry.name.startswith("scalar."):
                continue
            var short = String(entry.name[byte=7:])
            var idx: Int
            if short.startswith("poly."):
                idx = _library_group(String(short[byte=5:]))
            elif short.startswith("library."):
                idx = _library_group(String(short[byte=8:]))
            else:
                idx = _library_group(short)
            if idx == target:
                out.append(short^)
        return out^

    def index(self, session: DagSession, mut budget: Budget) raises LibError -> LibraryIndex:
        """Build the discrimination index and validated law bundles inside a live session.

        Args:
            session: Live session opened over this library's snapshot (with no open transaction).
            budget: Allowance for indexing and bundle validation.

        Returns:
            Live `LibraryIndex` with `store`, `by_name`, `groups`, and `bundles`.

        Raises:
            LibError: On unrelated session, open transaction, or exhaustion.
        """
        var identity = Budget(1)
        _ = dag_shared_base(session, session, self.snapshot, identity)
        var reopened = _reopen_template(session, self._template)
        return _dag_library_result(session, reopened, budget)


def build_library(profile: ScalarProfile, mut budget: Budget,
                      poly: Optional[PolyTheory] = None) raises LibError -> ScalarLibrary:
    """Build and seal the Scalar theorem library over a complete profile.

    Args:
        profile: Owning Scalar profile including elementary function definitions.
        budget: Finite construction allowance.
        poly: Optional owning polynomial extension of `profile`.

    Returns:
        An owning `ScalarLibrary` holding a sealed checked `Snapshot`.

    Raises:
        LibError: `UNSUPPORTED` without elementary function definitions, `LIMIT` on exhaustion, or kernel error.
    """
    if profile.level.code < 4:
        raise LibError(LibErrorKind.UNSUPPORTED, "the library requires the ELEMENTARY_FUNCTIONS profile")
    var d = _escrow(poly.value().snapshot, budget) if poly else _escrow(profile.snapshot, budget)
    var has_poly = Bool(poly)
    var start_work = d.work_remaining()
    var helper_budget = Budget(start_work)
    try:
        var live: _DagProfile
        if poly:
            var check = Budget(1)
            _ = dag_shared_base(d, d, profile.snapshot, check)
            live = _reopen_template(d, poly.value()._template)
        else:
            live = _reopen_template(d, profile._template)
        var built = _dag_build_library(d, live^, helper_budget)
        var helper_spent = start_work - helper_budget.remaining
        if helper_spent > 0:
            d.spend(helper_spent)
            start_work = helper_budget.remaining
        var catalog = _snapshot_catalog(d)
        var template = _capture_template(built)
        var sealed = d.seal()
        return ScalarLibrary(sealed^, catalog^, template^, has_poly)
    finally:
        var unbilled = start_work - helper_budget.remaining
        var rem = d.work_remaining()
        budget.remaining = rem - unbilled if rem > unbilled else UInt64(0)


@fieldwise_init
struct ModelTheory(Movable):
    """Owning conservative HOL model holding a sealed `Snapshot` and inert catalog."""

    var snapshot: Snapshot
    """Sealed checked snapshot extending the native HOL library with the conservative Scalar model."""
    var _declarations: List[DagDeclInfo]
    var _template: List[_RoleEntry]
    var _natives: _DagNatives
    var _operations: List[String]

    def constant(self, session: DagSession, name: String) raises LibError -> DagExpr:
        """Read a model operation or constructor constant in a live session.

        Args:
            session: Live session opened over this model's snapshot.
            name: Short operation name (e.g. `plus`) or qualified name.

        Returns:
            Checked constant expression.

        Raises:
            LibError: On unrelated session, missing name, or exhaustion.
        """
        return _checked_constant(session, self.snapshot, self._declarations, name)

    def fact(self, session: DagSession, name: String) raises LibError -> DagFact:
        """Read a proved model theorem or definition equation in a live session.

        Args:
            session: Live session opened over this model's snapshot.
            name: Qualified or short name.

        Returns:
            Checked fact.

        Raises:
            LibError: On unrelated session, missing name, or exhaustion.
        """
        return _checked_fact(session, self.snapshot, self._declarations, name)

    def operations(self) -> List[String]:
        """All 71 conservative model operation short names in profile declaration order.

        Returns:
            Ordered operation names.
        """
        return self._operations.copy()

    def sealed_snapshot(self) -> Snapshot:
        """Return a copy of this model theory's sealed checked `Snapshot`.

        Returns:
            The sealed snapshot extending the native HOL library with the conservative Scalar model.
        """
        return self.snapshot.copy()


def build_classical(mut budget: Budget) raises LibError -> Snapshot:
    """Build and seal the classical HOL foundation snapshot (`classical.*`).

    Args:
        budget: Finite construction allowance.

    Returns:
        Sealed snapshot containing the classical principles.

    Raises:
        LibError: On exhaustion or kernel error.
    """
    var core = _checked_core(budget)
    var d = _escrow(core, budget)
    try:
        _ = _dag_build_classical(d)
        return d.seal()
    finally:
        budget.remaining = d.work_remaining()


def build_model(base: Snapshot, natives: _DagNatives, roots: Dict[String, String],
                    mut budget: Budget) raises LibError -> ModelTheory:
    """Build and seal the conservative HOL model over a native HOL snapshot.

    Args:
        base: Sealed snapshot of the native HOL library (e.g. `judgment_mathlib`).
        natives: Name-keyed native entity table (`NativeNames`).
        roots: Mapping from the model obligation aliases `scalar_x82_<name>` to normalized library theorem names.
        budget: Finite construction allowance.

    Returns:
        An owning `ModelTheory` holding a sealed checked `Snapshot`.

    Raises:
        LibError: On missing native entities/roots, refusal, or exhaustion.
    """
    var d = _escrow(base, budget)
    var start_work = d.work_remaining()
    var helper_budget = Budget(start_work)
    try:
        var carrier = _carrier(d, natives, helper_budget)
        var profile = _DagProfile()
        _model_definitions_into(d, natives, carrier, profile)
        var admitted = _dag_admit_model_proofs(d, carrier, profile, roots, helper_budget)
        var helper_spent = start_work - helper_budget.remaining
        if helper_spent > 0:
            d.spend(helper_spent)
            start_work = helper_budget.remaining
        for pair in admitted:
            profile.record(String("proved.", pair[0]), String("scalar.model.proved.", pair[0]), pair[1])
        var ops = List[String]()
        for entry in profile.entries:
            if not entry.type_ and entry.name.startswith("scalar."):
                ops.append(String(entry.name[byte=7:]))
        var catalog = _snapshot_catalog(d)
        var template = _capture_template(profile)
        var sealed = d.seal()
        return ModelTheory(sealed^, catalog^, template^, natives.copy(), ops^)
    finally:
        var unbilled = start_work - helper_budget.remaining
        var rem = d.work_remaining()
        budget.remaining = rem - unbilled if rem > unbilled else UInt64(0)


def build_bridges(model: ModelTheory, roots: Dict[String, String],
                      mut budget: Budget) raises LibError -> Snapshot:
    """Admit and seal the checked bridge theorems over a built `ModelTheory`.

    Args:
        model: Owning model theory.
        roots: Mapping from the bridge aliases `scalar_x83_<name>` to normalized library theorem names.
        budget: Finite construction allowance.

    Returns:
        Sealed snapshot containing the checked bridge theorems.

    Raises:
        LibError: On missing bridge roots, refusal, or exhaustion.
    """
    var d = _escrow(model.snapshot, budget)
    var start_work = d.work_remaining()
    var helper_budget = Budget(start_work)
    try:
        var carrier = _carrier(d, model._natives, helper_budget)
        var profile = _reopen_template(d, model._template)
        _ = _dag_admit_bridge_proofs(d, carrier, profile, model._natives, roots, helper_budget)
        var helper_spent = start_work - helper_budget.remaining
        if helper_spent > 0:
            d.spend(helper_spent)
            start_work = helper_budget.remaining
        return d.seal()
    finally:
        var unbilled = start_work - helper_budget.remaining
        var rem = d.work_remaining()
        budget.remaining = rem - unbilled if rem > unbilled else UInt64(0)


def build_classes(model: ModelTheory, mut budget: Budget) raises LibError -> Snapshot:
    """Admit and seal native type-class instances over a built `ModelTheory`.

    Args:
        model: Owning model theory (containing the checked G1–G7 model proofs).
        budget: Finite construction allowance.

    Returns:
        Sealed snapshot containing the checked class laws and native instances.

    Raises:
        LibError: On missing G proofs, circular instance dependency, or exhaustion.
    """
    var d = _escrow(model.snapshot, budget)
    var start_work = d.work_remaining()
    var helper_budget = Budget(start_work)
    try:
        var carrier = _carrier(d, model._natives, helper_budget)
        var profile = _reopen_template(d, model._template)
        var g_names: List[String] = ["G1", "G2", "G3", "G4", "G5", "G6a", "G7", "G6b"]
        var model_g = List[Tuple[String, DagFact]](capacity=8)
        for name in g_names:
            model_g.append((name.copy(), d.snapshot_fact(String("scalar.model.proved.", name))))
        _ = _dag_admit_model_classes(d, carrier, profile, model._natives, model_g, helper_budget)
        var helper_spent = start_work - helper_budget.remaining
        if helper_spent > 0:
            d.spend(helper_spent)
            start_work = helper_budget.remaining
        return d.seal()
    finally:
        var unbilled = start_work - helper_budget.remaining
        var rem = d.work_remaining()
        budget.remaining = rem - unbilled if rem > unbilled else UInt64(0)


def build_analysis(model: ModelTheory, roots: Dict[String, String],
                       mut budget: Budget) raises LibError -> Snapshot:
    """Admit and seal the checked analysis theorems over a built `ModelTheory`.

    Args:
        model: Owning model theory.
        roots: Mapping from `scalar_x85_<name>` aliases to normalized library theorem names.
        budget: Finite construction allowance.

    Returns:
        Sealed snapshot containing the checked analysis theorems.

    Raises:
        LibError: On missing analysis roots, refusal, or exhaustion.
    """
    var d = _escrow(model.snapshot, budget)
    var start_work = d.work_remaining()
    var helper_budget = Budget(start_work)
    try:
        var carrier = _carrier(d, model._natives, helper_budget)
        var profile = _reopen_template(d, model._template)
        _ = _dag_admit_analysis_proofs(d, carrier, profile, roots, helper_budget)
        var helper_spent = start_work - helper_budget.remaining
        if helper_spent > 0:
            d.spend(helper_spent)
            start_work = helper_budget.remaining
        return d.seal()
    finally:
        var unbilled = start_work - helper_budget.remaining
        var rem = d.work_remaining()
        budget.remaining = rem - unbilled if rem > unbilled else UInt64(0)


def transfer(session: DagSession, profile: ScalarProfile, frame: DagFrame, lhs: DagExpr, rhs: DagExpr,
                 mut budget: Budget) raises LibError -> TransferResult:
    """Decide rational-function equality and construct a checked guarded step (Definition X-5).

    Args:
        session: Live session descended from `profile`.
        profile: Owning Scalar profile with power and root definitions.
        frame: Context frame for the resulting step.
        lhs: Left-hand Scalar expression.
        rhs: Right-hand Scalar expression.
        budget: Work allowance.

    Returns:
        `TransferResult` (`PROVED`, `NOT_EQUAL`, or `UNSUPPORTED`).

    Raises:
        LibError: On unrelated session, invalid handles, or exhaustion.
    """
    var p = profile._proofs(session, "scalar.transfer")
    var res = _dag_transfer(session, p, frame, lhs, rhs, budget)
    if res[0] == TransferResult.PROVED:
        return TransferResult(_TransferOutcome(_TransferProved(res[1].copy(), res[2].value())))
    if res[0] == TransferResult.NOT_EQUAL:
        return TransferResult(_TransferOutcome(_TransferNotEqual()))
    return TransferResult(_TransferOutcome(_TransferUnsupported()))


def reify(session: DagSession, poly: PolyTheory, frame: DagFrame, expression: DagExpr,
              mut budget: Budget) raises LibError -> Reified:
    """Reify a Scalar expression as a formal polynomial literal with a checked evaluation step.

    Args:
        session: Live session descended from `poly`.
        poly: Owning formal polynomial theory.
        frame: Context frame for the resulting step.
        expression: Scalar expression to reify.
        budget: Work allowance.

    Returns:
        `Reified` holding the polynomial literal, environment, atoms, and checked step.

    Raises:
        LibError: On invalid handles or exhaustion.
    """
    var p = poly._proofs(session, "scalar.reify")
    var res = _dag_reify(session, p, frame, expression, budget)
    return Reified(res[0], res[1], res[2].copy(), res[3])


def identity(session: DagSession, poly: PolyTheory, frame: DagFrame, lhs: DagExpr, rhs: DagExpr,
                 mut budget: Budget) raises LibError -> Optional[DagStep]:
    """Prove `finite atoms → lhs = rhs` when both expressions reify to the same polynomial literal.

    Args:
        session: Live session descended from `poly`.
        poly: Owning formal polynomial theory.
        frame: Context frame for the resulting step.
        lhs: Left-hand Scalar expression.
        rhs: Right-hand Scalar expression.
        budget: Work allowance.

    Returns:
        Checked step if both sides share one canonical polynomial, else None.

    Raises:
        LibError: On invalid handles or exhaustion.
    """
    var p = poly._proofs(session, "scalar.identity")
    return _dag_identity(session, p, frame, lhs, rhs, budget)


def literal_facts(session: DagSession, profile: ScalarProfile, q: Rational,
                      mut budget: Budget) raises LibError -> List[DagStep]:
    """Prove domain facts (`real`, `finite`, `rational`, and `integer` or its negation) for a rational literal.

    Args:
        session: Live session descended from a profile containing rational literals.
        profile: Owning Scalar profile.
        q: Exact rational value.
        budget: Work allowance.

    Returns:
        Four checked domain steps at `session.base()`.

    Raises:
        LibError: On missing rational literal kind or exhaustion.
    """
    var p = profile._proofs(session, "scalar.literal_facts")
    return _literal_facts(session, p, q, budget)


def class_split(session: DagSession, profile: ScalarProfile, frame: DagFrame,
                    x: DagExpr) raises LibError -> List[ClassCase]:
    """Split a Scalar expression into G1's four exhaustive class-case frames.

    Args:
        session: Live session descended from `profile`.
        profile: Owning Scalar profile.
        frame: Parent frame.
        x: Scalar expression.

    Returns:
        Four `ClassCase` frames (finite, Indeterminate, ComplexInfinity, directed infinity).

    Raises:
        LibError: On invalid handles or exhaustion.
    """
    var p = profile._proofs(session, "scalar.class_split")
    return _dag_class_split(session, p, frame, x)


def to_guard(session: DagSession, profile: ScalarProfile, atom: ScalarAtom,
                 mut budget: Budget) raises LibError -> DagExpr:
    """Translate an F-5 `ScalarAtom` into its checked HOL proposition over `session`.

    Args:
        session: Live session descended from `profile`.
        profile: Owning Scalar profile.
        atom: Guard atom over expressions of `session`.
        budget: Work allowance.

    Returns:
        Checked guard proposition.

    Raises:
        LibError: On invalid atom tag/arity/operands or exhaustion.
    """
    var p = profile._proofs(session, "scalar.to_guard")
    return _dag_to_guard(session, p, atom.kind, atom.operands, atom.relation.code, atom.function, budget)


def evaluate(session: DagSession, profile: ScalarProfile, term: DagExpr, at: ExactPoint,
                 precision: Int = 64, max_precision: Int = 512) raises LibError -> NumericValue:
    """Evaluate a Scalar expression numerically at an Expr-keyed exact point; the result is untrusted evidence.

    Args:
        session: Live session descended from `profile`.
        profile: Owning Scalar profile.
        term: Scalar expression to evaluate.
        at: Exact value assignment keyed by `DagExpr` symbols.
        precision: Initial working bit precision.
        max_precision: Maximum adaptive bit precision.

    Returns:
        Numeric enclosure or classification.

    Raises:
        LibError: On malformed assignment/precision, foreign/stale handles, or exhaustion.
    """
    var p = profile._proofs(session, "scalar.evaluate")
    return _dag_evaluate_at(session, p, term, at, precision, max_precision)


def decide(session: DagSession, profile: ScalarProfile, atom: ScalarAtom, at: ExactPoint,
               precision: Int = 64, max_precision: Int = 512) raises LibError -> GuardDecision:
    """Decide a guard atom numerically at an Expr-keyed exact point; the result is untrusted evidence.

    Args:
        session: Live session descended from `profile`.
        profile: Owning Scalar profile.
        atom: Guard atom to decide.
        at: Exact value assignment keyed by `DagExpr` symbols.
        precision: Initial working bit precision.
        max_precision: Maximum adaptive bit precision.

    Returns:
        Numeric guard decision.

    Raises:
        LibError: On malformed assignment/precision, foreign/stale handles, or exhaustion.
    """
    var p = profile._proofs(session, "scalar.decide")
    return _dag_decide_at(session, p, atom.kind, atom.operands, atom.relation.code, atom.function,
                          at, precision, max_precision)


def refute(session: DagSession, profile: ScalarProfile, lhs: DagExpr, rhs: DagExpr, guard: DagExpr,
               variables: List[DagExpr], config: FilterConfig = FilterConfig()) raises LibError -> FilterVerdict:
    """Test a guarded equation numerically across sampled points, returning any counterexample keyed by `DagExpr`.

    Args:
        session: Live session descended from `profile`.
        profile: Owning Scalar profile.
        lhs: Left-hand Scalar expression.
        rhs: Right-hand Scalar expression.
        guard: Guard proposition restricting valid sample points.
        variables: Ordered Scalar symbol expressions to sample.
        config: Sampling and precision configuration.

    Returns:
        Numeric filter verdict with any Expr-keyed counterexample witness.

    Raises:
        LibError: On invalid handles, malformed config, or exhaustion.
    """
    var p = profile._proofs(session, "scalar.refute")
    return _dag_refute_at(session, p, lhs, rhs, guard, variables, config)
