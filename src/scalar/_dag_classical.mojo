"""The classical foundation and the profile's role table over a proof-DAG session.

The foundation is theory/deduction.md's (Classical principles), declared in this order with these names:
`classical.epsilon`, `classical.excluded_middle`, `classical.funext`, `classical.choice`, `classical.ind`,
`classical.successor` and `classical.infinity`. None is a Scalar axiom. The four axioms are declared with
`Session.profile_axiom`, so labels classify them `PROFILE_AXIOM` (Definition E-1).

**Roles.** `_DagProfile` records each role's declared name next to a generation-checked handle of its declaration
(the constant, the type, or the axiom's or definition's fact), in declaration order. A role is still resolved through
the session by name (`import_symbol`, `import_type`, `fact`), but only after its handle is checked live: a truncation
or a discarded transaction makes the handle stale, and the lookup fails with `KERNEL` instead of resolving the name
to a declaration made since (G6). Names are unique in a session, so a live handle's name resolves to its own
declaration.

**Transactions.** A construction runs in a session transaction, committed whole or discarded on failure. The commit
is inside the guarded block: a commit the session refuses (`LIMIT` leaves the scope open, `KERNEL` discards it) is
discarded too, so no transaction stays open and no role is added (G9). The commit retains the roles' handles, whose
replacements the profile keeps.

Bound variables need fresh names in a session; binders are de Bruijn, so the names change no statement.
"""
from std.collections import Dict
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Transaction as DagTransaction, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow, exists as dag_exists, forall as dag_forall, implies as dag_implies,
)
from judgment_shell import TermView as DagTermView, TypeView as DagTypeView, type_view as dag_type_view, view as dag_view
from termbank import Budget


struct _DagRole(Copyable):
    """A role's declared name and a generation-checked handle of its declaration: exactly one handle is set."""

    var name: String
    var expr: Optional[DagExpr]
    var type_: Optional[DagType]
    var fact: Optional[DagFact]

    def __init__(out self, name: String, expr: Optional[DagExpr], type_: Optional[DagType], fact: Optional[DagFact]):
        self.name = name
        self.expr = expr
        self.type_ = type_
        self.fact = fact

    def check(self) raises LibError:
        """Check the handle live.

        Raises:
            LibError: `KERNEL` for a stale handle (G6).
        """
        if self.expr:
            _ = self.expr.value().node()
        elif self.type_:
            _ = self.type_.value().node()
        else:
            _ = self.fact.value().declaration()


struct _DagProfile(Copyable):
    """The roles a construction declared: role → its entry, the entries (names and handles) in declaration order."""

    var roles: Dict[String, Int]
    var entries: List[_DagRole]
    var order: List[String]

    def __init__(out self):
        self.roles = Dict[String, Int]()
        self.entries = List[_DagRole]()
        self.order = List[String]()

    def _add(mut self, role: String, var entry: _DagRole) raises LibError:
        if role in self.roles:
            raise LibError(LibErrorKind.SHAPE, String("duplicate Scalar role: ", role))
        self.order.append(entry.name)
        self.roles[role] = len(self.entries)
        self.entries.append(entry^)

    def record(mut self, role: String, name: String, constant: DagExpr) raises LibError:
        """Record a constant's role.

        Args:
            role: The role, unique in the profile.
            name: The declared name.
            constant: The constant as declared.

        Raises:
            LibError: `SHAPE` for a role already recorded.
        """
        self._add(role, _DagRole(name, constant, None, None))

    def record(mut self, role: String, name: String, kind: DagType) raises LibError:
        """Record a type's role.

        Args:
            role: The role, unique in the profile.
            name: The declared name.
            kind: The type as declared.

        Raises:
            LibError: `SHAPE` for a role already recorded.
        """
        self._add(role, _DagRole(name, None, kind, None))

    def record(mut self, role: String, name: String, fact: DagFact) raises LibError:
        """Record an axiom's or a definition's role.

        Args:
            role: The role, unique in the profile.
            name: The declared name.
            fact: The axiom, or the definition's equation.

        Raises:
            LibError: `SHAPE` for a role already recorded.
        """
        self._add(role, _DagRole(name, None, None, fact))

    def name(self, role: String) raises LibError -> String:
        """A role's declared name, its handle checked live.

        Args:
            role: The role.

        Returns:
            Its name.

        Raises:
            LibError: `NO_MATCH` for a role the profile does not have; `KERNEL` for a stale role (G6).
        """
        var found = self.roles.get(role)
        if not found:
            raise LibError(LibErrorKind.NO_MATCH, String("missing Scalar role: ", role))
        ref entry = self.entries[found.value()]
        entry.check()
        return entry.name

    def commit(mut self, tx: DagTransaction, since: Int) raises LibError:
        """Commit a transaction, retaining the handles of the roles recorded in it, and keep their replacements.

        Args:
            tx: The innermost open transaction.
            since: The number of roles recorded before it opened.

        Raises:
            LibError: What `DagTransaction.commit` raises; the profile is unchanged then.
        """
        var exprs = List[DagExpr]()
        var types = List[DagType]()
        var facts = List[DagFact]()
        for i in range(since, len(self.entries)):
            ref entry = self.entries[i]
            if entry.expr:
                exprs.append(entry.expr.value())
            elif entry.type_:
                types.append(entry.type_.value())
            else:
                facts.append(entry.fact.value())
        var kept = tx.commit(expressions=exprs, types=types, facts=facts)
        var e = 0
        var t = 0
        var f = 0
        for i in range(since, len(self.entries)):
            ref entry = self.entries[i]
            if entry.expr:
                entry.expr = kept.expressions()[e]
                e += 1
            elif entry.type_:
                entry.type_ = kept.types()[t]
                t += 1
            else:
                entry.fact = kept.facts()[f]
                f += 1

    @staticmethod
    def reopen(d: _DagSession, template: _DagProfile) raises LibError -> _DagProfile:
        """The same roles in a session opened over a sealed snapshot that holds them: each resolved by its declared
        name, in the template's order, to a handle of the snapshot's declaration, in one transaction (G9).

        A fact role is the snapshot's fact by name, unauthored (`snapshot_fact`): a statement stored before an ACU
        declaration cannot be authored again, and a role is recorded whether or not it is used. A fact's handle is
        the snapshot's and stays valid across the session's rollbacks, except a definition's equation, whose handle
        has the session's generation (as `import_fact`). A type's or a constant's handle is the session's term for
        the snapshot's declaration and has the session's generation: the transaction's commit retains it, and a
        later rollback below it makes it stale (G6). The template's handles are not read, only its roles, names
        and handle kinds: it may come from a session that has since sealed (and closed).

        Args:
            d: The session over the snapshot.
            template: The profile the snapshot's declarations were recorded in.

        Returns:
            A profile with the template's roles over `d`.

        Raises:
            LibError: `NO_MATCH` for a role whose name the snapshot lacks, or that names a declaration made after
                the snapshot; `SHAPE` for a constant whose type parameters exceed `_MAX_TYPE_PARAMS`; what the
                imports and the commit raise. The transaction is discarded first.
        """
        var role_of = List[String]()
        for _ in range(len(template.entries)):
            role_of.append(String())
        for item in template.roles.items():
            role_of[item.value] = item.key
        var tx = d.transaction()
        try:
            var result = _DagProfile()
            var budget = Budget(UInt64.MAX)
            for i in range(len(template.entries)):
                ref entry = template.entries[i]
                try:
                    if entry.fact:
                        var fact = d.snapshot_fact(entry.name)
                        _require_snapshot(d, fact.declaration(), entry.name)
                        result.record(role_of[i], entry.name, fact)
                    elif entry.type_:
                        var kind = d.import_type(entry.name)
                        var view = dag_type_view(d, kind, budget)
                        if view.kind() != DagTypeView.CONSTRUCTOR:
                            raise LibError(LibErrorKind.SHAPE, "the type is not a declared constructor's")
                        _require_snapshot(d, view._constructor_id(), entry.name)
                        result.record(role_of[i], entry.name, kind)
                    else:
                        var constant = _import_constant(d, entry.name)
                        var view = dag_view(d, constant, budget)
                        if view.kind() != DagTermView.CONSTANT:
                            raise LibError(LibErrorKind.SHAPE, "the constant is not a declared constant's")
                        _require_snapshot(d, view._constant_id(), entry.name)
                        result.record(role_of[i], entry.name, constant)
                except e:
                    raise LibError(e.kind, String("reopening ", entry.name, ": ", e.message))
            result.commit(tx, 0)
            return result^
        except e:
            raise _abandon(tx, e^)


def _require_snapshot(d: _DagSession, declaration: UInt32, name: String) raises LibError:
    # A role resolves to the snapshot's declaration, not to one the session or an import made after it.
    if not d.snapshot_declares(declaration):
        raise LibError(LibErrorKind.NO_MATCH, String("the snapshot declares no ", name, "; the session's does"))


comptime _MAX_TYPE_PARAMS = 8
"""The most type parameters `_import_constant` accepts; Scalar's polymorphic constants (`epsilon`, `ite`) have one."""


def _import_constant(d: _DagSession, name: String) raises LibError -> DagExpr:
    # A constant of the snapshot as a handle: at its declared type, or, for a polymorphic one (which the session
    # imports only at type arguments), at as many distinct type variables as it has parameters. The count is read
    # from the session's own arity refusal (`SHAPE`: "takes N type arguments"); any other refusal is raised as is.
    try:
        return d.import_symbol(name)
    except e:
        if e.kind != LibErrorKind.UNSUPPORTED:
            raise e^
    var probe: List[DagType] = [d.type_var("reopen.0")]
    var count: Int
    try:
        return d.import_symbol(name, probe)
    except e:
        if e.kind != LibErrorKind.SHAPE:
            raise e^
        count = _type_parameters(e.message)
        if count < 0:
            raise e^
    if count > _MAX_TYPE_PARAMS:
        raise LibError(LibErrorKind.SHAPE, String("too many type parameters to reopen ", name))
    var args = List[DagType]()
    for i in range(count):
        args.append(d.type_var(String("reopen.", i)))
    return d.import_symbol(name, args)


def _type_parameters(message: String) -> Int:
    # N in the arity refusal's " takes N type arguments, not M", or -1 for another message.
    var marker = String(" takes ")
    var at = message.find(marker)
    if at < 0:
        return -1
    var rest = String(message[byte=at + marker.byte_length():])
    var end = rest.find(" type arguments, not ")
    if end <= 0:
        return -1
    try:
        return Int(String(rest[byte=0:end]))
    except e:
        return -1


def _abandon(tx: DagTransaction, var failure: LibError) -> LibError:
    """Discard a transaction a construction or its commit failed in, unless the commit's refusal closed it, and
    return the error to raise: the construction's own, which a failing discard extends rather than replaces.

    Args:
        tx: The transaction.
        failure: What the construction or its commit raised.

    Returns:
        `failure`, its message extended when the workspace refused the discard too.
    """
    # No transaction is open inside `tx` here: the constructions open none, and X2's groups, nested in its outer
    # transaction, each abandon their own before raising. So `discard`'s SHAPE means only that the commit's refusal
    # closed `tx`; were one open inside, SHAPE would mean `tx` is still open and must not be swallowed.
    try:
        tx.discard()
    except e:
        if e.kind != LibErrorKind.SHAPE:
            return LibError(failure.kind, String(failure.message, "; discarding the transaction failed too: ",
                                                 e.message), failure.kernel_kind)
    return failure^


comptime _FRESH_TRIES = 4096
"""The names a `_Fresh` tries for one variable before it refuses (`LIMIT`): the session refuses only a used name, so
the bound keeps a session full of used names from looping (G3)."""



def _charge(mut budget: Budget, amount: UInt64 = 1, context: StaticString = "", bare: Bool = False) raises LibError:
    """Charge the caller's allowance, as `LIMIT` when it cannot pay: the context, then the bank's error (its kind and
    message, or only its message when `bare`)."""
    try:
        budget.charge(amount)
    except e:
        if bare:
            raise LibError(LibErrorKind.LIMIT, String(context, e.message))
        raise LibError(LibErrorKind.LIMIT, String(context, e))


def _charge(mut budget: Budget, amount: Int, context: StaticString = "", bare: Bool = False) raises LibError:
    """`_charge` of an `Int` amount; a negative one cannot be paid."""
    _charge(budget, UInt64(amount), context, bare)

struct _Fresh(Movable):
    """Fresh bound-variable names for one construction."""

    var prefix: String
    var count: Int

    def __init__(out self, prefix: String):
        self.prefix = prefix
        self.count = 0

    def __call__(mut self, d: _DagSession, hint: String, kind: DagType) raises LibError -> DagExpr:
        """A bound variable labelled apart: a label the session has used, even by a construction a failure rolled back
        (names stay used), is skipped, so a construction can be retried in the same session. Its local is the
        engine's variable of `variant_e(τ, ·prefix.hint)`, a new local (D10).

        Args:
            d: The session.
            hint: A readable part of the name.
            kind: The variable's type.

        Returns:
            The variable.

        Raises:
            LibError: What `bound_var` raises other than `SHAPE` for a used name; `LIMIT` when `_FRESH_TRIES` names
                are all used.
        """
        var local_name = String("·", self.prefix, ".", hint)
        for _ in range(_FRESH_TRIES):
            self.count += 1
            try:
                return d._bound_var_internal(String(self.prefix, ".", hint, ".", self.count), local_name, kind)
            except e:
                # The internal entry refuses SHAPE only for a used label.
                if e.kind != LibErrorKind.SHAPE:
                    raise e^
        raise LibError(LibErrorKind.LIMIT, String("no fresh name for ", hint, " within ", _FRESH_TRIES, " tries"))


def _classical_into(d: _DagSession, mut profile: _DagProfile) raises LibError:
    # The foundation's declarations, in order, with the session's authoring.
    var v = _Fresh("classical")
    var alpha = d.type_var("classical.a")
    var beta = d.type_var("classical.b")
    var prop = d.prop_type()
    var predicate_type = dag_arrow(alpha, prop)
    profile.record("epsilon", "classical.epsilon", d.symbol("classical.epsilon", dag_arrow(predicate_type, alpha)))
    # ∀P. P ∨ ¬P
    var p = v(d, "P", prop)
    profile.record("excluded_middle", "classical.excluded_middle",
                   d.profile_axiom("classical.excluded_middle", dag_forall(p, p | ~p)))
    # ∀f g. (∀x. f x = g x) → f = g
    var function_type = dag_arrow(alpha, beta)
    var f = v(d, "f", function_type)
    var g = v(d, "g", function_type)
    var x = v(d, "x", alpha)
    var pointwise = dag_forall(x, f(x) == g(x))
    var funext = dag_forall(f, dag_forall(g, dag_implies(pointwise, f == g)))
    profile.record("funext", "classical.funext", d.profile_axiom("classical.funext", funext))
    # ∀P x. P x → P (ε P)
    var predicate = v(d, "P", predicate_type)
    var witness = v(d, "x", alpha)
    var epsilon = d.import_symbol("classical.epsilon", [alpha])
    var choice = dag_implies(predicate(witness), predicate(epsilon(predicate)))
    profile.record("choice", "classical.choice",
                   d.profile_axiom("classical.choice", dag_forall(predicate, dag_forall(witness, choice))))
    # The infinite type and its successor: injective, with a value outside its range.
    var ind = d.declare_type("classical.ind")
    profile.record("ind", "classical.ind", ind)
    var successor = d.symbol("classical.successor", dag_arrow(ind, ind))
    profile.record("successor", "classical.successor", successor)
    var a = v(d, "a", ind)
    var b = v(d, "b", ind)
    var injective = dag_forall(a, dag_forall(b, dag_implies(successor(a) == successor(b), a == b)))
    var missing = dag_exists(a, dag_forall(b, ~(successor(b) == a)))
    profile.record("infinity", "classical.infinity", d.profile_axiom("classical.infinity", injective & missing))


def _dag_build_classical(d: _DagSession) raises LibError -> _DagProfile:
    """Declare the classical foundation in a transaction: all of it, or nothing.

    Args:
        d: The session.

    Returns:
        The foundation's roles.

    Raises:
        LibError: What the session refuses (a used name, `LIMIT`, a commit it cannot pay for); the transaction is
            discarded first.
    """
    var profile = _DagProfile()
    var tx = d.transaction()
    try:
        _classical_into(d, profile)
        profile.commit(tx, 0)
    except e:
        raise _abandon(tx, e^)
    return profile^
