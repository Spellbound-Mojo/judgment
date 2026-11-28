"""Conservativity proofs for the model over a proof-DAG session, each a checked derivation in the caller's transaction; its
proof rows are its recipe.

judgment_mathlib proves each obligation as a root `scalar_x82_<target>`, either imported statement-only under its
library name or, in a session over the whole loaded version, a theorem the kernel rechecked. The caller gives each
root's name by its alias; the model computes the 35 targets from the profile itself (`_model_targets`) and takes each
root by its target's alias, refusing one that is missing or neither an imported statement nor a checked theorem. A
root states, at the carrier's type variable α,

    class.HOL.type(TYPE[α]) → ∀abs rep. (∀a. abs(rep a) = a) ∧ (∀p. P(p) = (rep(abs p) = p)) → goal(abs, rep)

over the library's own helper definitions (`Scalar_Model_Definitions.*`, `Scalar_Bridge_Definitions.*`,
`Scalar_Analysis_Definitions.*`), which the import brings in with the root's signature closure. The model:

1. **Finds the helpers** (`_dag_model_helpers`): the helper constants that the roots' statements and the helpers'
   own equations mention, each with its defining equation by name (`Session.fact`), in declaration order. The
   walk reads the statements as cited, generic, through views (let values included) in a transaction it discards; it
   keeps names only.
2. **Aliases the helpers** (`_dag_native_aliases`): for each helper `c = body`, generic as it is stated (a helper
   occurs at other instances than the carrier's), in declaration order, a transparent definition
   `scalar.model.transparent.<helper>` of the body with the earlier helpers replaced, and the proved equation
   `scalar.model.transport.<helper>` from `c` to it. The imported helpers are not transparent, so `convert` cannot
   unfold them; their aliases are.
3. **Proves `HOL.type` at the carrier** (`_dag_type_premise`): from the class predicate's definition at the carrier
   (`DagClass.definition_at`), by congruence with the token's reflexivity, β, symmetry and substitution along
   `λb. b` onto `True`. Nothing is assumed.
4. **Proves each target** (`_dag_model_proof`): the root at the carrier, its class premise discharged, at the
   subset's `abs` and `rep`; its statement transported through the helpers' equations; the expected implication (the
   type definition's two laws → the target) η-contracted by extensionality; the transported root converted to it,
   unfolding the aliases and the model's definitions; and the implication discharged by the two laws.

Every step is a rule of the session, checked as it is made; no claim, new axiom or assumed premise enters a proof.
All of it is made in a transaction of its own, nested in the caller's: committed whole, or discarded on a refusal,
which then leaves the caller's transaction as it was (G9).
"""
from std.collections import Dict
from termbank import Budget
from termbank.dag import DECL_DEFINITION, DECL_PROVEN
from judgment_shell import (
    Definition, DependencyClass, Equality, Expr, Fact, Frame, LibError, LibErrorKind, Session, Step, TermView, TypeExpr,
    declarations, iff, implies, let_value, open_binder, read_equality, replace_definitions, view,
)
from ._dag_classical import _DagProfile
from ._dag_model_carrier import _DagModelCarrier
from ._dag_model_obligations import _model_targets


@fieldwise_init
struct _DagNativeHelper(Copyable, Movable):
    """A library helper definition the roots are stated over: its session name and its defining equation, generic as
    it is stated."""

    var name: String
    var equation: Fact


@fieldwise_init
struct _DagModelTransport(Copyable, Movable):
    """The evidence captured at the import boundary: each helper's equation to its transparent alias, the constants
    the final conversion unfolds, extensionality for η, and the class premise at the carrier."""

    var equations: List[Tuple[Expr, Fact]]
    var definitions: List[Expr]
    var extensionality: Fact
    var type_premise: Step


def _is_helper(name: String) -> Bool:
    # The helpers' theories, under the import's naming
    # (`Isabelle.Isabelle2025-2.<session>.constant.<theory>.<name>`).
    return (".constant.Scalar_Model_Definitions." in name or ".constant.Scalar_Bridge_Definitions." in name
            or ".constant.Scalar_Analysis_Definitions." in name)


def _short(name: String) -> String:
    # The helper's theory-qualified name: what follows `.constant.` in its session name.
    var at = name.find(".constant.")
    if at < 0:
        return name
    return String(name[byte=at + 10:])


def _helper_names(d: Session, roots: List[Fact],
                  mut budget: Budget) raises LibError -> List[Tuple[UInt32, String]]:
    # The helpers the roots' statements mention, and those their equations mention in turn: declaration and session
    # name, in declaration order. The statements are read as cited, generic (no instance is made, so a parameter's
    # sort never matters), in a transaction that is discarded: the views and openings leave no row, and only plain data
    # leaves it.
    var found = Dict[UInt32, String]()
    var t = d.transaction()
    try:
        var base = d.base()
        var pending = List[Tuple[Expr, Frame]]()
        for root in roots:
            pending.append((d.cite(root).statement(), base))
        var seen = Dict[UInt32, Bool]()
        var opened = 0
        while len(pending):
            var item = pending.pop()
            var e = item[0]
            var frame = item[1]
            if e.node() in seen:
                continue
            seen[e.node()] = True
            var viewed = view(d, e, budget)
            var kind = viewed.kind()
            if kind == TermView.APPLY:
                pending.append((viewed.apply()[0], frame))
                for argument in viewed.apply()[1]:
                    pending.append((argument, frame))
            elif kind == TermView.LAMBDA or kind == TermView.LET:
                if kind == TermView.LET:
                    # The bound value lies outside the binder: walked at the let's own frame.
                    pending.append((let_value(d, e, budget), frame))
                opened += 1
                var inner = open_binder(d, frame, e, String("scalar.model.walk.", opened), budget, internal=True)
                pending.append((inner[2], inner[0]))
            elif kind == TermView.CONSTANT:
                var decl = viewed._constant_id()
                if decl in found:
                    continue
                var name = viewed.constant_name(budget)
                if not _is_helper(name):
                    continue
                var equation = d.fact(name)
                if equation.declaration() != decl:
                    raise LibError(LibErrorKind.SHAPE, String("the helper ", name, " names declaration ",
                                                              equation.declaration(), ", not its constant's ", decl))
                found[decl] = name
                pending.append((d.cite(equation).statement(), base))
    except e:
        t.discard()
        raise e^
    t.discard()
    var ordered = List[Tuple[UInt32, String]]()
    for item in found.items():
        ordered.append((item.key, item.value))
    # Declaration order: a helper's body mentions only helpers declared before it.
    for i in range(1, len(ordered)):
        var j = i
        while j > 0 and ordered[j - 1][0] > ordered[j][0]:
            var earlier = ordered[j - 1]
            ordered[j - 1] = ordered[j]
            ordered[j] = earlier
            j -= 1
    return ordered^


def _dag_model_helpers(d: Session, roots: List[Fact],
                       mut budget: Budget) raises LibError -> List[_DagNativeHelper]:
    """The library helpers the roots are stated over, in declaration order, generic as stated."""
    var helpers = List[_DagNativeHelper]()
    for entry in _helper_names(d, roots, budget):
        helpers.append(_DagNativeHelper(entry[1], d.fact(entry[1])))
    return helpers^


def _dag_native_aliases(d: Session, helpers: List[_DagNativeHelper], var definitions: List[Expr],
                        extensionality: Fact, type_premise: Step,
                        mut budget: Budget) raises LibError -> _DagModelTransport:
    """Alias each helper, generic as it is stated, by a transparent definition of its transported body, with the
    proved equation between them, in the given order; `definitions` (the model's own constants) gain the aliases."""
    var equations = List[Tuple[Expr, Fact]]()
    var seen = List[String]()
    for helper in helpers:
        if helper.name in seen:
            raise LibError(LibErrorKind.SHAPE, String("native helpers must be distinct definitions: ", helper.name))
        seen.append(helper.name)
        # The base frame of the theory the session has reached: each alias and equation extends it.
        var root = d.base()
        var short = _short(helper.name)
        # Generic, as stated: a helper may occur at other instances than the carrier's (a conditional at the
        # coordinates' types), so its alias and equation keep its type parameters and the walk uses them at each
        # occurrence's.
        var original: Step
        try:
            # `cite`, not `use`: a polymorphic fact is used only at type arguments; cited, it is stated as it is.
            original = d.cite(helper.equation)
        except e:
            raise _staged(String(short, ": its equation"), e)
        # The helper's constant at its own type parameters, the equation's left side: the transport's key, by its
        # declaration, at any instance.
        var helper_constant = read_equality(original).left
        var body = read_equality(original).right
        var transport: Equality
        try:
            transport = replace_definitions(d, root, body, equations, budget)
        except e:
            raise _staged(String(short, ": its body's transport"), e)
        # A previous model/bridge admission may already have transported this helper. Reuse only the exact
        # transparent definition and a proved equation with these endpoints.
        var existing = Optional[Fact]()
        try:
            existing = d.fact(String("scalar.model.transport.", short))
        except e:
            if e.kind != LibErrorKind.NO_MATCH:
                raise e^
        if existing:
            var alias_name = String("scalar.model.transparent.", short)
            # Reuse at the source helper's formal arguments, including when the alias used different names.
            # A local Definition's equation is obtained through its checked constant, not the named Fact table.
            var parameters = view(d, helper_constant, budget).constant()[1].copy()
            var alias = d.import_symbol(alias_name, type_args=parameters)
            var alias_decl = view(d, alias, budget)._constant_id()
            var alias_is_definition = False
            var transport_is_proved = False
            for declaration in declarations(d, budget):
                if declaration.decl == alias_decl:
                    alias_is_definition = declaration.kind == DECL_DEFINITION and declaration.transparent
                if declaration.decl == existing.value().declaration():
                    transport_is_proved = declaration.kind == DECL_PROVEN
            if not alias_is_definition or not transport_is_proved:
                raise LibError(LibErrorKind.SHAPE, String(short, ": native alias requires a transparent definition ",
                                                        "and a proved transport equation"))
            var dependencies = existing.value().dependencies()
            try:
                budget.charge(UInt64(len(dependencies)))
            except e:
                raise LibError(LibErrorKind.LIMIT, String(e))
            for dependency in dependencies:
                if dependency.cls == DependencyClass.IMPORTED_STATEMENT:
                    raise LibError(LibErrorKind.SHAPE, String(short, ": native alias transport uses a trusted statement"))
            var defining = read_equality(d.definition_equation(alias))
            if defining.right.node() != transport.right.node():
                raise LibError(LibErrorKind.NO_MATCH, String(short, ": native alias has the wrong transported body"))
            var endpoints = read_equality(d.use(d.base(), existing.value(), type_args=parameters))
            if endpoints.left.node() != helper_constant.node() or endpoints.right.node() != defining.left.node():
                raise LibError(LibErrorKind.NO_MATCH, String(short, ": native alias equation has the wrong endpoints"))
            equations.append((helper_constant, existing.value()))
            definitions.append(defining.left)
            continue
        var alias: Definition
        try:
            alias = d.define(String("scalar.model.transparent.", short), transport.right)
        except e:
            raise _staged(String(short, ": its alias"), e)
        # The alias extends the theory: the helper's side, made before it, is lifted to the alias's base frame.
        var proof: Step
        var constant: Expr
        try:
            var defining = d.cite(alias.equation())
            # The alias at its own type parameters, the left side of its cited equation: a polymorphic definition's
            # `symbol` needs type arguments, and the unfolding set takes the constant at any.
            constant = read_equality(defining).left
            proof = d.eq_trans(d.lift(d.eq_trans(original, transport.proof)), d.eq_sym(defining))
        except e:
            raise _staged(String(short, ": its alias's equation"), e)
        var equation = d.prove_step(String("scalar.model.transport.", short), proof)
        equations.append((helper_constant, equation))
        definitions.append(constant)
    return _DagModelTransport(equations^, definitions^, extensionality, type_premise)


def _dag_type_premise(d: Session, scalar: TypeExpr) raises LibError -> Step:
    """`class.HOL.type(TYPE[Scalar])` under the base frame, from the class predicate's definition:
    congruence with the token's reflexivity and β give `membership = True`, whose symmetry carries
    `True` to the membership (`eq_mp`)."""
    var base = d.base()
    var cls = d.import_class("HOL.type")
    var applied = d.congruence(cls.definition_at(scalar), [d.eq_refl(base, cls.token(scalar))])
    var reduced = d.convert(applied, cls.membership(scalar) == d.true_())
    return d.eq_mp(d.eq_sym(reduced), d.truth(base))


def _unfoldable(d: Session, name: String, scalar: TypeExpr) raises LibError -> Expr:
    # A model definition's constant: as declared, or at the carrier when it is polymorphic. `import_symbol` refuses a
    # polymorphic constant without type arguments with `UNSUPPORTED`, and only that refusal is retried: any other
    # (an undeclared name, a stale session) is the caller's. The unfolding set takes a constant at any instance (by
    # its declaration), so the carrier serves the model's one polymorphic definition, its conditional.
    try:
        return d.import_symbol(name)
    except e:
        if e.kind != LibErrorKind.UNSUPPORTED:
            raise e^
    return d.import_symbol(name, [scalar])


def _dag_model_definitions(d: Session, model: _DagModelCarrier, profile: _DagProfile, scalar: TypeExpr,
                           mut budget: Budget) raises LibError -> List[Expr]:
    """The model's definitions the final conversion unfolds: the
    core's equivalence, the carrier's constructors, the model's conditional and every role the profile declared by a
    `scalar.` definition."""
    # The core's `↔` (`core.iff`, a definition of the core prefix, `CoreName.IFF`): the targets
    # state equivalences where the library's helpers state equalities of propositions. Its constant is read off an
    # authored `↔`, the head of its application.
    var equivalence = view(d, iff(d.true_(), d.true_()), budget)
    if equivalence.kind() != TermView.APPLY:
        raise LibError(LibErrorKind.SHAPE, "an authored equivalence is not an application of core.iff")
    var out: List[Expr] = [equivalence.apply()[0], model.fin.symbol(), model.dir.symbol(), model.cinf.symbol(),
                              model.indet.symbol(), _unfoldable(d, "scalar.model.ite", scalar)]
    for entry in profile.entries:
        if entry.type_ or not entry.name.startswith("scalar."):
            continue
        out.append(_unfoldable(d, entry.name, scalar))
    return out^


def _dag_model_transport(d: Session, model: _DagModelCarrier, profile: _DagProfile, roots: List[Fact],
                         mut budget: Budget) raises LibError -> _DagModelTransport:
    """The import boundary's evidence for the roots: the helpers' aliases and equations, the model's definitions,
    extensionality and the class premise, all made in the caller's transaction."""
    var scalar = model.subset.kind()
    var helpers: List[_DagNativeHelper]
    try:
        helpers = _dag_model_helpers(d, roots, budget)
    except e:
        raise _staged("the library's helpers", e)
    var definitions: List[Expr]
    try:
        definitions = _dag_model_definitions(d, model, profile, scalar, budget)
    except e:
        raise _staged("the model's definitions", e)
    var premise: Step
    try:
        premise = _dag_type_premise(d, scalar)
    except e:
        raise _staged("HOL.type at the carrier", e)
    var environment: _DagModelTransport
    try:
        environment = _dag_native_aliases(d, helpers, definitions^, d.fact("classical.funext"), premise, budget)
    except e:
        raise _staged("the helpers' aliases", e)
    return environment^


def _dag_native_transport(d: Session, step: Step, environment: _DagModelTransport,
                          mut budget: Budget) raises LibError -> Step:
    """A step's statement with every helper replaced by its alias."""
    var transport = replace_definitions(d, d.base(), step.statement(), environment.equations, budget)
    return d.eq_mp(transport.proof, step)


def _staged(stage: String, e: LibError) -> LibError:
    var failed = e.copy()
    failed.message = String(stage, ": ", e.message)
    return failed^


def _dag_model_proof(d: Session, model: _DagModelCarrier, root: Fact, target: Expr,
                     environment: _DagModelTransport, mut budget: Budget) raises LibError -> Step:
    """One obligation from its root, closed at the base frame."""
    # Each stage names itself in a refusal.
    var base = d.base()
    var scalar = model.subset.kind()
    var native: Step
    try:
        # The class premise was proved before the aliases and the earlier obligations were declared: lifted to the
        # theory the session has reached, its frame is the current base frame's.
        native = d.imp_elim(d.use(base, root, type_args=[scalar]), d.lift(environment.type_premise))
        native = d.forall_elim(d.forall_elim(native, model.subset.abstraction()), model.subset.representation())
    except e:
        raise _staged("the root at the carrier", e)
    try:
        native = _dag_native_transport(d, native, environment, budget)
    except e:
        raise _staged("the helpers' transport", e)
    var basis: Step
    var eta: Equality
    try:
        basis = d.and_intro(d.cite(model.subset.abs_rep()), d.cite(model.subset.rep_abs()))
        var expected = implies(basis.statement(), target)
        eta = replace_definitions(d, base, expected, List[Tuple[Expr, Fact]](), budget,
                                      environment.extensionality)
    except e:
        raise _staged("the expected implication's eta contraction", e)
    try:
        native = d.convert(native, eta.right, environment.definitions)
    except e:
        raise _staged("the conversion to the expected implication", e)
    try:
        native = d.eq_mp(d.eq_sym(eta.proof), native)
        return d.imp_elim(native, basis)
    except e:
        raise _staged("the expected implication's discharge", e)


def _dag_model_roots(d: Session, targets: List[Tuple[String, Expr]],
                     roots: Dict[String, String]) raises LibError -> List[Fact]:
    # Each target's root, by its alias `scalar_x82_<target>`: its library name in the session, which must name an
    # imported statement or a checked theorem (a Proven declaration, as a rechecked snapshot's are); an axiom or a
    # definition is refused. Exactly the targets' aliases: an extra one is refused too.
    if len(roots) != len(targets):
        raise LibError(LibErrorKind.SHAPE, String("the model reads one root per obligation: ", len(targets),
                                                  " obligations, ", len(roots), " roots"))
    var result = List[Fact]()
    for target in targets:
        var alias = String("scalar_x82_", target[0])
        var name = roots.get(alias)
        if not name:
            raise LibError(LibErrorKind.NO_MATCH, String("no root ", alias, " for the obligation ", target[0]))
        var root = d.fact(name.value())
        if not root.imported() and not _checked_theorem(root):
            raise LibError(LibErrorKind.SHAPE, String("the root ", alias, " (", name.value(),
                                                      ") is neither an imported statement nor a checked theorem"))
        result.append(root)
    return result^


def _checked_theorem(fact: Fact) raises LibError -> Bool:
    # A declared fact's dependencies include the declaration itself, with its class: a Proven declaration's is THEOREM.
    for dependency in fact.dependencies():
        if dependency.declaration == fact.declaration():
            return dependency.cls == DependencyClass.THEOREM
    return False


def _dag_admit_model_proofs(d: Session, model: _DagModelCarrier, profile: _DagProfile,
                            roots: Dict[String, String],
                            mut budget: Budget) raises LibError -> List[Tuple[String, Fact]]:
    """Declare each obligation `scalar.model.proved.<target>` from its root, in a transaction nested in the caller's:
    the 35 targets from the profile (`_model_targets`), each root by its alias (`_dag_model_roots`), the import
    boundary's evidence (`_dag_model_transport`), then one proof per target.

    Args:
        d: The session, with the model's carrier and profile.
        model: The carrier.
        profile: The model's profile, whose roles the targets are built over.
        roots: Each root's library name in the session, by its alias `scalar_x82_<target>`.
        budget: The caller's allowance for the walks, views and transports.

    Returns:
        Each target's name and its proved fact, in the targets' order, retained in the caller's scope.

    Raises:
        LibError: `NO_MATCH` for a missing root; `SHAPE` for another number of roots or a root that is neither an
            imported statement nor a checked theorem; what the session refuses, each prefixed with its obligation and
            stage. The nested transaction is discarded first: the caller's is as it was (G9).
    """
    var tx = d.transaction()
    var names = List[String]()
    var proved = List[Fact]()
    try:
        var targets = _model_targets(d, profile)
        var facts = _dag_model_roots(d, targets, roots)
        var environment = _dag_model_transport(d, model, profile, facts, budget)
        for i in range(len(targets)):
            var proof: Step
            try:
                proof = _dag_model_proof(d, model, facts[i], targets[i][1], environment, budget)
            except e:
                var failed = e.copy()
                failed.message = String("model obligation ", targets[i][0], ": ", e.message)
                raise failed^
            names.append(targets[i][0])
            proved.append(d.prove_step(String("scalar.model.proved.", targets[i][0]), proof))
    except e:
        tx.discard()
        raise e^
    var kept: List[Fact]
    try:
        kept = tx.commit(facts=proved).facts().copy()
    except e:
        # A refused adoption (`LIMIT`) leaves the scope open; any other refusal has discarded it.
        if e.kind == LibErrorKind.LIMIT:
            tx.discard()
        raise e^
    var result = List[Tuple[String, Fact]]()
    for i in range(len(names)):
        result.append((names[i], kept[i]))
    return result^
