# judgment_shell API

Import these names from `judgment_shell`; the public `judgment` package
re-exports the authoring names. L1 supplies typed errors, the head index,
term and type views, builders, and bounded printing. L2 supplies recipes,
execution, derived rules, labels, and claims. L3 adds matching,
metavariables, guards, supports, the theorem store, and law bundles. L4
supplies equality conversions and the checked engine protocol. The
design pages give the contracts.

Use the **Mojo / Python** tabs to select call signatures throughout the site.
Python imports these names from `judgment`. The
[API guide](../../guides/api.md#read-the-language-tabs) explains shared
descriptions, Python defaults, and overload availability.

Every structure and function works over one `Session`, passed explicitly.
Its handles (`Expr`, `TypeExpr`, `Step`, `Fact`, `Frame`, and the others)
name rows of that session's workspace and are valid while those rows are:
a handle of another session is refused with library `WRONG_KERNEL`, and a
stale one, such as a handle made inside a discarded transaction, with
`KERNEL`. A function with a `mut budget: Budget` argument charges that
caller-owned `termbank.Budget` for its traversals; the session's own
operations also charge the session's allowance. A failed session operation
leaves the session's rows as they were (G9); work already charged stays
charged.

## Proof authoring

The [Session guide](../guides/proof-authoring.md) describes the surface and
its runnable examples; the specification gives its
contracts and scope. Symbolic equality (`==`, `eq`) constructs an
expression, never a Boolean; `same_as` compares identity. A session's
`Snapshot` is a checked theory that `Session.open` starts from and
`Session.seal` extends.

<!-- api: src/judgment_shell/ws_session.mojo Session -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo Snapshot -->

<!-- api: src/judgment_shell/_ws_rows.mojo TypeExpr -->

<!-- api: src/judgment_shell/_ws_handles.mojo Expr -->

<!-- api: src/judgment_shell/_ws_handles.mojo Frame -->

<!-- api: src/judgment_shell/_ws_handles.mojo Step -->

<!-- api: src/judgment_shell/_ws_handles.mojo Fact -->

<!-- api: src/judgment_shell/_ws_handles.mojo Declaration -->

<!-- api: src/judgment_shell/_ws_details.mojo Dependency -->

<!-- api: src/judgment_shell/_dag_proof.mojo Proof -->

<!-- api: src/judgment_shell/_dag_proof_state.mojo Goal -->

<!-- api: src/judgment_shell/_dag_proof_rules.mojo Focus -->

<!-- api: src/judgment_shell/_dag_proof.mojo Calculation -->

<!-- api: src/judgment_shell/_dag_proof_tactics.mojo Checkpoint -->

<!-- api: src/judgment_shell/_dag_proof_rules.mojo Suggestion -->

<!-- api: src/judgment_shell/_dag_proof_rules.mojo Transformation -->

<!-- api: src/judgment_shell/_ws_transactions.mojo TheorySnapshot -->

<!-- api: src/judgment_shell/_ws_transactions.mojo Transaction -->

<!-- api: src/judgment_shell/_ws_transactions.mojo Retained -->

<!-- api: src/judgment_shell/_ws_handles.mojo Subset -->

<!-- api: src/judgment_shell/_dag_proof_rules.mojo BinderFocus -->

<!-- api: src/judgment_shell/_dag_public.mojo lambda_ -->

<!-- api: src/judgment_shell/_dag_proof_tactics.mojo Tactic -->

<!-- api: src/judgment_shell/_dag_proof_tactics.mojo Tactics -->

<!-- api: src/judgment_shell/tactic_status.mojo TacticStatus -->

<!-- api: src/judgment_shell/_dag_proof_tactics.mojo TacticReport -->

<!-- api: src/judgment_shell/_dag_constants.mojo Constant -->

<!-- api: src/judgment_shell/_dag_constants.mojo ConstantBuilder -->

<!-- api: src/judgment_shell/_ws_handles.mojo Specification -->

<!-- api: src/judgment_shell/_ws_handles.mojo TypeConstructor -->

<!-- api: src/judgment_shell/_ws_handles.mojo Class -->

<!-- api: src/judgment_shell/_ws_handles.mojo ClassBuilder -->

<!-- api: src/judgment_shell/_ws_handles.mojo InstanceDefinitionBuilder -->

<!-- api: src/judgment_shell/_ws_handles.mojo SubsetBuilder -->

<!-- api: src/judgment_shell/tactic_data.mojo TacticData -->

<!-- api: src/judgment_shell/tactic_data.mojo ExprData -->

<!-- api: src/judgment_shell/tactic_data.mojo TypeData -->

<!-- api: src/judgment_shell/tactic_data.mojo GoalData -->

<!-- api: src/judgment_shell/tactic_data.mojo Candidate -->

<!-- api: src/judgment_shell/stop.mojo StopSignal -->

<!-- api: src/judgment_shell/_dag_refinement.mojo ProofRecipe -->

<!-- api: src/judgment_shell/_dag_proof.mojo Refinement -->

<!-- api: src/judgment_shell/_dag_refinement.mojo recipe -->

<!-- api: src/judgment_shell/_dag_refinement.mojo hole -->

<!-- api: src/judgment_shell/_ws_handles.mojo Definition -->

<!-- api: src/judgment_shell/_dag_authoring_builders.mojo DefinitionBuilder -->

<!-- api: src/judgment_shell/_dag_arithmetic.mojo Arithmetic -->

<!-- api: src/judgment_shell/_dag_arithmetic.mojo ArithmeticLaws -->

<!-- api: src/judgment_shell/_dag_authoring_builders.mojo AxiomBuilder -->

<!-- api: src/judgment_shell/_dag_public.mojo arrow -->

<!-- api: src/judgment_shell/_dag_public.mojo eq -->

<!-- api: src/judgment_shell/_ws_handles.mojo implies -->

<!-- api: src/judgment_shell/_dag_public.mojo not_ -->

<!-- api: src/judgment_shell/_dag_public.mojo iff -->

<!-- api: src/judgment_shell/_ws_handles.mojo forall -->

<!-- api: src/judgment_shell/_dag_public.mojo exists -->

## Theorem imports and exports

A session over a bank snapshot imports a library's theorems through a
`TheoremSource`, which declares them as one layer over the session's theory,
and exports a proven theorem as a bank-independent closure of rows, which a
library's change replays and rechecks in full. `export` takes a theorem
name (`valid_theorem_name`, Definition L-3a of the
[library theory](../../store/theory/library.md)) or a canonical name
`judgment.stmt.<sid>`.
A `NODE` row's head reference is always a head; elsewhere a `REF_CORE`
declaration operand is a declaration's id.

<!-- api: src/judgment_shell/_ws_snapshots.mojo TheoremIdentity -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo TheoremSource -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo ImportBase -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo ImportedLayer -->

`snapshot_rows` reads a sealed snapshot's rows for the Store's
`LibraryChange.add_snapshot`: an immutable view of exactly the snapshot's
verified prefix, with its profile, its core and profile extent and its
profile axioms. Nothing writable is reachable from it, and the public
`judgment` facade does not export it.

<!-- api: src/judgment_shell/_ws_snapshots.mojo SnapshotRows -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo snapshot_rows -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo TheoremExport -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo ExportRow -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo ExportImport -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo export_ref -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo valid_theorem_name -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo REF_OWN -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo REF_IMPORT -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo REF_PROFILE -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo REF_CORE -->

## Errors

A library failure has its own `LibErrorKind`. A refusal received from the
kernel has kind `KERNEL`, keeps the original message, and carries the
kernel's kind in `kernel_kind`. A `KernelError` converts implicitly, so
library code calls the kernel directly inside a `raises LibError` function;
plain `Error` does not convert. `from_refusal` wraps a stateless checker's
`Refusal` as `KERNEL` and keeps the structured value in `refusal`, as the
program below shows.

<!-- example: docs/examples/library/errors.mojo -->

<!-- api: src/judgment_shell/errors.mojo LibErrorKind -->

<!-- api: src/judgment_shell/errors.mojo LibError -->

<!-- api: src/judgment_shell/errors.mojo from_refusal -->

## Head index

`HeadIndex(session, budget)` resolves constant and type-constructor heads to
the declarations they name, in the session's theory as it stands when the
index is built; construction charges one unit. `declaration(session, head)`
returns the declaration, or `None` for an unknown head or one outside that
theory. The index does not follow later declarations: build a new one after
extending the session, as the example does. `view`, `type_view`, and `show`
accept an index, and also work without one.

<!-- example: docs/examples/library/heads.mojo -->

<!-- api: src/judgment_shell/_dag_views.mojo HeadIndex -->

## Term and type views

`view` returns one `TermView`; `type_view` returns one `TypeView`. Compare
`kind()` with the struct's named tags, then call the corresponding accessor;
another variant's accessor raises `SHAPE`.

| View tag | Accessor | Payload |
|---|---|---|
| `TermView.CONSTANT` | `constant()` | the constant's head and its type arguments |
| `TermView.APPLY` | `apply()` | the function and its term arguments |
| `TermView.LAMBDA` | `lambda_()` | the binder's type and a display hint |
| `TermView.LET` | `let_()` | the bound value's type |
| `TermView.LOCAL` | `local()` | the local |
| `TermView.LITERAL` | `literal()` | the literal kind's declaration and the value, if it reads one |
| `TypeView.VARIABLE` | `variable()` | the name and the sort's classes |
| `TypeView.ARROW` | `arrow()` | the domain and the codomain |
| `TypeView.CONSTRUCTOR` | `constructor()` | the constructor's head and its type arguments |

A view shows one layer. It charges one unit, plus one per child it exposes,
whatever the term's size. Each child is an ordinary session handle. A
constant applied to term arguments is an application of its instance
`c[τ̄]`, and ACU spines keep their flat, canonical argument order. A lambda's
display hint is `x`: the bound variable's name is not stored.

`open_binder` fixes a variable under the given frame, distinct from the
variables the session records there
(L1.6), and returns the
new frame, the variable, and the body instantiated at it; a name the session
already used, or one that begins with `·`, is `SHAPE`. `let_value` reads a
let-expression's bound value. `expr_type` reads an expression's type.

<!-- example: docs/examples/library/views.mojo -->

<!-- api: src/judgment_shell/_dag_views.mojo TermView -->

<!-- api: src/judgment_shell/_dag_views.mojo TypeView -->

<!-- api: src/judgment_shell/_dag_public.mojo view -->

<!-- api: src/judgment_shell/_dag_public.mojo type_view -->

<!-- api: src/judgment_shell/_dag_views.mojo open_binder -->

<!-- api: src/judgment_shell/_dag_views.mojo let_value -->

## Structural inspection

`inspect_expr` and `inspect_type` return one structural layer as `ExprView`
and `TypeExprView` value records. Compare each record's `kind` field with
its named tags before reading the corresponding fields. Expression and type
handles in these records still belong to their owning session.

`inspect_dag` returns `DagNode` records in deterministic postorder, emitting
shared expressions once and the root last. It descends through applications;
lambda and let expressions are leaves. Work is bounded by `budget`, and a
positive `max_nodes` also limits the number of unique nodes returned.

<!-- api: src/judgment_shell/_dag_views.mojo ExprView -->

<!-- api: src/judgment_shell/_dag_views.mojo TypeExprView -->

<!-- api: src/judgment_shell/_dag_views.mojo DagNode -->

<!-- api: src/judgment_shell/_dag_views.mojo inspect_expr -->

<!-- api: src/judgment_shell/_dag_views.mojo inspect_type -->

<!-- api: src/judgment_shell/_dag_views.mojo inspect_dag -->

## Proposition and term builders

`Props(session)` and `Terms(session)` build expressions in one session.
`Props` constructs the core connectives, equality, and quantifiers; binary
`imp`, `or_`, and `and_` keep the nesting the caller supplies.
`all_([a, b, c], budget)` gives `a ∧ (b ∧ c)` and `any_` gives
`a ∨ (b ∨ c)`; empty lists give `True` and `False`, and a singleton gives
its element. Every element is validated, and a non-proposition raises
`SHAPE`.

`Terms` builds type variables, constants by name at type arguments,
applications, lambdas, and integer and rational literals of a registered
literal kind. Application includes beta reduction and ACU normalization.

<!-- example: docs/examples/library/builders.mojo -->

<!-- api: src/judgment_shell/_dag_builders.mojo Props -->

<!-- api: src/judgment_shell/_dag_builders.mojo Terms -->

## Debug printer

`show(session, e, budget, max_nodes=10000)` renders diagnostic text. Core
logic uses its usual symbols, connectives infix and prefix; binders are
named `x0`, `x1`, … in traversal order; a local prints as `v0`, `v1`, … by
its first occurrence in the printout, whatever its name; literals print by
value. A non-core declaration prints as its name and the session's
declaration index
(`name#42`), so same-named declarations differ; these labels are stable
within the session, not a serialization. `max_nodes` bounds the nodes
displayed, the rest replaced by `…`; exhausting the budget raises `LIMIT`,
never a truncated success. The printer writes nothing to the session.

<!-- example: docs/examples/library/show.mojo -->

<!-- api: src/judgment_shell/_dag_show.mojo show -->

## Recipes and registries

A `Recipe(session)` is untrusted data for one session: `add` appends a
`RecipeStep` and returns its `RecipeStepRef`, and the caller assigns
`recipe.root`. A step refers only to earlier steps. A recipe is not
evidence; its handles stay valid while their rows do.

A `RecipeStep` is one of seven forms: `rule`, `theorem`, `cite`, `stored`,
`derived`, `certificate`, and `search`. An `Operand` is one of ten:
`step`, `term`, `type_`, `decl`, `local`, `hyp`, `context`, `decls`,
`position`, and `positions`. A term is an `Expr`, a type a `TypeExpr`, a
stored judgment a `Step`, and a declaration operand a `Fact`; a local, a
hypothesis, and a context are each a `Frame`, a fix frame standing for its
variable and an assume frame for its hypothesis. `decls` lists the defined
constants a conversion may unfold. Each value holds one form of a closed
sum (`RecipeStepForm`, `RecipeOperandForm`), which `form()` borrows;
`kind()` derives the numeric tag from the form, and the checked
`as_<form>()` accessors raise `SHAPE` for the wrong variant. An
`OperandVisitor`, one method per form, reads an operand through
`visit_operand`. A rule step's operands follow the checker's `rule_layout`.

`FactTable(session).add(frame, proposition, recipe)` stores a provisional
fact and returns a table-local `FactId`; its advertised frame and
proposition are checked when it is cited. `inspect` validates and copies one
fact as a `FactSnapshot` without expanding its citations.

`ExpanderRegistry` maps derived-rule names and certificate kinds, in
separate namespaces, to `RecipeExpander` callbacks with a determinism flag;
`register_derived_versioned` and `register_certificate_versioned` also
record a persistence version, and `inspect` returns an `ExpanderInfo`. A
duplicate name raises `FORMAT`. `EngineRegistry` maps engine names to
`RecipeEngine` callbacks. Both callbacks return a recipe, which execution
checks like any other.

`Recipe.is_closed(facts, expanders, budget)` walks every step and cited fact
iteratively. It returns `False` for a `search` step or a nondeterministic
expander; invalid roots, references, and citation cycles raise `FORMAT`, and
unknown expanders `UNSUPPORTED`.

`run_persistent` executes a closed recipe for persistence: it refuses
`search` steps and unversioned or nondeterministic expanders at any depth
before calling any expander, and returns the result with every expander it
actually used.

<!-- api: src/judgment_shell/_dag_public.mojo run_persistent -->

<!-- api: src/judgment_shell/_dag_recipes.mojo RecipeStep -->

<!-- api: src/judgment_shell/_dag_recipes.mojo RecipeStepRef -->

<!-- api: src/judgment_shell/_dag_recipes.mojo FactId -->

<!-- api: src/judgment_shell/_dag_recipes.mojo Operand -->

<!-- api: src/judgment_shell/_dag_recipes.mojo RecipeOperandForm -->

<!-- api: src/judgment_shell/_dag_recipes.mojo OperandVisitor -->

<!-- api: src/judgment_shell/_dag_recipes.mojo visit_operand -->

<!-- api: src/judgment_shell/_dag_recipes.mojo TermArg -->

<!-- api: src/judgment_shell/_dag_recipes.mojo TypeArg -->

<!-- api: src/judgment_shell/_dag_recipes.mojo DeclArg -->

<!-- api: src/judgment_shell/_dag_recipes.mojo LocalArg -->

<!-- api: src/judgment_shell/_dag_recipes.mojo HypArg -->

<!-- api: src/judgment_shell/_dag_recipes.mojo ContextArg -->

<!-- api: src/judgment_shell/_dag_recipes.mojo DeclList -->

<!-- api: src/judgment_shell/_dag_recipes.mojo TermPath -->

<!-- api: src/judgment_shell/_dag_recipes.mojo TermPaths -->

<!-- api: src/judgment_shell/_dag_recipes.mojo RecipeStepForm -->

<!-- api: src/judgment_shell/_dag_recipes.mojo RuleStep -->

<!-- api: src/judgment_shell/_dag_recipes.mojo TheoremStep -->

<!-- api: src/judgment_shell/_dag_recipes.mojo CiteStep -->

<!-- api: src/judgment_shell/_dag_recipes.mojo StoredStep -->

<!-- api: src/judgment_shell/_dag_recipes.mojo DerivedStep -->

<!-- api: src/judgment_shell/_dag_recipes.mojo CertificateStep -->

<!-- api: src/judgment_shell/_dag_recipes.mojo SearchStep -->

<!-- api: src/judgment_shell/_dag_recipes.mojo Recipe -->

<!-- api: src/judgment_shell/_dag_recipes.mojo FactTable -->

<!-- api: src/judgment_shell/_dag_recipes.mojo FactSnapshot -->

<!-- api: src/judgment_shell/_dag_recipes.mojo ExpanderInfo -->

<!-- api: src/judgment_shell/_dag_recipes.mojo RecipeExpander -->

<!-- api: src/judgment_shell/_dag_recipes.mojo RecipeEngine -->

<!-- api: src/judgment_shell/_dag_recipes.mojo ExpanderRegistry -->

<!-- api: src/judgment_shell/_dag_recipes.mojo EngineRegistry -->

## Recipe execution

`run` executes a recipe through the session's checked operations, step by
step and iteratively, with citations memoized within one call. A rule step
names its checker rule by `RuleTag` and is dispatched to the session's
method for it; rules with no session counterpart are `UNSUPPORTED`.
Citations, certificates, and searches must prove exactly their advertised
proposition at their advertised frame. Execution is atomic: a run opens a
nested transaction, commits it with the root's step retained on success,
and discards it on failure, so a failed run leaves no rows. A failure
(`RunFailure`) names the first failing outer step and keeps the original
library error. A successful `RunResult` holds the root's checked step and
the number of completed steps. To keep the result as a theorem, declare it
with `Session.prove_step`.

<!-- example: docs/examples/library/recipes.mojo -->

<!-- api: src/judgment_shell/_dag_run.mojo RunResult -->

<!-- api: src/judgment_shell/_dag_run.mojo RunFailure -->

<!-- api: src/judgment_shell/_dag_public.mojo run -->

## Derived rules

Derived rules compose the session's checked rules and return checked steps.
`register_derived_rules(registry, budget)` installs their 26 recipe forms,
deterministic and at version `1`, each expanded by the same helper as the
direct function; registration fails with `FORMAT` on a name already
registered and leaves the registry unchanged. The recipe names are the
functions' names, and `connective_laws.<field>` for the eight connective
laws.

`congruence` selects one occurrence of an equality's left side; `rewrite`
selects several nonoverlapping occurrences in a proved proposition. Paths
index the canonical syntax: a constant's type arguments occupy slots but
cannot be selected, a nonconstant application has its function in slot 0,
and a lambda's body is reached through the lambda. The empty path selects
the root.

`exists_elim` discharges a witness's assumption frame and its fix frame;
the result cannot mention the witness. `classical_cases` and
`by_contradiction` require an explicit excluded-middle fact, which remains a
dependency, and `funext_of` an explicit extensionality fact.
`equal_of_iff` uses the core's propositional-extensionality axiom.
`apply_theorem` instantiates a fact and eliminates its leading implications
with the supplied evidence. `guarded_export` discharges assumption frames
into one guarded implication.

`connective_laws` proves eight universally quantified biconditionals for
conjunction and disjunction associativity, commutativity, idempotence, and
right units. They are constructive: they depend on the core `iff`
definition and no profile axiom.

Invalid shapes or paths raise `SHAPE`, malformed recipe operands `FORMAT`,
and kernel refusals keep their kind under `KERNEL`. The complete
signatures are in the L2.3 design.

<!-- example: docs/examples/library/derived.mojo -->

<!-- api: src/judgment_shell/_dag_derived.mojo move_to -->

<!-- api: src/judgment_shell/_dag_public.mojo chain -->

<!-- api: src/judgment_shell/_dag_derived.mojo congruence -->

<!-- api: src/judgment_shell/_dag_public.mojo rewrite -->

<!-- api: src/judgment_shell/_dag_derived.mojo apply_theorem -->

<!-- api: src/judgment_shell/_dag_derived.mojo exists_intro -->

<!-- api: src/judgment_shell/_dag_derived.mojo exists_elim -->

<!-- api: src/judgment_shell/_dag_derived.mojo iff_intro -->

<!-- api: src/judgment_shell/_dag_derived.mojo iff_left -->

<!-- api: src/judgment_shell/_dag_derived.mojo iff_right -->

<!-- api: src/judgment_shell/_dag_derived.mojo not_intro -->

<!-- api: src/judgment_shell/_dag_public.mojo contradiction -->

<!-- api: src/judgment_shell/_dag_public.mojo cases -->

<!-- api: src/judgment_shell/_dag_derived.mojo classical_cases -->

<!-- api: src/judgment_shell/_dag_derived.mojo by_contradiction -->

<!-- api: src/judgment_shell/_dag_derived.mojo equal_of_iff -->

<!-- api: src/judgment_shell/_dag_derived.mojo funext_of -->

<!-- api: src/judgment_shell/_dag_derived.mojo guarded_export -->

<!-- api: src/judgment_shell/_dag_connective_laws.mojo ConnectiveLaws -->

<!-- api: src/judgment_shell/_dag_connective_laws.mojo connective_laws -->

<!-- api: src/judgment_shell/_dag_public.mojo register_derived_rules -->

## Evidence labels and external claims

`label(session, claims, step, budget)` describes what a step rests on: the
classes of the declarations it depends on, read from the step's
dependencies (`Step.dependencies`), each declaration classified from the
provenance the session records, `CORE` for the core's propositional
extensionality and `UNCLASSIFIED` for an ordinary axiom; and its external
claims. An axiom is `PROFILE_AXIOM` only when it was declared with
`Session.profile_axiom`, as Scalar's axioms and the classical principles
are, or when the snapshot the session was opened over lists it as a
profile axiom: a seal lists the sealed session's, and the Store's
`Library.snapshot` and `profile_snapshot` list the profile's classical
principles. The class goes with the declaration through rollbacks,
transactions, forks, merges, and seals. `label_unchecked()` returns an `UNCHECKED` marker without reading
anything; its empty lists mean unknown, not dependency-free. Labels are
descriptive metadata; the checked step remains the authority.

An external claim is an assumption a decider vouches for, with its query,
decider, and version. `assume_claim(session, table, frame, proposition,
query, decider, version, budget)` assumes the proposition and registers the
claim on the assumption frame. Claims are keyed by frame and decider: one
proposition assumed twice over one frame is one frame, which can carry one
claim of each decider, and the same decider with another query or version is
`FORMAT`. A step that uses the hypothesis carries its claims, and `label`
adds `EXTERNAL` with one attachment per claim.
`export_claims(session, table, step, frames, budget)` discharges the frames
and records which implications of the result are claimed guards;
`discharge(session, table, guarded, proof, budget)` proves the outermost
guard and keeps the deeper ones. The example then discharges the claim with
an axiom, so the final label names no claim.

The associations are keyed by the result's proof row and are untrusted
metadata, never evidence. A rollback, checkout, or discard that drops the
row drops its association, and so does a transaction's commit: a step
exported inside a transaction loses its exported guards when the
transaction commits. Export after the commit to keep them. Conflicting
registrations raise `FORMAT`, a mismatched claim proposition `SHAPE`.

<!-- example: docs/examples/library/labels.mojo -->

`DependencyClass` and `EvidenceLevel` are closed native values. Use their
named constants, or validate an external byte with `from_code`, which returns
a typed `Result`. The legacy numeric constructors raise `LibErrorKind.SHAPE`
for unknown codes. Read a native value's stable byte with `code()`; the old
writable `code` field is no longer part of the native API. Category codes
0–10, level codes 0–1, and their display names are unchanged (E-1 and E-2).

The C value encoding still carries one byte. Python and prebuilt Mojo clients
retain their existing `.code` transport fields and constants; these records
are not validated native values. Core decoding checks the byte independently,
including after a client mutates it. The Mojo transport formatter remains
total and displays `UNKNOWN` for invalid bytes; that text does not validate
the record. Native evidence labels remain descriptions, never proof evidence.

<!-- api: src/judgment_shell/dependency_class.mojo DependencyClass -->

<!-- api: src/judgment_shell/dependency_class.mojo EvidenceLevel -->

<!-- api: src/judgment_shell/_dag_labels.mojo EvidenceLabel -->

<!-- api: src/judgment_shell/_dag_labels.mojo label -->

<!-- api: src/judgment_shell/_dag_labels.mojo label_unchecked -->

<!-- api: src/judgment_shell/_dag_protocol_records.mojo ExternalClaim -->

<!-- api: src/judgment_shell/_dag_claims.mojo ClaimTable -->

`claims.inspect(session, step, budget)` returns a `ClaimSnapshot` of the
step's statement and its exact `ClaimAttachment`s. `claims.restore(session,
step, snapshot, budget)` puts the associations back on a step with the same
statement, after validating them; an identical restoration is harmless, and
a conflicting one is refused. Restoration never infers an association from
an equal proposition. See the
persistence interfaces.

<!-- api: src/judgment_shell/_ws_handles.mojo ClaimAttachment -->

<!-- api: src/judgment_shell/_dag_claims.mojo ClaimSnapshot -->

<!-- api: src/judgment_shell/_dag_claims.mojo assume_claim -->

<!-- api: src/judgment_shell/_dag_claims.mojo export_claims -->

<!-- api: src/judgment_shell/_dag_claims.mojo discharge -->

## Matching and metavariables

`match_terms` returns deterministic simultaneous term and type assignments,
each verified by rebuilding the pattern with the session's substitution and
comparing it with the target. Pattern variables are session variables,
normally fixed with `fix`; every other local is rigid. Matching supports
first-order ACU matching with units, binds a sorted type variable only to
an admissible type, and never splits a literal arithmetically. Results are
ordered, duplicate-free, and capped by `limit`; the budget bounds the
partition search.

`MetaStore` represents each placeholder by a variable fixed under its frame;
an assignment must lie under that frame. Assignments are acyclic, failures
leave the assignments and the trail unchanged, and undo restores the exact
trail. `instantiate` expands assigned placeholders and leaves unassigned
ones as variables.

<!-- api: src/judgment_shell/_dag_matching.mojo Pattern -->

<!-- api: src/judgment_shell/_dag_matching.mojo Match -->

<!-- api: src/judgment_shell/_dag_matching.mojo match_terms -->

<!-- api: src/judgment_shell/_dag_metavars.mojo MetaId -->

<!-- api: src/judgment_shell/_dag_metavars.mojo MetaStore -->

<!-- api: src/judgment_shell/_dag_metavars.mojo instantiate -->

## Definition transport

`replace_definitions` rewrites a term using an explicit list of constants
and checked equations, preserving binder scope, and returns a checked
`Equality`. Optional eta contraction requires an explicit extensionality
fact. The helper performs no name lookup or declaration. Scalar's model and
class adapters supply their own equation lists.

<!-- api: src/judgment_shell/_dag_transport.mojo replace_definitions -->

`unfold_definition` proves the equality of a term with its unfolding by one
supplied definition.

<!-- api: src/judgment_shell/_dag_transport.mojo unfold_definition -->

## Choice conditionals

`conditional_body` constructs a conditional from a caller-supplied
polymorphic choice operator. `conditional_branch` proves either branch law,
`ite True x y = x` or `ite False x y = y`, from an explicit choice law.
These helpers declare no axioms and perform no name lookup.

<!-- api: src/judgment_shell/_dag_conditionals.mojo conditional_body -->

<!-- api: src/judgment_shell/_dag_conditionals.mojo conditional_branch -->

## Guards and supports

`decide_proposition(session, frame, proposition, facts, budget)` returns
checked evidence for a proposition or its negation, or `None` when unknown.
It recognizes supplied facts, `True`, `False`, reflexive equality, and the
connectives `¬`, `∧`, and `∨`; other propositions remain opaque. Every
supplied fact is moved into the requested frame before any shortcut, so it
is validated even when unused, and a fact matches a leaf by conversion
without unfolding. Optional `definitions` and `replacements` allow
unfolding and equation replacement at opaque leaves; no declaration name
decides what unfolds.

`simplify_proposition` uses that decision to prove an equality with a truth
value, or removes a top-level `True` from a conjunction or `False` from a
disjunction. It is a local step: callers such as an `EqualityWalker`
control traversal.

<!-- api: src/judgment_shell/_dag_propositions.mojo PropositionDecision -->

<!-- api: src/judgment_shell/_dag_propositions.mojo decide_proposition -->

<!-- api: src/judgment_shell/_dag_propositions.mojo simplify_proposition -->

A `Guard` keeps its factorization in a flat arena. `meaning` builds its
proposition, and `normalize` returns the normal form with constructive
implications in both directions. Conjuncts and disjuncts are ordered by the
structural term order.

Support buckets check exact witness statements before retaining a bounded
antichain. Eviction drops whole entries; it never weakens an obligation set.
Activation accepts checked evidence for immediate children or the whole
guard, including a whole disjunction with neither disjunct known.

<!-- api: src/judgment_shell/_dag_guards.mojo Guard -->

<!-- api: src/judgment_shell/_dag_guards.mojo GuardProofs -->

<!-- api: src/judgment_shell/_dag_guards.mojo meaning -->

<!-- api: src/judgment_shell/_dag_guards.mojo normalize -->

<!-- api: src/judgment_shell/_dag_supports.mojo SupportEntry -->

<!-- api: src/judgment_shell/_dag_supports.mojo SupportBucket -->

<!-- api: src/judgment_shell/_dag_supports.mojo Activation -->

## Theorem store and discrimination index

`TheoremStore` reads records from facts, axioms or theorems used as stated:
the leading universals are opened at fresh variables, the first implication
is the guard, normalized constructively, and the conclusion's left side,
for an equation, is the index key. `get` returns a record's variables for
matching; `instantiate` is the session's `use` of the fact at the given
type and term arguments; `apply` also discharges the guard with evidence in
the requested frame. A store made with a `ClaimTable` carries the exported
claim guards of the optional source step a record was registered with.

`DiscriminationIndex` and the store's `candidates` return a sorted,
duplicate-free, conservative superset of the matching records: pattern
variables, type variables, and ACU-headed nodes match any subtree, and
literal payloads are not keyed. Check candidates with `match_terms`.

<!-- example: docs/examples/library/store.mojo -->

<!-- api: src/judgment_shell/_theorem_ids.mojo TheoremId -->

<!-- api: src/judgment_shell/_dag_store.mojo GuardedTheorem -->

<!-- api: src/judgment_shell/_dag_store.mojo TheoremStore -->

<!-- api: src/judgment_shell/_dag_index.mojo DiscriminationIndex -->

## Law bundles

Bundles name constant instances and law facts. Standard schemas build
expected types and complete propositions in the session, including domain
guards and class instantiations. The specification
lists every slot and the canonical class-library mapping. Schema callbacks,
name matching, traversal, and construction share the caller's budget.

<!-- api: src/judgment_shell/_dag_bundle_records.mojo LawBundle -->

<!-- api: src/judgment_shell/_dag_bundle_records.mojo TypePattern -->

<!-- api: src/judgment_shell/_dag_bundle_records.mojo StatementPattern -->

<!-- api: src/judgment_shell/_dag_bundle_records.mojo BundleSchema -->

<!-- api: src/judgment_shell/_dag_bundles.mojo schemas -->

<!-- api: src/judgment_shell/_dag_bundles.mojo validate -->

<!-- api: src/judgment_shell/_dag_bundles.mojo bundle_from_instance -->

<!-- api: src/judgment_shell/_dag_bundle_records.mojo TypePatternBuilder -->

<!-- api: src/judgment_shell/_dag_bundle_records.mojo StatementPatternBuilder -->

## Equality conversions

Conversion components return checked equality proofs and explicit guards.
A result's proof is validated against the actual input and frame before it
is used: the input's free locals must lie on the frame's chain, and the
statement must be the advertised guarded equality. `UnderBinder` closes a
body guard universally. `Repeat` stops at a validated fixed point or raises
`LIMIT`; it never returns a partial result on exhaustion. `RewriteWith`
copies one record of a `TheoremStore` into a store of its own.

<!-- example: docs/examples/library/engines.mojo -->

<!-- api: src/judgment_shell/_dag_conversion_core.mojo Converted -->

<!-- api: src/judgment_shell/_dag_conversion_core.mojo Conversion -->

<!-- api: src/judgment_shell/_dag_conversions.mojo Then -->

<!-- api: src/judgment_shell/_dag_conversions.mojo OrElse -->

<!-- api: src/judgment_shell/_dag_conversions.mojo Try -->

<!-- api: src/judgment_shell/_dag_conversions.mojo Repeat -->

<!-- api: src/judgment_shell/_dag_conversions.mojo UnderHead -->

<!-- api: src/judgment_shell/_dag_conversions.mojo UnderBinder -->

<!-- api: src/judgment_shell/_dag_conversions.mojo RewriteWith -->

## Engine protocol

`query_view` creates a `QueryView` over the session's theory as it stands,
together with the caller's theorem store, fact table, law bundles, and
registries. A query can also select an explicit captured theory. Engines pass
`view.theory(d, budget)` to inspection and use the returned typed handles for
declaration lookup. Fact reads execute and check
their citations; bundle reads copy validated handles for an engine to check
against its required schema. `run_one` validates the event, descriptor,
goals, claims, and every candidate's recipe, which runs atomically through
`run` and must prove its advertised proposition at its advertised frame. A
goal's allowance caps the shared budget, while unused outer allowance
remains available.

`engine_recipe` adapts a protocol engine to a `RecipeEngine` callback: it
returns a one-step recipe whose root is the matching evidence candidate's
checked step. Scheduling, policy selection, and publication remain the
caller's work. `TransformResult` is a protocol carrier; its factories check
ownership and its accessors check variants. The coordinator validates the
supplied proof's meaning before publishing an outcome. In particular, a
piecewise result requires checked coverage and a checked relation to the
piecewise expression; branch-local equalities alone are insufficient
(architecture-note §25.2).

<!-- api: src/judgment_shell/_dag_protocol_records.mojo Capability -->

<!-- api: src/judgment_shell/_dag_protocol_records.mojo EngineDescriptor -->

<!-- api: src/judgment_shell/_dag_protocol_records.mojo GoalRequest -->

<!-- api: src/judgment_shell/_dag_protocol_records.mojo EvidenceCandidate -->

<!-- api: src/judgment_shell/_dag_protocol_records.mojo ConversionCandidate -->

<!-- api: src/judgment_shell/_dag_protocol_records.mojo EngineEvent -->

<!-- api: src/judgment_shell/_dag_protocol_records.mojo EngineDelta -->

<!-- api: src/judgment_shell/_dag_protocol_records.mojo TransformResult -->

<!-- api: src/judgment_shell/_dag_query.mojo QueryView -->

<!-- api: src/judgment_shell/_dag_public.mojo query_view -->

<!-- api: src/judgment_shell/_dag_protocol.mojo Engine -->

<!-- api: src/judgment_shell/_dag_protocol.mojo run_one -->

<!-- api: src/judgment_shell/_dag_protocol.mojo engine_recipe -->


## Shared constructive folds and equality traversal

`conjunction` folds an ordered list of proofs into a right-associated
conjunction, using `True` for an empty list. `conjunct` projects one member
of a right-associated conjunction. `disjunction_elim` consumes a nonempty
disjunction with one implication per disjunct. `exists_elim_closed`
eliminates an existential with a closed universal implication.
`contradiction_convertible` derives `False` from `¬P` and a proposition
convertible to `P`.

<!-- api: src/judgment_shell/_dag_derived.mojo conjunction -->
<!-- api: src/judgment_shell/_dag_derived.mojo conjunct -->
<!-- api: src/judgment_shell/_dag_derived.mojo disjunction_elim -->
<!-- api: src/judgment_shell/_dag_derived.mojo exists_elim_closed -->
<!-- api: src/judgment_shell/_dag_derived.mojo contradiction_convertible -->

`Equality` retains both endpoints because canonical literal equality may
erase its equation syntax to `True`. Construct it with `equality`; every
composition operation also validates the advertised endpoints and evidence,
including reflexive shortcuts, which retain all proof dependencies.
`read_equality` requires equation-shaped syntax; callers must retain
endpoints separately if normalization can erase them.

<!-- api: src/judgment_shell/_dag_equalities.mojo Equality -->
<!-- api: src/judgment_shell/_dag_public.mojo equality -->
<!-- api: src/judgment_shell/_dag_equalities.mojo read_equality -->
<!-- api: src/judgment_shell/_dag_equalities.mojo reflexivity -->
<!-- api: src/judgment_shell/_dag_equalities.mojo symmetric -->
<!-- api: src/judgment_shell/_dag_equalities.mojo transitive -->
<!-- api: src/judgment_shell/_dag_equalities.mojo substitute -->
<!-- api: src/judgment_shell/_dag_equalities.mojo apply_equalities -->
<!-- api: src/judgment_shell/_dag_equalities.mojo abstract_equality -->

`walk_equalities` traverses a term iteratively with checked binder opening,
assembling a checked equality from an `EqualityWalker` policy, which supplies
entry replacements and application and binder handling. Every hook result
is validated before it is used. `functions=False` leaves function heads
unchanged. Traversal and reconstruction share the caller's budget.

<!-- api: src/judgment_shell/_dag_traversal.mojo EqualityWalker -->
<!-- api: src/judgment_shell/_dag_public.mojo walk_equalities -->

## ACU rearrangement at function types

A class-level ACU declaration does not apply at a function type (kernel
K2.9): there `(f ⊕ g)(x)` stays curried and `f ⊕ g` is not sorted, as in
Isabelle. A theorem proved where the declaration applies is stored in its
normal form at the type variable, so its instance at a function type can
reorder or renest the operands of the statement a client expects.
`function_acu_move` closes that gap by proof: it normalizes both statements
with the operators' laws at those types, under binders and inside curried
applications, and moves the step by the resulting equation when the normal
forms agree; it returns `None` otherwise. Proof authoring and Store article
realization call it before refusing a mismatch; it adds no trust, since
every step is a kernel rule. The law proofs (`AcuLaws`, `acu_normalize`,
`acu_merge`) are shared with Store's conversion elimination, which applies
the same laws in a theory without an ACU signature.

<!-- api: src/judgment_shell/_dag_function_acu.mojo function_acu_move -->
<!-- api: src/judgment_shell/_dag_acu_proofs.mojo AcuLaws -->
<!-- api: src/judgment_shell/_dag_acu_proofs.mojo acu_normalize -->
<!-- api: src/judgment_shell/_dag_acu_proofs.mojo acu_merge -->
<!-- api: src/judgment_shell/_dag_acu_proofs.mojo acu_split -->
<!-- api: src/judgment_shell/_dag_acu_proofs.mojo acu_law -->
<!-- api: src/judgment_shell/_dag_acu_proofs.mojo acu_congruence -->
<!-- api: src/judgment_shell/_dag_acu_proofs.mojo acu_right -->

## Selected syntax graphs

`syntax_dag` builds a bounded, read-only postorder graph of selected,
binder-free syntax. A `SyntaxSelector` chooses child slots or declines the
graph; the walker owns scheduling, memoization, capacity checks, and
ordered child indices. Duplicate nodes share rows, and repeated edges and
roots keep their order. A node is syntax, not an independently checked
term.

<!-- api: src/judgment_shell/_dag_syntax_dag.mojo SyntaxSelector -->
<!-- api: src/judgment_shell/_dag_syntax_dag.mojo SyntaxNode -->
<!-- api: src/judgment_shell/_dag_syntax_dag.mojo SyntaxDAG -->
<!-- api: src/judgment_shell/_dag_syntax_dag.mojo syntax_dag -->

## Additional session and checked exports

These exports serve Scalar, Store, and other clients that read a session's
declarations, rebuild syntax in another session over a shared snapshot, or
eliminate conversion steps.

`fresh_name(session, base)` returns the first of `base`, `base_1`,
`base_2`, … that the session has not used as a variable name; a base that
begins with `·` is reserved for the library's own variables and is
`SHAPE`. `transport_fix` fixes a new local on every call, under a reserved
name, so a transport binder never coincides with a session variable or
another call's binder.

<!-- api: src/judgment_shell/_dag_conversion_bindings.mojo AcuBinding -->

<!-- api: src/judgment_shell/_dag_conv_elim.mojo ConversionEliminator -->

<!-- api: src/judgment_shell/_dag_views.mojo DeclInfo -->

<!-- api: src/judgment_shell/_dag_conv_elim.mojo EliminationAcu -->

<!-- api: src/judgment_shell/_dag_conv_elim.mojo EliminationRational -->

<!-- api: src/judgment_shell/ws_fork.mojo ForkUnit -->

<!-- api: src/judgment_shell/ws_fork.mojo ForkProof -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo InterpretationScope -->

<!-- api: src/judgment_shell/_dag_conversion_bindings.mojo LiteralBinding -->

<!-- api: src/judgment_shell/_ws_snapshots.mojo ProfileMarker -->

<!-- api: src/judgment_shell/_dag_replay.mojo ReplaySyntax -->

<!-- api: src/judgment_shell/_dag_conversion_bindings.mojo acu_binding -->

<!-- api: src/judgment_shell/_ws_handles.mojo acu_constants -->

<!-- api: src/judgment_shell/_ws_handles.mojo acu_operators -->

<!-- api: src/judgment_shell/_dag_bundles.mojo acu_declaration -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo base_literal_kind -->

<!-- api: src/judgment_shell/_ws_handles.mojo compare -->

<!-- api: src/judgment_shell/_dag_derived.mojo conditional_branch_fast -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo constant_key -->

<!-- api: src/judgment_shell/_dag_views.mojo core_declarations -->

<!-- api: src/judgment_shell/_dag_public.mojo declarations -->

<!-- api: src/judgment_shell/_dag_conv_elim.mojo encode_rational -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo expr_type -->

<!-- api: src/judgment_shell/_dag_equalities.mojo expr_type_unchecked -->

<!-- api: src/judgment_shell/_dag_derived.mojo fresh_name -->

<!-- api: src/judgment_shell/_dag_conversion_bindings.mojo interpretation_members -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo let_ -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo literal_at -->

<!-- api: src/judgment_shell/_dag_conversion_bindings.mojo literal_binding -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo literal_identity -->

<!-- api: src/judgment_shell/_dag_views.mojo open_binder_at -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo rebuild_constant -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo rebuild_type -->

<!-- api: src/judgment_shell/_dag_conversion_bindings.mojo relation_endpoints -->

<!-- api: src/judgment_shell/_dag_replay.mojo replay_closed -->

<!-- api: src/judgment_shell/_dag_public.mojo replay_closed_eliminated -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo require_closed -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo require_scope -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo same_session -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo scoped_expression -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo scoped_type -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo shared_base -->

<!-- api: src/judgment_shell/_dag_derived.mojo step_part -->

<!-- api: src/judgment_shell/_dag_replay.mojo theorem_statement -->
<!-- api: src/judgment_shell/_dag_replay.mojo fact_statement_frame -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo transport_fix -->

<!-- api: src/judgment_shell/_dag_interpret_port.mojo type_constructor_identity -->

<!-- api: src/judgment_shell/_dag_views.mojo view_at -->
