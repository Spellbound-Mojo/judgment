# Writing proofs with Session

For a first introduction to formal proofs, follow the
[tutorial sequence](../../tutorials/index.md). This guide is the broader tour
to return to when you want to find a particular proof operation.

`Session` provides the implemented higher-level proof API. Import
it from `judgment`; the existing `judgment_shell` imports and kernel-facing
library interfaces remain available. This surface constructs typed symbolic expressions and
checks explicit proofs. Global mathematical assumptions require an explicit
`axiom` declaration or labeled `admit`; there is no automatic simplifier.

## Quick start

Follow these three complete programs in order. Each includes its command and
expected output. Run `pixi run build` once from the repository root to prepare
the library and its pinned dependencies, then use the commands beneath the
examples.

### 1. State a goal and supply its proof

Declare the statement with `theorem`, introduce its premise with `intro`, and
compose the facts needed by `exact`:

<!-- example: docs/examples/library/quick_start_goal.mojo -->

`right(h)` proves `Q`, `left(h)` proves `P`, and `conjoin` proves `Q & P`.
`finish()` checks the declared statement and registers `swap`, available later
as `s.fact("swap")`. The symbols `P` and `Q` are proposition constants;
declaring them asserts neither proposition. For arbitrary parameters, use a
[theorem header](#types-and-theorem-parameters), as in the calculation below.

Direct composition keeps this derivation in one `exact` call. When branches need
several steps of their own, use [`split` and named selection](#state-the-goal-first).

### 2. Rewrite only the part that changes

`==` constructs symbolic equality. Select a side with `lhs()` or `rhs()`, then
use `at` to identify a subexpression. Here the premise `P == Q` justifies changing
the second `P` beneath a negation:

<!-- example: docs/examples/library/targeted_rewrite.mojo -->

`occurrence=2` counts matching occurrences from one within the selected side.
Only that occurrence changes; the rewrite step needs no copy of the surrounding
formula. `to(Q, using=h)` states both the replacement and its reason. The shorter
`rw(h)` at the same focus takes the replacement from the equality fact.
`rfl()` closes the resulting equality of identical sides, and `finish()` returns
a proof of the original statement.

Use `change` for a definitionally equal presentation and `unfold` to expand a
chosen definition. Algebraic laws need explicit evidence with `to` or `rw`;
see the [rewrite guide](#rewrite-a-selected-occurrence) for selection details.
For exploratory steps, [save a checkpoint and retry](#retry-a-targeted-rewrite)
when a chosen occurrence does not lead to the proof you want.

### 3. Write a calculation with a reason for each step

A header declares arbitrary parameters and premises before `goal` fixes the
conclusion. Here `A` is an arbitrary type; the equality proof needs no arithmetic
structure or global axiom:

<!-- example: docs/examples/library/quick_start_calculation.mojo -->

Each `eq` gives the next expression and checked equality evidence. Keep the
intermediate expressions you want a reader to see; `label` supplies optional
text for the trace, while `using` supplies the actual reason. A calculation
returns evidence with `chain.finish()`. Pass that evidence to `proof.exact`,
then finish the enclosing theorem. Completion universally quantifies `a`, `b`,
and `c` and discharges the two written premises.

For a definitional step, use `chain.change(next, label="reason")`. The
[longer algebra example](#longer-algebra-with-named-subexpressions) expands a square
this way; its distribution and collection steps still cite explicit laws.

Continue with [algebra and its explicit law assumptions](#arithmetic-and-readable-algebra),
or [calculation steps proved later](#independent-equality-chains). An unfinished
step, including one marked `sorry`, still blocks completion.

## State the goal first

A named theorem records its expected conclusion before proof construction.
`intro` introduces an implication or negation premise, `split` returns the two
conjuncts or equivalence directions, and `exact` supplies evidence. `finish` checks every subgoal, reconstructs
the original statement, and only then registers the theorem's name. `lemma` has
the same semantics as `theorem`.

The second proof in this example uses the compact forward style: assume a
proposition, derive a fact, and finish with that fact. Forward completion exports
the actual dependency closure; goal-first completion preserves the exact declared
statement, including unused premises.

<!-- example: docs/examples/library/first_proof.mojo -->

After `split`, select the conjuncts by their structural names, `"left"` and
`"right"`, and keep a local handle for each branch you are proving. Selection
returns a handle to an existing obligation. Complete the theorem with the
original root's `finish()`.

`s.prop("P")` declares a proposition symbol; it does not assert `P`. A theorem
about these symbols concerns those declared constants. Use proof parameters for
statements about arbitrary propositions or values.

`s.true_()` and `s.false_()` construct logical propositions, distinct from Mojo
Booleans. `proof.truth()` supplies checked evidence of `True`; use
`proof.exact(proof.truth())` after introducing the premise of `P → True`.
The unused premise remains in the declared theorem. `false_elim(fact, target)`
derives a specified proposition only from visible checked evidence of `False`.

## Negation and equivalence

On a goal `~P`, `intro("hp")` supplies a scoped fact proving `P` and leaves
`False` to prove. `contradiction(negative, positive)` constructs checked `False`
evidence from matching facts for `~P` and `P`. It performs no search for either
fact. `use(negative, using=[positive])` also eliminates the negation; applying a
negative fact backward to a `False` goal exposes `P` as an explicit obligation.

On a goal `iff(P, Q)`, `split()` returns `P → Q` and `Q → P` in that order.
Select those directions by name with `proof.select("forward")` and
`proof.select("backward")`.
For an equivalence fact, `left(fact)` returns its forward implication and
`right(fact)` its reverse implication. Both directions remain required, including
a deferred one. Completion retains the original negation and equivalence syntax
and checks the corresponding constructive derived rules. The `intro` and `split`
tactic constructors support these connectives too.

<!-- example: docs/examples/library/logical_proofs.mojo -->

These operations unfold only the logical definition required by the chosen rule.
They do not add classical axioms, prove an arbitrary contradiction, or eliminate
double negation automatically.

## Types and theorem parameters

`s.declare_type("Point")` declares a particular opaque type. By contrast,
`proof.type_var("A")` introduces an arbitrary, rigid type parameter for that
proof. Two proofs declaring a parameter named `A` receive different identities.
The built-in proposition type is `s.prop_type()`, and `arrow(A, B)` constructs
a function type. These functions return `TypeExpr` values.

`s.symbol(name, kind)` declares a constant of a global type. `proof.var(name,
kind)` introduces an arbitrary term parameter; it can use the proof's type
parameters. `proof.prop(name)` is the corresponding shorthand for a proposition
parameter. `proof.vars("a b", kind)` and `proof.props("P Q")` return ordered
Lists, accessed by index in Mojo. Function expressions support calls such as
`f(a)` and `f(a, b)`; the kernel checks argument types.

Mojo can bind several names from a tuple expression. Use that syntax to keep
batch declarations compact:

```text
var values = proof.vars("a b", kind)
var a, b = values[0], values[1]
```

The batch still introduces both parameters atomically, in the written order.
The second line binds Mojo names to the returned expressions; it introduces no
additional proof parameters. The same pattern works with `props`, definition
headers, and axiom headers. Subsequent assignments omit `var` when those Mojo
names already exist.

Direct `var a, b = proof.vars("a b", kind)` is unsupported: Mojo cannot unpack
a `List`, even when its runtime length is two. Separate `proof.var` calls also
work, but each is a separate declaration; a later failure does not undo an earlier
successful one. The batch API preserves ordered parameters and atomic validation.

Start a header with `s.theorem(name)` or `s.lemma(name)`, add parameters and
`given` premises, then fix the body with `goal`. This example proves function
congruence using a selected argument rewrite:

<!-- example: docs/examples/library/typed_proof.mojo -->

`goal` freezes the header. Proof steps then operate on that body. `finish`
universally quantifies each term parameter and discharges each header premise,
in declaration order, retaining even unused parameters and premises. The exact
closed statement is fixed when `goal` succeeds and checked on completion.
Interleaving variables and premises preserves their nesting order.

`Fact.type_params()` retains the declared type parameter order, including unused
types. Printing a generic theorem prefixes its statement with `[A, ...]`.
`s.fact(name)` retains this metadata. Specialize a generic theorem with `use`
before supplying it to `exact`. `apply` and focused `rw` can infer unambiguous
arguments from the selected goal or occurrence and explicitly supplied premises.

Header names must be unique and cannot shadow visible session declarations.
`Prop` is reserved for the built-in type. A proof starts in the session theory
that exists at creation time; declare global types and constants before creating
proofs that use them. A failed header operation leaves it retryable.

Forward proofs also accept `type_var`, `var`, and `prop`; they use `assume` for
premises. Their completion generalizes the actual used term and hypothesis
dependencies, plus parameters still present in the authored statement even when
canonical computation erases them (such as the base of a zeroth power). Use a named theorem header and `given` when unused parameters or
premises must remain in the stated theorem.

## Quantified goals and witnesses

Use `proof.bound_var(name, kind)` for a variable that belongs to explicit
quantified syntax, then `forall(variable, body)` or `exists(variable, body)`.
These constructors return propositions. They add no theorem parameters,
assumptions, or evidence. In contrast, `proof.var` adds a header parameter that
completion universally quantifies automatically.

Create syntax variables after the header parameters they reference. Variables
created in the same selected context share a private construction context, so
nested formulas can mention several of them. Their creation order does not fix
their binding order. Every free syntax variable must be bound before a formula
can be used as a goal, premise, or evidence, including occurrences erased by
canonical computation. A template created before a later header variable or
introduction does not become part of that later proof context; create a new
template there when it needs to refer to the new local.

<!-- example: docs/examples/library/quantified_proof.mojo -->

`intro_var(name)` opens a universal goal and returns an arbitrary `Expr` fixed over the goal's frame.
The selected target becomes the instantiated body. `intro(name)` continues to
open an implication and return a `Fact`; separate methods keep both return types
explicit in Mojo. Introduction never changes the original theorem statement.
Completion retains explicit universal binders even when their variables are
unused in the proof.

When a leading universal quantifier only introduces an arbitrary parameter,
declare it once with `proof.var` in the header. This version of the same theorem
omits the explicit `forall` and its separate `intro_var` step:

<!-- example: docs/examples/library/compact_quantified_proof.mojo -->

`finish()` supplies the leading `∀x:A` from the header. The existential still
needs a syntax variable, a chosen witness, and evidence of its property. Keep
the explicit quantified form when opening a goal supplied by another theorem,
when the binder occurs inside another connective, or when teaching that proof
step. Both versions here conclude `[A] ⊢ ∀x:A. ∃y:A. y = x` without global axioms.

`witness(value)` opens an existential goal by selecting a correctly typed value
from the current context. It leaves the predicate at that value as a new proof
obligation. Supplying a witness does not prove that predicate. A syntax template,
a sibling branch's variable, or a later theory declaration cannot be used as a
witness. Even unused witnesses are checked for type and scope.

These steps compose with `intro`, `split`, `use`, `rw`, `change`, and `unfold`.
`sorry` still defers a goal and blocks completion; `resume` reactivates it.
Each introduction and witness step validates its instantiated body against a
kernel application before committing the new goal. `finish` reconstructs the
original statement using universal introduction and the existing constructive
existential derivation. Failed operations leave the selected goal, proof names,
and publication state unchanged; consumed work is not refunded.

An introduced variable may reuse its template's name. Remaining binders are
freshened when necessary to avoid capture, while the completed theorem retains
its original requested display. Sibling branches may independently use the same
name. Template names cannot shadow active parameters or session declarations;
quantifier construction rechecks the current namespace and free displayed atoms
so later declarations cannot make distinct expressions look identical.

`use` specializes outer universal quantifiers and implications; it preserves
existential conclusions. Occurrence selection can select a whole quantifier,
but its body remains opaque; open a universal goal before rewriting its body.

## Use an existential fact

`proof.obtain(existence, name="w")` opens checked existential evidence and returns
a pair: the fresh witness `Expr` and a `Fact` proving its property. The existing
goal remains the conclusion to prove. `property="hw"` also names the property's
assumption, so that `fact("hw")` finds it later, as a tactic needs. Use the witness and property in that goal
or its descendants, including targeted rewrites, theorem application, and further
`obtain` steps. For example, a witness of both predicates is also a witness of
the first:

<!-- example: docs/examples/library/obtaining_witnesses.mojo -->

`finish` discharges the property assumption and the witness through constructive
existential elimination. The final theorem states the original goal and adds no
axiom. The witness and its evidence cannot escape into an unrelated proof or a
sibling branch, even if computation erases a displayed occurrence. Nested obtains
close from the innermost scope outward.

Supply an existential `Fact` visible in the selected context. Specialize a generic
fact first with `use`; `obtain` does not infer its type arguments or premises.
Witness names must be fresh among active locals and visible declarations.
Remaining binders in the property and goal are renamed when necessary to avoid
capture; sibling branches may independently use the same witness name.

This operation requires an active declared goal. Forward proofs need a separate
continuation design to fix the conclusion before introducing the witness.
`sorry` and `resume` work inside an obtained scope; an open or deferred branch
still blocks completion. Failure preserves the selected goal and does not reserve
the witness name, while already consumed work remains spent.

## Named intermediate claims

`var step = proof.have("name", proposition)` creates a separate claim subgoal and
advances `proof` to a continuation with the same target. The returned `step` is a
`Proof` handle supporting the usual operations: `exact`, `intro`, `intro_var`,
`split`, `witness`, `obtain`, rewrites, and further `have` steps.

`step.fact()` supplies the claim as a local premise in the continuation and its
descendants. You can use it immediately in `exact`, `use`, a targeted rewrite,
or another claim, then return to prove the claim later. Its printed text includes
the name and `[claim] [local]`. This is kernel evidence under an additional local
hypothesis; it is not a closed proof of the claim and adds no global axiom.

<!-- example: docs/examples/library/intermediate_claims.mojo -->

The claim's own proof stays in the context from before its hypothesis was added.
It cannot cite itself or a later claim depending on it. Earlier claims may support
later ones, and the obligations may be solved in either order. Sibling branches
cannot use each other's claim premises, with one exception: one proposition
assumed twice in the same context is one hypothesis, so siblings in one context
that claim the same proposition share its premise. Each claim remains an
obligation of its own, and each name is found only in its own branch. Names are
fresh among active proof names and visible declarations; independent siblings
may reuse a name.

`fact()` always refers to the original claimed proposition, even after `step`
introduces binders, splits, or creates another claim. The handle returned by
`have` or `rewrite` retains this reference; subgoal handles returned by `split` do not. Handles
returned by `cases` retain their own branch assumptions through the same accessor. A solved
claim's reference remains a local premise. Call `finish()` on the original root
to reconstruct the whole theorem, discharging each claim hypothesis with its
checked proof. Claim names are not registered in `Session.fact`.

Every created claim must be proved before completion, including an unused claim
or one whose continuation is already solved. `sorry` defers a claim without
admitting it; `resume` reopens it. The example develops the continuation while
its claim is deferred and supplies the missing proof before finishing. Dropping
the claim handle does not remove its obligation.

`have` requires an active declared goal. Invalid names, scopes, types, or owners,
and exhausted work leave the goal tree and name reservations unchanged. Claims
use the proof's original theory snapshot, just like other tactics.

## Reuse a theorem

`proof.use(theorem, type_args=[...], terms=[...], using=[...])` returns a checked
fact in the selected proof context. It does not change or close the goal. Use the
result with `exact`, with a targeted `rw`, or in another `use` call. It is also
available while building a header, like `refl` and conjunction operations.

<!-- example: docs/examples/library/reusing_theorems.mojo -->

The example supplies the equality premise explicitly to `rw`. Its selected
occurrence and that premise determine the theorem's type, function, and term
arguments. The separate `use` form remains available when an instantiated fact
will be reused across several steps.

Explicit type arguments follow declaration order, including unused parameters.
When omitted, unambiguous type arguments are inferred from supplied terms and
premises; unused or ambiguous parameters still require explicit arguments. Declared types remain concrete, and a destination proof's type
parameters remain rigid. Every argument must belong to the session and be usable
in the destination context, even when the theorem does not use it.

`terms` supplies universal arguments and `using` supplies evidence for implication
premises. The two lists consume a contiguous outer prefix of the statement, in its
existing order. An intervening premise must be justified before a later universal
argument can be supplied. A missing earlier argument needed to reach a supplied
argument, or an excess argument, fails explicitly.

Partial application leaves the remaining statement visible. For example,
specializing the example's congruence theorem with only `type_args=[point]`
returns its universal statement over `Point`. Supplying all three term arguments
leaves `(x = y) → (map(x) = map(y))`; a later `use(..., using=[equal])` discharges
that premise. Type arguments are empty on subsequent uses of an already
specialized fact. Remaining binders are rebuilt with specialized types, and names
are freshened when needed to avoid capturing caller names in the printed statement.

Generic completion publishes a private kernel `Proven` declaration after checking
the theorem. It advances the active session theory without adding an axiom.
Create a consuming proof after completion: existing proofs keep their earlier
theory snapshots and cannot specialize through a declaration they cannot see.
The fact retains its original checked judgment and ordered type parameters.

Failed uses leave goals, contexts, and theory publication unchanged. Failed
completion publishes neither a name nor its private declaration. Work already
spent is not refunded. No premises are assumed, solved, or simplified by `use`.

## Work backward from a theorem

`proof.apply(theorem, type_args=[...], terms=[...], using=[...])` checks that a
theorem can establish the selected goal and returns a `List[Proof]` for its
unproved premises. This complements `use`, which returns a checked fact and
requires evidence for every premise it consumes.

<!-- example: docs/examples/library/applying_theorems.mojo -->

Here the goal `Q & P` determines the conjunction theorem's two proposition
arguments. `apply(conjunction)` leaves only the two premise goals; it does not
search for their proofs. Use `terms=[Q, P]` when explicit specialization is useful.

Type arguments include every declared parameter, including unused ones. Term
arguments instantiate successive outer universal quantifiers. Unlike `use`,
`apply` can cross an unproved implication premise to reach a later universal
argument: for `∀x. P(x) → ∀y. Q(y) → R(x, y)`, applying to `R(a, b)` with
`terms=[a, b]` produces `P(a)` and `Q(b)`. With omitted argument lists,
unambiguous parameters can instead be inferred from the goal.
`using` supplies evidence for a prefix of encountered implication premises;
all subsequent premises become obligations in theorem order.
Their names are `premise_1`, `premise_2`, and so on, counting the implication
premises in the applied fact, including those supplied to this `apply` call.
Providing the first premise therefore leaves `premise_2` as the next name.

Application stops at the first remaining statement that matches the target after
all supplied arguments have been consumed. The target can itself be an implication
or a quantified statement. Extra arguments are rejected. A different conclusion
raises `NO_MATCH`; a parameter that cannot be inferred from the target requires
an explicit argument. Matching uses the checked canonical proposition in the
proof's existing theory. It performs no search, automatic simplification, or
automatic premise solving.

The returned subgoals share the original context. They do not acquire assumptions
from one another, and repeated identical premises remain separate obligations.
Prove them in any order, defer them with `sorry()`, or recover them through
`obligations()` and `select()`. As with `split`, the receiving goal is consumed;
continue with the returned handles. Its old focus and goal snapshot cannot select
a child implicitly. Application inside a named claim retains its original
`fact()` reference and passes the claim name to its children.

If no premises remain, `apply` returns an empty list and solves the goal directly.
Only the original root can `finish()`. Every generated premise must be solved,
including premises unused by the source theorem's proof. Completion replays
checked universal and implication elimination with the actual child proofs and
restores any earlier rewrite transport. Failure creates no public subgoals or
context entries, leaves existing selections usable, and does not refund work.

### Read application inference errors

For a chosen law `∀x. D(x) → ∀y. E(y) → f(x) = y` and the goal `f(a) == b`,
incorrect supplied facts can produce:

```text
apply premise 1: expected D(a); supplied D(b)
apply premise 2: expected E(b); supplied E(a)
```

Positions follow implication order, including conditions already supplied.
The explanation uses the selected goal and explicit arguments to determine
the expected condition. It checks only the supplied prefix: omitted conditions
remain ordinary `premise_N` subgoals, even when suitable facts are visible in the
context. A conjunction remains one premise. Excess evidence reports the maximum
number of facts the theorem can consume.

An undetermined argument instead produces a message such as
`apply: unresolved term parameter x`. If `x` occurs only in an unproved condition,
provide an explicit argument or a checked premise fact that determines it.
The application can then expose any remaining conditions as subgoals. Type
parameters that are unused still need explicit `type_args`.

These explanations apply to failures during argument inference. Fully explicit
applications and later kernel checking retain their existing errors, including
kernel messages and kinds. Optional diagnostic work preserves the original short
refusal if its budget runs out. Reporting changes no goals, contexts, or saved
selections; a corrected call can reuse the same proof handle.

### Correct, defer, and recover an application

Return to the conjunction-swap proof. The goal `Q & P` determines that the
conjunction theorem needs `Q` first and `P` second. Supplying `P` first produces
`apply premise 1: expected Q; supplied P`; the same proof handle remains usable.

<!-- example: docs/examples/library/application_troubleshooting.mojo -->

The corrected call supplies `Q` with `using=[q]`. Its remaining goal is named
`premise_2`, because the first premise is already proved. Even though `p` is
available, application leaves that second premise for an explicit proof.

`sorry()` marks it deferred, and `finish()` still refuses to produce a theorem.
Later, `select("premise_2")` retrieves it, `resume()` reopens it, and `exact(p)`
solves it. Completion checks the original statement without adding an axiom or
an admission. The example catches errors to demonstrate recovery; an ordinary
proof can proceed directly with the corrected application.

## Prove by cases

`proof.cases(disjunction, left_name="left", right_name="right")` uses visible
evidence of `P | Q` to return two `Proof` handles. Each branch must prove the
current target: the first assumes `P`, the second assumes `Q`. Select those
obligations by `"left"` and `"right"`, then retrieve each local assumption by
its supplied name, such as `p_case.fact("hp")`:

<!-- example: docs/examples/library/proof_by_cases.mojo -->

When the supplied theorem concludes exactly the case's target, `apply` with all
its premise evidence closes that case directly. This avoids nesting `use` inside
`exact`. The explicit `using` facts still justify every premise; no assumption is
searched for automatically. Keep `use` when its result will be combined with
other facts before reaching the goal. The two local handles retain the readable
structural names `left` and `right`, and each retrieves only its own case premise.

The parent becomes inactive, as with `split` and `apply`. Both branches remain
obligations, even if their assumptions are unused or their propositions coincide.
Solve them in either order, nest further tactics, or defer one with `sorry`.
`finish()` requires both checked proofs and discharges their assumptions through
disjunction elimination. Any rewrites made before the split are restored when
reconstructing the original theorem.

Each branch sees the original context and its own assumption. Sibling assumptions
of different propositions cannot be exchanged. When both branches assume the same
proposition, as for `P | P`, they share one hypothesis: one proposition assumed
twice in the same context is one assumption, so either branch's fact is
evidence in the other, while each case name is found only in its own branch.
Names follow the same reservation rules as `have`: they cannot conflict with
header names, syntax binders, active scoped declarations, or visible global
declarations. Case names are reserved only within their branch and descendants;
independent siblings may use the same name. Goal labels retain the enclosing
theorem or claim name, with case names shown on their assumptions. The structural
branch names are always `left` and `right`, independently of assumption names.

On a handle returned directly by `cases`, `branch.fact()` retains its original
premise through introductions, splits, claims, and nested cases, including after
completion. It remains local evidence.
If the receiving handle came from `have`, `rewrite`, or an earlier `cases`, its own reference
is unchanged. Handles returned by `split`, `apply`, or `select` have no retained
reference; visible case assumptions can be read by name with `branch.fact("hp")`
or inspected through `Goal.assumptions()`.
Dropping a branch handle does not remove its obligation.

Specialize generic evidence with `use` before passing it to `cases`, as with
`obtain`. This tactic requires an active declared goal. Invalid evidence, names,
or exhausted work publish neither branch and preserve existing selections and
context metadata. Proofs keep their original theory snapshot.

## Choose a side of a disjunction

For a goal `P | Q`, call `proof.choose_left()` to prove `P`, or
`proof.choose_right()` to prove `Q`. The same handle advances to the chosen
proposition in the same context. Only that proposition becomes an obligation;
choosing a side supplies no assumption or evidence.

<!-- example: docs/examples/library/choosing_disjuncts.mojo -->

The example combines elimination and introduction: each selected `cases` branch
chooses the appropriate side of the reversed disjunction, then retrieves its own
assumption by name. The left case assumes `P`, but chooses the right side of the
goal `Q | P`; case selection and disjunct selection refer to different formulas.
The handles originally returned by `cases` retain their no-argument `fact()`
reference through a choice. A handle from `have` likewise retains its original
claim reference.
`left(fact)` and `right(fact)` still extract conjuncts from existing evidence;
`choose_left()` and `choose_right()` operate on the goal.

The chosen goal supports the usual tactics, including nested choices, variable
introduction, `split`, `apply`, `have`, and targeted equality rewrites. `sorry`
defers it without proving it. Root `finish()` requires its checked proof, applies
the kernel's disjunction introduction rule, and restores the originally stated
goal, including any earlier unfolding or conversion.

Goal inspection exposes the chosen child with its enclosing theorem or claim
label and unchanged context. The replaced parent cannot be selected through an
old snapshot. Invalid shape, scope, or exhausted work leaves the proof unchanged;
both sides are validated even though only one will be proved. This tactic
requires an active declared disjunction and retains the proof's original theory.

## Inspect and select outstanding goals

`proof.obligations()` returns an owned `List[Goal]` of every open or deferred
obligation in the entire proof, in creation order. This includes unused claims
and claims whose continuations have already been solved. The same list is visible
from the root or any subgoal handle. A dropped handle can therefore be recovered:

<!-- example: docs/examples/library/inspecting_proofs.mojo -->

The example recovers the deferred claim by name and then by its saved identity.
It retrieves `h` by name from that claim's current context, so completing the
proof does not depend on the order of the assumption list.

Each `Goal` captures `id()`, `name()`, `path()`, `status()`, `target()`, `type_params()`,
`variables()`, and `assumptions()`. Status is `"open"` or `"deferred"`. Names identify
the enclosing theorem or intermediate claim; sibling goals can share a name.
IDs are stable within one proof. Variables and premises follow their actual kernel
context in outermost-first order; syntax-only binder templates are excluded. Type
parameters retain header order, including unused parameters. Premises are checked
`Fact` values with their original scopes, names, and local/claim markers. Reading
them does not prove or discharge a claim.

`proof.select(goal)` returns a handle to that same outstanding goal without
changing the receiving handle. It requires a snapshot from the exact same proof,
not an integer ID. A deferred goal still needs `resume()`. Selection works after
immediate rewrites or resumption of the same goal, and reads its current target. If a tactic
replaced the goal with children, or the goal was solved, selection refuses the old
identity; call `obligations()` to find the remaining work. Only the original root
can finish the proof. A selected handle has no retained `fact()` reference;
visible claim and case premises remain available through `assumptions()` or
`selected.fact("premise_name")`.

Use `selected.current_goal()` to inspect only that selected goal and its context.
It returns the same immutable `Goal` snapshot type as `obligations()`. It accepts
open and deferred goals; it refuses a solved goal or a parent replaced by a split,
so select a remaining branch first. Whole-proof `format()` and `obligations()`
retain their meaning regardless of which handle receives the call.

`selected.fact(name)` retrieves a unique visible local premise named by `given`,
`intro`, `cases`, `have`, or `rewrite`. Names are literal, including punctuation.
An absent name raises `NO_MATCH`; duplicate visible names raise `SHAPE` rather
than choosing one. Keep distinct intro hints when using named retrieval. A claim
can be retrieved only in its continuation, and sibling premises remain private.
The no-argument `fact()` keeps its retained-reference behavior. Global facts are
still retrieved with `s.fact(name)`.

`selected.variable(name)` likewise retrieves a unique visible variable named by
`var`, `intro_var`, `obtain`, or `define`, with the same `NO_MATCH` and `SHAPE`
refusals. Both lookups find what a tactic introduced as well as what a direct
step did.

Use `proof.select("forward")` to select the unique outstanding goal whose final
path component is `forward`. A short name that matches several goals raises
`SHAPE`; it never silently chooses one. `proof.select(["forward", "left"])`
instead uses a complete path relative to the theorem root, regardless of which
handle receives the call. An absent name or path raises `NO_MATCH`.

Use named selection for readable branch-oriented proofs, and retain the selected
handle while working within that branch. In a nested proof, use the complete path
when a short name would be ambiguous. `select` performs a fresh, budgeted lookup;
it does not rename goals or retain a case assumption through no-argument `fact()`.

| Step | Path components added |
|---|---|
| Conjunction `split` or disjunction `cases` | `left`, `right` |
| Equivalence `split` | `forward`, `backward` |
| Backward `apply` | `premise_1`, `premise_2`, … in implication order |
| `have` or deferred `rewrite` claim | `claim`, followed by the claim name |
| `refine` hole | `hole`, followed by the hole name |

Introductions, witnesses, local definitions, disjunct selection, and the main
continuation after a claim retain their path. Solving or deferring a sibling
never changes a remaining path. The main theorem continuation has an empty path
and can be selected with `List[String]()` or its theorem name. Path components
are literal strings: dots, slashes, or spaces inside a claim name are not parsed.
Inspection displays the path alongside the enclosing theorem or claim name.

<!-- example: docs/examples/library/named_goals.mojo -->

Selecting a name or a path is a fresh lookup in the current proof tree. It can
follow introductions within a branch, and a restored proof can reuse a path for
a newly created goal. Select the `Goal` snapshot itself when exact identity is
required: old snapshots and handles still refuse discarded or replaced goals.
Named selection shares the existing selection contract: deferred work requires
`resume`, only the root may `finish`, and selected handles have no retained
`fact()` reference. The returned context grants no access to sibling assumptions.

Snapshots retain their captured text and expressions after later tactics and even
after the original wrappers are destroyed. Lists returned by their accessors are
independent copies. `print(goal)` displays the captured goal and context;
`print(proof.format())` inspects the current proof. An empty obligation list before
completion means **ready to finish**, not a published theorem. After `finish()`,
the list remains empty and the display says **finished**. Forward proofs and
headers without a declared target reject goal inspection. Inspection and copying
consume bounded work; failure changes no goals, names, or context metadata.

## Rewrite a selected occurrence

`==` constructs a symbolic equality. The lowercase helper `eq(a, b)` means the
same thing. `same_as` returns a Boolean comparing canonical identity and ownership;
symbolic expressions cannot be used as Boolean conditions.

Choose the operation according to the justification you already have:

| Intent | Operation |
|---|---|
| Show a definitionally equal expression, such as `x**2` as `x * x` | `focus.change(replacement)` |
| Apply a chosen equality law at the selected occurrence | `focus.rw(law, using=[premise_facts])`; omit `using` when there are no premises |
| State the replacement explicitly and choose its equality theorem | `focus.to(replacement, using=law, premises=[condition])`; omit `premises` for an unconditional law |
| Introduce or expand a local abbreviation | `focus.fold(symbol)` or `focus.unfold(symbol)` |
| Change one occurrence now and prove its equality later | `proof.rewrite(name, at=focus, to=replacement)` |
| Write a sequence of equalities with independently proved steps | `proof.calc(start)`, then `chain.eq(...)` or `chain.step(...)` |

Use `proof.lhs().at(expression)` or `proof.rhs().at(expression)` to keep the
surrounding formula out of each rewrite. A `rewrite` claim belongs to the parent
proof and is recovered with `proof.select`; a calculation's steps belong to the
chain and are recovered with `chain.select`. Finish a calculation with
`proof.exact(chain.finish())`, then finish the enclosing theorem.

`to` infers arguments from the selected expression, the explicit replacement,
and any supplied premise facts. This includes arguments that occur only on the
right of the chosen equality theorem or only in a condition. For a conditional
law, supply every condition explicitly with `premises=[condition]`, in declaration
order; a conjunction needs one fact proving the conjunction. It does not find or
prove premises. Already specialized facts remain supported.
Explicit `use` also handles unused arguments and matches outside the structural
matcher. Conflicts or missing arguments leave the goal and selection unchanged.
`Calculation.eq` infers the same arguments from its current and next expressions
and the supplied `premises`.

`~P` constructs logical negation and has exactly the same meaning as `not_(P)`.
It composes with `P & Q` and `P | Q`; write `~(P & Q)` to negate the whole
conjunction, since `~P & Q` means `(~P) & Q`. Both negation spellings require a
proposition and perform no automatic simplification, including double-negation
elimination. Mojo's `not P` requests Boolean truth testing and is unavailable for
symbolic expressions; `!P` is not Mojo syntax. The
[quick-start rewrite](#2-rewrite-only-the-part-that-changes) changes just the
second occurrence of `P`, beneath its negation.

`lhs()` and `rhs()` select a side of the active equality goal. `at(expr)` requires
one matching occurrence. If an expression occurs more than once, pass a one-based
`occurrence` counted in left-to-right authored preorder in the current scope.
For function applications, the function precedes its arguments. Nested `at` calls
restrict the search to the previous selection. Quantified and lambda expressions can be
selected as a whole, but their bodies are opaque: they do not hide accessible
siblings or contribute occurrences inside their binders. A search needing binder
traversal raises `UNSUPPORTED`. Use `under(name)` to open an explicit binder scope.

`to(replacement, using=fact)` requires evidence of precisely the selected old
expression's equality to the replacement. `rw(fact)` infers the replacement from
that equality's right side; `rw(fact, reverse=True)` uses its converse. Evidence must be visible in the goal's context. The
library lifts the supplied equality through the surrounding expression with kernel
congruence, then composes the resulting proof with earlier steps.

For a quantified or polymorphic equality theorem, focused `rw` infers its
arguments from the selected endpoint and explicitly supplied `using=[...]`
premises. Reversing the rule matches its right endpoint. Supply `type_args`
for all type parameters when inference is ambiguous, and `terms` for an explicit
prefix of universal arguments; remaining term arguments must be inferable.
Every premise needs checked evidence. Missing or mismatched evidence leaves the
goal and focus unchanged; it is never silently assumed or deferred.
Inference uses structural matching, without binder or ACU unification. For a
match outside that subset, specialize the theorem with `use` first and pass its
equality to `rw`. The primitive `Tactics.rw` also takes a specialized equality.

<!-- example: docs/examples/library/inferred_rewrites.mojo -->

The first proof needs no axioms. The algebra proof uses the example's explicitly
assumed multiplication commutativity and distributivity laws. Each line chooses
its rule and occurrence; inference supplies arguments without searching for
another rule, rewriting other occurrences, or simplifying the expression.

Both methods return the selection at the replacement, so calls can be chained.
When retaining a selection in a variable, assign that return value to it. Every
successful edit invalidates previous selections of the goal; they never silently
select a different occurrence. Original expressions remain immutable, even when
two occurrences share the same canonical node.

`rfl()` closes a reflexive goal. `refl(expr)` only constructs a fact. `change`
replaces the whole goal using definitional equality; it cannot assert distributivity
or another algebraic law. Failed evidence, missing/ambiguous occurrences, and
failed conversion leave the logical goal unchanged. Work already spent is not
refunded, and harmless intermediate kernel and syntax nodes can remain allocated.

### Conditional rewrites across nested branches

A partial inverse gives a useful longer example. Suppose `g(f(t)) = t` when
`D(t)` holds, and `h(f(t)) = t` when `E(t)` holds. The theorem proves
`f(x) = f(y) ↔ x = y` for inputs both in `D`, and separately for inputs both in
`E`. The domain conditions remain explicit; this does not assert injectivity
for an arbitrary pair with one input in each domain.

<!-- example: docs/examples/library/conditional_rewrites.mojo -->

The ordinary Mojo helper `cancel_on_domain` proves either forward direction
with three selected rewrites. In the `D` branch, the goal develops as follows:

| Current equality | Justification for the next step |
|---|---|
| `x = y` | Reverse the chosen inverse law using evidence of `D(x)`. |
| `g(f(x)) = y` | Rewrite the occurrence `f(x)` using the introduced image equality. |
| `g(f(y)) = y` | Use the same inverse law with evidence of `D(y)`. |
| `y = y` | Close by reflexivity. |

The same proof function works for the `E` branch. Conditional premises are
supplied explicitly through `using`; the selected occurrence determines the
universal argument. No simplifier or premise search is needed.

Both backward directions use the local claim `same_inputs_same_image`.
Its `sorry()` leaves a real obligation even after the four branches are closed.
The example recovers that obligation by name, resumes it, and proves it before
calling `finish()`. The final theorem has zero global axioms and zero admissions;
the two inverse laws are retained as explicit local premises in its statement.

The initial domain split is selected as `on_d` and `on_e` by its `left` and
`right` paths. After the equivalence splits, the full paths distinguish each
domain's `forward` and `backward` directions. These are local Mojo variable names
for selected handles; the displayed goal paths stay unchanged.

The example recovers local evidence with `proof.fact(name)`, so the helper needs
only the chosen premise names and rewrite occurrence. The backward branches
retrieve the shared claim from their own contexts. `forward.current_goal()`
captures just that branch; the overview loop still prints each outstanding
`Goal`'s path, status, and target.

Omitting the condition when reversing at `x` reports
`rw premise 1: expected D(x); missing evidence`. Supplying `D(y)` instead reports
`rw premise 1: expected D(x); supplied D(y)`. These keep the original `SHAPE` and
`NO_MATCH` kinds. An unresolved parameter is named explicitly; if the remaining
work budget cannot support the detailed explanation, the shorter original
message remains. Every failed rewrite preserves the goal and focus for retry.

## Write a calculation before proving its steps

`proof.rewrite(name, at=focus, to=replacement)` requests a targeted rewrite and
returns a `Proof` for its equality. The original handle advances to the rewritten
continuation, so you can write several calculation steps and then prove them:

<!-- example: docs/examples/library/deferred_rewrites.mojo -->

The example closes the rewritten continuation before discharging its three
equality claims. `square.rfl()` checks the power expansion by kernel computation;
the other steps cite the same explicitly proved algebra lemmas as the earlier
square example. `collect.apply(algebra.collect)` and `expand.apply(algebra.expand)`
infer the lemma arguments from each claim's stated equality. There is no need to
repeat `[a, b]` in an intermediate `use` call just to pass the result to `exact`.
The result still reports the four mathematical assumptions.

For a long expression, select only the part you want to replace. For example,
pass `at=proof.lhs().at(a, occurrence=2)` and `to=b` to replace the second `a`.

The claim target is exactly `a == b`. The continuation changes only that authored
occurrence, using checked congruence through its surrounding expression. Selectors
on either side of the goal, function positions, and displayed power bases follow
the same rules as immediate rewrites. Binder bodies require an explicit `under` scope,
as described below.
The focus must belong to this exact proof, selected goal, and current revision.

A rewrite step is a named intermediate claim, with the same rules as `have`.
Its `fact()` is a local equality premise available to the continuation and later
claims, while the step's own proof stays in the original context. It cannot use
its own premise or a later dependent claim. The receiving handle retains any
earlier claim or case reference. Names follow the existing scoped claim policy.

You may prove the claims out of order, defer them with `sorry`, or recover dropped
handles through `obligations()` and `select()`. Every claim must close before
`finish()`, even if the continuation is already solved or the replacement was
reflexive. No equality is admitted automatically. Inspection shows both the named
claim and the enclosing theorem/claim's rewritten continuation.

Successful deferred rewrites replace the selected goal with these two obligations,
so old foci and parent snapshots cannot select the continuation. Obtain new foci
from the receiving proof handle. Invalid replacements, names, selections, or
exhausted work publish neither obligation and preserve the previous focus and
context. Validation and reconstruction retain the proof's original theory.

Use `rw` or `to(..., using=...)` when the equality evidence is already available.
Use `rewrite` when you want to provide it later. `change` keeps its existing
meaning of definitional equality.

## Definitions and explicit unfolding

`s.define(name, body, transparent=True)` defines a closed expression and infers
its type. For a parameterized function, start `s.definition(name)`, declare its
parameters with `type_var`, `var`/`vars`, or `prop`/`props`, and call `finish(body)`.
Definition headers follow the same parameter-scope rules as theorem headers.
They accept no assumed premises. Term parameters become lambda binders, including
unused parameters. All type parameters appearing in the body must occur in the
inferred function type; the kernel enforces this generalization condition.

<!-- example: docs/examples/library/definitions.mojo -->

Completion returns a `Definition`. `symbol()` returns its symbolic constant;
monomorphic functions also support direct calls such as `duplicate(P)`. For a
generic definition, supply every declared type argument to
`symbol(type_args=[...])`, in header order, then call the resulting expression.
Unused declared type parameters still require explicit arguments. Creating or
applying a symbol does not unfold it.

`equation()` returns a checked `Fact` stating that the symbol equals its body.
For functions, the body is displayed as a lambda. Generic equations retain their
declared type parameters and can be specialized with `proof.use`. They are
function equalities, so `terms` does not supply lambda arguments as though they
were universal quantifiers. Use `unfold` to expand a selected function application.

`proof.lhs().at(expression).unfold(definition)` expands exactly that occurrence,
using the checked defining equation and congruence. Its refreshed focus supports
chaining. `proof.unfold(definition)` instead expands a definition at the root of
the whole target. Each call expands one definition application; nested calls
remain explicit. Ordinary, curried, partial, and overapplied functions are
supported. Partial expansion leaves a lambda, with bound names freshened to avoid
capture. Lambdas, like quantifiers, are opaque to occurrence searches inside their
bodies; use `under(name)` to transform a body explicitly.

Transparency controls conversion, not equation availability. Both transparent
and opaque definitions can be explicitly unfolded with their equations.
`change(target, unfold=[definition])` permits conversion through the supplied
transparent definitions; opaque entries are rejected by the kernel. Plain
`change(target)` retains an empty unfolding set. No automatic simplification or
recursive definition expansion is enabled.

Definition headers and proofs retain their creation-time theory snapshots. Create
a consumer after completing the definitions it needs. Successful completion
advances the active session theory; failed completion publishes no declaration,
leaves the header editable, and does not refund work. Failed unfolding preserves
the goal and its selection version. These are global, nonrecursive definitions.
Proof-local abbreviations use `proof.define`, described below; recursive definition
packages remain outside this API.

## Arithmetic and readable algebra

Bind notation with `s.arithmetic(kind, zero=..., one=..., add=..., mul=...,
neg=...)`. The carrier is a concrete global type, the constants have that type,
`add` and `mul` have type `kind → kind → kind`, and optional `neg` has type
`kind → kind`. Binding checks these types and scopes. It adds no axioms,
canonical operator registrations, or automatic simplifications. Each carrier
has one profile per session; rebinding is refused.

Expressions of the carrier support `+`, `*`, and natural powers `**`.
With negation bound, they also support unary `-` and subtraction, defined as
addition of the negative. Integer operands on either side use that carrier;
`expr == 0` constructs symbolic equality. `profile.number(n)` constructs a
standalone numeral. Zero and one denote the supplied constants, larger numerals
are left-associated additions of one, and negative numerals apply negation.
These initial bindings use symbolic numerals. Large numerals and powers consume
work proportional to their expansion. Exact profiles below make numeric literals
compact; natural powers still use the explicit product definition.

`x**0` denotes one, `x**1` denotes `x`, and higher powers are left-associated
products. Negative powers require inverse semantics and are currently refused.
Authored powers retain their compact display and one displayed base. A rewrite
of that base lifts through the entire power by kernel congruence. Selection uses
canonical matching: for `x**1`, both the whole power and its base match `x`, so
`at(x, occurrence=2)` selects the base. Numerals are opaque authored atoms;
rewriting inside their hidden addition expansion is not an occurrence operation.

The following example proves the square-of-sum identity in three explicit steps:

<!-- example: docs/examples/library/sum_squared.mojo -->

The first step uses `change`: natural powers already have their product meaning.
Distribution and collection pass their checked lemmas directly to
`to(..., using=...)`. Both endpoints determine `a` and `b`, so the source keeps
each intermediate expression without repeating `proof.use(..., terms=[a, b])`.
These are algebraic equalities, so `change` alone cannot justify them.

The example declares an abstract carrier `S` with addition, multiplication, zero,
and one. It explicitly assumes four laws: `add_assoc`, `mul_comm`, `mul_one`,
and `left_distrib`. Thus `∀a:S. ∀b:S.` quantifies over this fixed carrier in a
theory containing those assumptions; it does not assert the identity for every
type or every interpretation of `+` and `*`. These four laws are only the subset
used by this proof, not a declaration of a complete semiring structure.

In particular, `mul_comm` justifies replacing `b * a` with `a * b` before
collecting the cross terms. For general square matrices the expansion retains
both terms: `(A + B)² = A² + AB + BA + B²`. Replacing them with `2AB` requires
`AB = BA`. The theorem prints `[assuming 4 axioms]` on the statement line
and lists their names below it. To read the actual laws, use
`print(theorem.format(details=True))`:

```text
[assuming 4 axioms] ⊢ ∀a:S. ∀b:S. (a + b)**2 = a**2 + 2 * a * b + b**2
Global axioms (4):
  add_assoc: ∀a:S. ∀b:S. ∀c:S. a + b + c = a + (b + c)
  mul_comm: ∀a:S. ∀b:S. a * b = b * a
  mul_one: ∀x:S. S.one * x = x
  left_distrib: ∀a:S. ∀b:S. ∀c:S. a * (b + c) = a * b + a * c
```

The short display previews at most four names and reports how many remain.
Expanded formatting includes all laws, with their original type headers when
generic. A law keeps its original statement even after switching to a branch
that reuses its name. These lists describe the checked derivation's dependencies;
they do not claim every law is mathematically necessary for the result.

The setup does not construct the real numbers. It supplies its four laws to an
ordinary Mojo module that proves the expansion and collection lemmas, then passes
their checked facts to the final proof. The defaults preserve the original `S`
and unqualified law names. Supplying a distinct `carrier_name` and fact `prefix`
lets another setup coexist in the same session:

<!-- source: docs/examples/library/arithmetic_setup.mojo -->

Use `s.axiom(name, proposition)` to explicitly assume a closed proposition, or
start `s.axiom(name)`, declare typed parameters, and call `finish(proposition)`.
An axiom header accepts the same type and term parameter operations as theorem
headers. Its parameters are universally closed; declared unused type parameters
remain available for explicit specialization. Axioms print with `[axiom]` and
are available through `s.fact(name)`. This operation admits an assumption; it
performs no proof search and is separate from `sorry`. Labels classify such an
axiom `UNCLASSIFIED`. A profile builder declares its axioms with
`s.profile_axiom(name, proposition)` instead: the same operation, classified
`PROFILE_AXIOM`, and kept so by snapshots and seals.

`fact.axioms()` lists the names of the global axioms on which the checked evidence
actually depends, including transitive theorem and canonical-signature law
dependencies. Merely visible unused axioms are excluded. Local hypotheses are
premises, not global axioms, and are not included in this list. The four names
printed by the example are therefore the assumptions of its proof.

Axiom publication is staged: failure publishes no name or active theory change,
and the header can be retried. Consumers retain their creation-time theory
snapshots, so create a proof after the axioms and generic theorems it needs.

### Reuse algebra proofs across carriers

The shared module takes a carrier with symbolic arithmetic notation, its unit, and
four explicit law facts. `right_distributivity` separately derives one of those
laws when global multiplication commutativity is available. The square proofs
accept the resulting theorem just as they accept an axiom; their dependencies
remain visible. Neither function declares an axiom.

`SquareLemmas` holds three proved facts: expansion with both cross terms,
doubling a product, and collection under the local premise `a*b == b*a`.
The latter can be used when two particular elements commute, even if other
elements of the carrier do not. These are ordinary example helpers, not a new
library API or a validator for a complete semiring law set.

<!-- source: docs/examples/library/algebra_lemmas.mojo -->

`rw(law)` infers arguments from the chosen occurrence; the rule and occurrence
remain explicit. The doubling proof keeps one `use(..., terms=[one, one, a])`
because inference does not split the authored numeral `2` into `one + one`.
That specialization supplies the checked equality for rewriting `2 * a`.

The following executable client uses the shared proofs twice in one session.
`C` assumes multiplication commutativity and derives right-distributivity.
`M` supplies both distributive laws and makes no commutativity assumption.
They have distinct types, operations, and fact prefixes. Neither is a
construction of the reals or matrices.

<!-- example: docs/examples/library/reusable_algebra.mojo -->

The first `M` result retains `a*b + b*a`; the second retains the explicit
commutation premise. Neither depends on any `C` axiom. Applying `C.mul_comm` to
an `M` goal fails with `NO_MATCH` and leaves that goal open.

The saving comes from writing the lemma proofs once and passing their facts to
later clients. The existing short square example keeps its four assumptions and
its printed result; the new carrier needs only its own operation bindings and
law evidence, followed by the same helper call. A prefix qualifies names rather
than providing a separate namespace object. Helpers publish proofs in sequence,
so a later failure can leave earlier completed lemmas; callers choose fresh
names and use existing transactions if they need allocation rollback.

## Compact exact integers and rationals

The notation-only profile remains available. To explicitly enable exact literals,
call `profile.integers(name, lt, le, laws)` or
`profile.rationals(name, lt, le, inv, laws)`. These calls require a concrete carrier
with plain constant operations and checked, closed, monomorphic law facts. They
assume no laws themselves. The kernel validates all required statements, registers
addition and multiplication as associative and commutative with their respective
units, and registers its built-in exact literal implementation.

This is an explicit canonicalization choice: association, commutativity, units,
and literal arithmetic become kernel computation. Symbolic distributivity still
requires theorem evidence. There is no automatic simplifier or proof search.
Each carrier can be upgraded once; integer profiles cannot silently become rational
profiles, and operations cannot be rebound.

`ArithmeticLaws` holds named facts in any input order. Required slots are:

| Laws | Slots |
|---|---|
| Addition | `add_assoc`, `add_comm`, `add_zero` |
| Multiplication | `mul_assoc`, `mul_comm`, `mul_one` |
| Ring operations | `add_inverse`, `left_distrib` |
| Strict order | `lt_irrefl`, `lt_trans`, `lt_total`, `lt_add`, `lt_mul`, `zero_lt_one` |
| Nonstrict order | `le_iff` |
| Rational inverse only | `mul_inverse` |

`add_zero` and `mul_one` state the left-unit laws. `left_distrib` states
`x*(y+z) = x*y+x*z`; `mul_inverse` states `x != 0 → x*inv(x) = 1`.
`not_(p)` and `iff(p, q)` construct the kernel's logical negation and equivalence
for these law statements. The source modules below give every exact quantified
formula. A law can be proved or explicitly assumed; a local hypothesis or an
unspecialized generic fact is not sufficient. Registration stages all citations,
ACU declarations, and the literal kind before publishing anything.

<!-- example: docs/examples/library/exact_arithmetic.mojo -->

The provider's `setup.register_rationals("rational_literals")` forwards its
operations and law evidence to `Arithmetic.rationals`. Its name makes the
canonicalization change explicit while avoiding a repeated field list. The
registration name remains supplied by the client.

After registration, `number(Int)`, `number(Integer)`, and `number(decimal_text)`
produce compact exact literals. The `Integer` overload accepts arbitrary precision
from `apn_mojo`; decimal text permits a sign and rejects whitespace or malformed
digits. `rational(numerator, denominator)` accepts machine integers or APN integers,
reduces the fraction, and requires a nonzero denominator. No floating-point
conversion occurs. Literal construction and formatting consume bounded work based
on input size, rather than the magnitude of a repeated-addition expansion.

`profile.inverse(expr)` applies the rational inverse operation. The inverse of
zero remains an ordinary symbolic expression; a rational literal with denominator
zero is rejected. There is no inverse operation on exact integer profiles.
Fractions and negative numerals are parenthesized when used as power bases, so
`(2/3)**2` and `(-2)**2` cannot be confused with different expressions.

Retrieve a profile with `s.arithmetic(kind)`. Every profile handle for the carrier
sees its current registration, including a handle retained before the upgrade.
Handles preserve session ownership; they are not historical theory snapshots.
Expressions and proofs do retain their authored construction signatures. A proof
created before registration cannot use later canonical rules through a numeral,
selector query, or argument erased by computation. It can still finish under its
original theory. Rebuild expressions after registration when their old canonical
nodes changed; stale nested expressions are rejected as well as stale roots.

`proof.use(old_fact)` explicitly rebuilds the fact's authored syntax in the
consuming proof's theory, including hidden numeric atoms and remaining binders.
It preserves the original equation display even if the kernel represents a literal
equality as `True`. Saved facts retain their original evidence and syntax. Their
reuse and numeric computation report supporting signature laws through `axioms()`.
Existing definition/axiom headers validate their input in their original scope,
then rebuild the closed statement when publishing into a newer active signature.

### Shared ring assumptions

The exact-arithmetic and polynomial fixtures share the eight ring-law declarations
through `assume_commutative_ring_laws`. Its name marks the assumption boundary:
each returned fact comes from an explicitly named `s.axiom`, including `mul_comm`.
The helper uses the supplied carrier, zero, and one with its already-bound
addition, multiplication, and negation. It preserves the law names and formulas
and returns entries for the existing `ArithmeticLaws` constructor.

<!-- source: docs/examples/library/ring_assumptions.mojo -->

The numeric setup appends seven order laws and, for rationals, one inverse law.
That gives the same fifteen or sixteen named assumptions. The polynomial setup
appends four coefficient laws to its own eight ring laws. Exact registration is
still a separate explicit operation that validates the completed law set. The
helper itself assumes laws without enabling canonicalization, and publishes its
axioms in sequence rather than as an atomic installation.

The numeric fixture remains an abstract teaching setup; it does not construct
the mathematical integers, rationals, or reals:

<!-- source: docs/examples/library/exact_arithmetic_setup.mojo -->

The setup record offers `register_integers(name)` and `register_rationals(name)`;
both return the existing `Arithmetic` view. These methods validate the supplied
laws through the library's registration API and declare no additional assumptions.
An integer-only setup has no inverse, so `register_rationals` reports
`LibErrorKind.UNSUPPORTED`. Use `register_integers` for that setup.

Registration failures retain the existing typed errors and publish no theory or
profile change. This guarantee applies to registration, not the preceding
sequence of setup declarations. The underlying `numbers.integers(...)` and
`numbers.rationals(...)` methods remain available for explicitly supplied inputs.

## Incomplete proofs

`sorry()` defers the selected goal without producing evidence. `finish()` rejects
the proof while any open or deferred goal remains, including a child of `split`,
`apply`, or `cases`, or an intermediate claim created by `have` or `rewrite`. Solving a continuation does not
discharge the claims it uses.
Call `resume()` on the same handle to reactivate a deferred goal. After resumption,
`admit(name, reason)` can explicitly assume that obligation; this is a distinct,
labeled operation described below. Neither `sorry` nor `finish` admits anything.

Names are unavailable through `s.fact(name)` until successful completion. A proof
cannot cite itself, repeated completion fails, and concurrent attempts to complete
the same name cannot overwrite a registered theorem.

## Ownership and limits

Expressions, facts, proofs, and selections retain their session storage through
reference counting. Moving or destroying the original `Session` wrapper does not
invalidate surviving objects. Sessions are synchronous and are not thread-safe.
Expression, type, and fact handles support cheap implicit copies, so argument
lists such as `terms=[x, y]` and `using=[h]` need no manual copy markers. Fact text
and type-parameter metadata use shared storage that is immutable after return.
Owning storage does not grant logical scope: a local assumption still cannot be
used in an unrelated proof or sibling context, unless that context assumes the
same proposition over the same frame, which makes it the same hypothesis.

`Session(work=...)` bounds authoring traversals, construction, and formatting.
`work_remaining()` reads the
authoring allowance and `add_work(amount)` explicitly grants more; neither changes
the storage limits or refunds earlier work. `set_memory_limit(bytes)` changes the
current workspace's tracked-storage cap; `set_spill_directory(directory)` and
`spill()` control the shared snapshot bank's verified pages. See
[memory and spill storage](../../guides/getting-started.md#session-memory-and-spill-storage)
for their scope, live reconfiguration rules and seal/open sequence. Failures use `LibError`;
kernel refusals preserve their original error kind. Facts print a bounded snapshot
of the checked statement, with `[local]` for evidence in a non-root context.
`Expr.format()` renders authored grouping using the remaining work allowance.

Display uses ordinary mathematical precedence. The square-of-a-sum example
prints `∀a:S. ∀b:S. (a + b)**2 = a**2 + 2 * a * b + b**2`.
Parentheses still distinguish `a + (b + c)` from `a + b + c`, and
`(P → Q) → R` from `P → Q → R`. Nested equalities stay explicit, as in
`(a = b) = P`. Quantifiers used inside an operator are delimited too:
`(∀x:A. P(x)) → Q`.

These are display conventions, not simplification steps. Formatting never
changes the authored tree or which occurrence a focused rewrite selects.
Negative numbers, fractions, and polynomial literals keep the grouping needed
when used as power bases or inside other operations. Function types print as
`A → B → C`, with `(A → B) → C` for a function argument. See the
display contract for the complete
precedence rules; printed mathematical text is not Mojo source.

## Local definitions

`proof.define(name, body)` introduces a local symbol with the body's inferred
type. `proof.defining_eq(symbol)` supplies its scoped equality. Use that equality
in reverse to fold a long expression, or use `focus.fold(symbol)` directly.
`focus.unfold(symbol)` expands it.
`proof.focus()` selects an entire proposition, including goals that are not equalities.

<!-- example: docs/examples/library/local_definitions.mojo -->

Definitions extend only the selected branch. Their symbols and equations cannot
escape to siblings. Completion eliminates the fresh variable and its equation
with universal and implication rules, instantiated at the original body. This
adds no global declaration or axiom and preserves the declared theorem exactly.

`focus.fold(symbol)` requires the selected expression itself to match the
definition's body. For example, `proof.lhs().at(long_expression).fold(u)` folds
just that occurrence. To fold all eligible occurrences within a selected scope,
use `proof.lhs().fold(u, all=True)` or `proof.focus().fold(u, all=True)` for the
whole goal. The result is a refreshed focus at that same subtree, so folds chain:

```text
_ = proof.focus().fold(u, all=True).fold(v, all=True)
```

Matching follows canonical equality and authored occurrence order. An outer
match takes precedence over its descendants; replacements are never searched
again. Lambda and quantifier bodies remain opaque until opened with `under`,
although an entire matching binder may be folded as one expression. The operation
uses only the selected local definition's checked equation. No match in the
selected scope raises `NO_MATCH`; stale selections, unavailable definitions, and
exhaustion also refuse the operation. An `all=True` call commits every replacement
together, so failure preserves the entire goal and its existing foci. Separate
calls in a fluent chain remain separate commits.

## Independent equality chains

`proof.calc(start)` creates a calculation in the selected context. Each
`chain.eq(next, using=reason, label="optional reason", premises=[])` checks both
equality endpoints and infers the chosen theorem's arguments from them and any
supplied condition evidence. Omit `premises` for an unconditional theorem.
`chain.change(next, unfold=[], label="optional reason")` checks a definitional
conversion immediately, with only the listed transparent definitions permitted
to unfold. It needs no separate step handle or `rfl()` call. `chain.step(name,
to=next)` returns an independent equality obligation; it can be proved later or
deferred with `sorry`. `chain.finish()` checks every step and returns a local fact.
It neither registers a theorem nor changes the enclosing target.

The chain keeps the context where it was started. Later parent introductions,
sibling hypotheses, or a parent theory refresh do not make new evidence available
to it. Conditional laws require explicit evidence for every premise; a
pre-specialized fact from `use` is also accepted.
Failed inference leaves the chain, labels, and existing obligations unchanged.

<!-- example: docs/examples/library/calculation_chains.mojo -->

The trace displays `[ab: checked]` for the supplied equality. Its label is
authored display text, so choose a reason that explains your proof; omitting it
shows `[checked]`. Labels never select a theorem or replace the required evidence.
The named step changes from `[last_step: deferred]` to `[last_step: solved]`
only after it is explicitly resumed and proved.

An unfinished named step shows `open` or `deferred`. Branched steps show counts
when needed, such as `[distribute: 1 open, 1 deferred]`; a solved continuation
does not hide an unfinished claim. `solved` means there are no outstanding
leaves, and `finish()` still reconstructs the proof. Neither `checked` nor
`solved` means axiom-free; the final theorem reports its actual dependencies.
Formatting is read-only, and saved trace strings keep their captured text.

Steps have distinct proof identities while sharing the enclosing rigid parameters.
They cannot justify themselves or each other provisionally. Chain completion
requires all steps even when the endpoints happen to coincide. Mixed mathematical
relations require explicit composition laws; chains use equality only.

`chain.obligations()` inspects every open or deferred leaf, in step order and
then creation order within each step. Each returned `Goal` includes its target,
status, local context, and structural path. Checked and solved steps disappear
from this list; inspection does not prove anything or resume deferred work.

Recover work with `chain.select("collect")`, a full path such as
`chain.select(["distribute", "claim", "aux", "left"])`, or an exact snapshot
from `chain.obligations()`. Short names must identify a unique outstanding leaf;
ambiguous names require the full path. Step names identify their main
continuations, so a step that has branched may require a longer path. Path
components are literal strings, including names containing punctuation.

Selecting a snapshot keeps the exact owning step and goal identity; a goal's
numeric id is only local to its step. Solved, replaced, or restored-away
snapshots are refused. Selecting a name or path performs a fresh lookup in the
current tree. Snapshots obtained directly from a step handle are also accepted
by `chain.select(snapshot)`, although their paths are relative to that step.
The recovered handle's own inspection uses ordinary proof-relative paths.
Recovery retains the original step's restrictions: it cannot publish a theorem,
invent a retained claim reference, or use another step's provisional assumptions.

### Conditional calculation steps

Suppose `f(t) = t` whenever `D(t)` holds. To calculate from `f(f(x))` to `x`
using this law twice at the outermost occurrence, supply both `D(f(x))` and
`D(x)`. Neither condition follows from the stated law alone.

<!-- example: docs/examples/library/conditional_calculations.mojo -->

The immediate first step uses `chain.eq(f(x), using=law, premises=[inside])`.
The written endpoints and supplied condition determine the theorem's arguments,
so neither a nested `proof.use` call nor a repeated `terms=[f(x)]` list is needed.
Its label describes the step; the checked `inside` fact supplies the domain
condition. Every condition is required for an immediate step, in declaration order.

The second step uses the existing `step` and `apply` operations. The stated
equality `f(x) == x` determines the universal argument. `cancel.apply(law)`
returns a proof of the missing condition `D(x)`. The example deliberately marks
that condition `sorry`, recovers it through `chain.obligations()`, and supplies
`at_x` explicitly. Even though `at_x` is already in the context, `apply` does
not search for it. The enclosing theorem retains both domain premises and has
no global axioms or admissions.

When the evidence is ready, `_ = cancel.apply(law, using=[at_x])` closes the
named step immediately. For a law with several implication premises, `using`
discharges a supplied prefix in declaration order; the remaining premises become
separate goals. A conjunction premise still requires one fact proving that
conjunction. These operations already support incremental proofs without an
additional calculation tactic.

For a selected subexpression, `focus.to(x, using=law, premises=[at_x])` accepts
the same explicit condition evidence while retaining the written replacement.
Both endpoints and conditions contribute to inference. Missing or conflicting
evidence leaves the calculation or selected goal unchanged. `rw(law, using=[at_x])`
remains the form that takes the replacement from the chosen rule.

### Reading conditional-step errors

`eq` and `to` explain which condition needs attention, using the same reporting
as `rw`. For the conditional law above, an omitted or mismatched domain fact
can produce:

```text
eq premise 1: expected D(f(x)); missing evidence
to premise 1: expected D(x); supplied D(y)
```

Premise positions start at one and follow implication order. Both written
endpoints contribute to the expected expression, including parameters determined
only by the replacement. A conjunction still requires one conjunction fact.
When all conditions match but extra facts were supplied, the message gives
the required and supplied counts.

If an argument is not determined, the error names the unresolved parameter
instead of showing a guessed instance. If the endpoints and supplied facts
cannot determine an argument, specialize the law with `use` first.
Diagnostics do not look up facts or add
obligations. The original error kind remains unchanged, and a short error is
retained when there is insufficient work budget for a fuller explanation. The
failed operation leaves the proof, calculation, and existing selections usable.

### Longer algebra with named subexpressions

The next example squares a sum whose two summands are themselves products of
sums. Mojo variables `first` and `second` avoid repeating their construction;
proof-local definitions `u` and `v` also shorten the displayed mathematics.
The calculation then operates on `(u + v)**2` and proves distribution and
collection through targeted rewrites:

<!-- example: docs/examples/library/long_algebra.mojo -->

The same [arithmetic setup](#arithmetic-and-readable-algebra) supplies four
explicit laws: additive associativity, multiplicative commutativity, a left
multiplicative unit, and left distributivity. `right_distrib` and
`double_product` are proved helpers. The `mul_comm` rewrite is the step that
allows the two cross terms to combine. The carrier `S` is the fixed type in
that theory; the theorem does not apply to arbitrary noncommuting matrices.

The two explicit `fold(..., all=True)` calls use the checked defining equations
to abbreviate each long expression throughout the goal. The right side contains
each expression twice; the single pass handles those occurrences together.
No selected rewrite expands unrelated parts of the goal. The later calculation equality is
proved before the earlier one; `chain.finish()` checks both before producing
evidence. `proof.exact(...)` then supplies that evidence to the enclosing goal.
Final theorem reconstruction eliminates `u`, `v`, and their defining equations,
preserving the original expanded statement and its four axiom dependencies.

The example checks the definitional `square` equality in one call:
`chain.change((u + v) * (u + v), label="square")`. The next expression stays
visible without a temporary proof handle. Power expansion follows the registered
notation's definition; distribution and commutativity still require evidence.
It then declares the substantive `distribute` and `collect`
equalities and recovers them by name in reverse order. `chain.obligations()`
reports those two remaining equalities. Calculation goals stay in their independent
step proofs, so inspect and select them through the chain instead of the enclosing
theorem.

The trace shows the checked `square` conversion, the checked equality labeled
`right_distrib`, and the open `distribute` and `collect` steps. Use
`chain.obligations()` for the exact remaining goals and contexts. Folding keeps
the expressions short; named recovery and trace statuses identify unfinished work.

The checked `right_distrib` step passes `s.fact("right_distrib")` directly
to `chain.eq`. Its two written endpoints determine `u`, `v`, and `u + v`, so no
`proof.use(..., terms=[u, v, u + v])` wrapper is needed. The label remains display
text, while the selected theorem supplies the checked mathematical reason.

## Partial proof recipes

`recipe(fact)` embeds checked evidence. `hole(name, proposition)` describes a
missing proof. Recipes provide conjunction introduction/projection, implication
application, equality symmetry, and equality transitivity without exposing rule
encodings. `proof.refine(plan)` checks the whole recipe against
the selected target and returns named obligations.

<!-- example: docs/examples/library/partial_recipes.mojo -->

Repeated hole names share one obligation only when their expected propositions
agree. Holes remain in the original context; neither the recipe nor its temporary
checking assumptions gives them evidence. Wrong rules, conclusions, scopes, and
names fail before publishing goals. A complete recipe closes its goal directly.
`assumption()` closes a goal with an exactly matching visible premise.

## Checkpoints and explicit tactic composition

### Retry a targeted rewrite

Save a checkpoint before trying a sequence of direct proof steps. In this example,
rewriting the first occurrence succeeds, but leaves a goal that reflexivity cannot
close. Restoring the checkpoint lets the author try the second occurrence.

<!-- example: docs/examples/library/checkpoint_retry.mojo -->

The `no_match` report belongs to `by(t.rfl())`: that attempt changes nothing,
so the earlier direct `rw` remains in the draft until `restore(saved)` undoes it.
After restoration, select a fresh focus with `lhs().at(...)`. The equality fact
introduced before the checkpoint remains available for the retry.

`proof.checkpoint()` captures the logical draft and selected goal.
`proof.restore(checkpoint)` restores those choices without refunding work or
undoing global declarations. All old foci become stale. Goals created afterward
are discarded and their IDs are never reused; their scoped facts cannot escape.
Finished theorem publication cannot be rolled back with a draft checkpoint.

Take a checkpoint before entering a transaction when you want to restore the
draft after discarding temporary work. Checkpoints created inside a transaction
expire when it closes.

### Compose an atomic attempt

`proof.tactics()` supplies explicit tactic values. `then` applies its second
program to each resulting active subgoal. `or_else` restores logical state before
a fallback and handles only `no_match`; invalid evidence and resource stops stay
visible. `repeat(max_steps)` requires a bound and stops when no progress occurs.
`all_goals` applies a program independently to each active obligation.
`require_closed` checks the entire draft, including deferred claims.

<!-- example: docs/examples/library/composed_tactics.mojo -->

`by` stages the whole attempt before committing it. Its report distinguishes
`solved`, `progress`, `no_change`, `no_match`, and `resource_exhausted`; it is not
a proof certificate. Invalid explicit evidence raises a typed error. `finish`
still checks reconstruction and publishes the theorem. These combinators do not
select rewrite rules or perform automatic simplification.

### Every goal step as a tactic

Each goal step of a declared proof is also a tactic value: `intro_var`,
`witness`, `cases`, `obtain`, `have`, `define`, `change`, `unfold`, `refine`,
and `sorry`, besides the connective, closing, and application steps above. A
tactic often needs a premise or variable that an earlier step of the same
tactic introduces, before any `Fact` exists for it, so `exact`, `apply`, `rw`,
`cases`, and `obtain` also accept a premise name, and `witness` a variable
name, looked up in each goal's context when the step runs:

<!-- example: docs/examples/library/quantifier_tactics.mojo -->

The names `intro`, `obtain`, and `cases` give are the names later steps use.
When no premise or variable has a given name the step reports `no_match`, so
`or_else` can try another, as `obtain("l", ...).or_else(obtain("r", ...))` does
across two case branches. Otherwise the step behaves exactly as with the `Fact`
itself: two visible premises with the name, or evidence that is unavailable, of
the wrong shape, or does not prove the goal, is an error, never an alternative,
so give distinct names and use `assumption` to try premises.

A repeated `intro_var` or `obtain` cannot reuse its name, and a repeated
`intro("h")` makes `fact("h")` ambiguous, so `intro`, `intro_var`, and `obtain`
take `fresh=True`: the step then uses the first of `x`, `x_1`, `x_2`, … that no
visible name uses, as the second half of the example does for two nested
universals. The choice depends only on the names visible in the goal, so the
same draft always gets the same names, and the names are found by `variable`
and `fact` like any other. Recipe holes only label their goals, so one recipe
can refine several goals of a context, such as both halves of a `split`; select
those holes by full path, for example `["left", "hole", "h"]`, because their
short name is shared.

After `by`, the handle selects the first goal the tactic left active. Direct
steps continue from there and find what the tactic introduced with `fact(name)`
and `variable(name)`, and its other goals with `select`; a tactic, in turn,
takes facts and expressions that direct steps produced, and branch handles run
tactics like any other. `admit` stays a direct step, because its global
declaration could not be rolled back with a failed attempt; focused rewrites and
calculations address one goal's positions and stay direct too. See the
step table for what each tactic
leaves active and when it does not match.

### Tactic programs as data

A program that a search or another process produces is data: `TacticData` with
`ExprData` and `TypeData`, holding names rather than session values. A producer
reads `Goal.data()`, proposes `Candidate`s for the goal's path and revision,
and the proof tries and commits them:

<!-- example: docs/examples/library/tactic_data.mojo -->

`trial` reports without committing, and `by(candidate)` refuses a candidate
made for an earlier revision of its goal. Names are resolved in each goal when
a step runs, so an absent name does not match, and `by(tactic, work=…)` caps a
single attempt. See the data contract.

### Composable theorem application

Use `t.apply(theorem).then(t.assumption())` when each generated premise should be
proved from the visible assumptions. The theorem and the premise-solving tactic
are both explicit choices. The composed attempt rolls back if any premise fails.

<!-- example: docs/examples/library/composable_application.mojo -->

`type_args`, `terms`, and `using` have the same meanings as on `Proof.apply`.
A supplied `using` prefix leaves only the later premises for `then`; when no
premises remain, `then` has nothing to run. Saved programs own copies of those
Lists and infer afresh in each execution's context.

A checked incompatible conclusion reports `no_match` and can select `or_else`.
Wrong supplied evidence, inaccessible facts, and ambiguous inference raise typed
errors, even when their error kind is `NO_MATCH`. Supplying `D(b)` when the goal
requires the instance at `a` is an error. A fully explicit valid instance at `b`
can instead be a recoverable mismatch. See the application contract
for the precise boundary. Automatic premise solving is not part of `apply`.

## Inference and theorem discovery

`use(theorem, terms=[...])` infers unambiguous type arguments from the supplied
terms and premise statements. `apply(theorem)` can also infer term arguments from
the selected conclusion. Inference assigns only the theorem's source parameters;
the receiving proof's parameters remain rigid. Unused and ambiguous arguments
require explicit values. Every inferred instance is rebuilt and kernel checked.
Matching under binders and matching modulo alternative authored ACU groupings
remain conservative; supply explicit arguments when a structural match fails.

`session.find(prefix)` lists registered facts in publication order, including
explicitly declared axioms. Their evidence labels and dependencies remain visible.
`proof.suggest(prefix)` returns checked candidates with their inferred type/term
arguments and remaining premises, without changing the draft. Select a candidate
with `proof.apply(candidate)`. Goal changes invalidate saved suggestions, and
application checks the evidence again.

<!-- example: docs/examples/library/theorem_discovery.mojo -->

## Certified transformations and binder bodies

`proof.transform(expression)` creates an independent transformation in the selected
context. `session.transform(expression)` uses the current global context. Both
retain their input, expose `output()`, and produce checked `input == output`
evidence through `evidence()`. Their `focus()` and `at()` methods use the same
explicit `rw`, `unfold`, `to`, and `change` operations as a goal. When the input is
a proposition, `apply(fact)` transports its evidence to the output proposition
without modifying the original fact. Conditional equalities require the actual
premise evidence: pass `using=[...]` to the selected focus's `rw`, or
`premises=[...]` to its `to`. Explicit specialization through
`transformation.use(..., using=[...])` remains available when arguments cannot be
inferred. A transformation does not create missing-condition goals; use a proof
or named calculation step when those conditions will be proved later.

`focus.change(replacement, unfold=[...])` performs targeted definitional conversion.
It cannot use a merely provable equality in place of conversion; use `rw` for that.
`lambda_(variable, body)` builds typed lambda syntax with the same binding hygiene
as `forall` and `exists`.

A selected lambda or quantifier can be opened with `under(name)`. The returned
`BinderFocus` exposes a fresh `variable()` and a separate body transformation.
`body().use(theorem, terms=[variable])` specializes evidence inside that scope.
`finish()` abstracts the local through kernel congruence and commits the outer
rewrite. A stale outer focus fails, and the variable cannot escape the body.

<!-- example: docs/examples/library/binder_rewrites.mojo -->

## Explicit admission and provenance

`proof.admit(name, reason)` assumes precisely the active obligation, with every
local parameter and premise closed in its original order. Both the separate name
and explanation are required. It adds a global assumption and closes the selected
goal. Facts depending on it print `[admitted]`; `admissions()` returns the names
and reasons of their actual transitive dependencies. Unrelated theorems remain
unmarked. Ordinary declared axioms have their own count and preview; evidence
using both kinds shows both qualifications. `format(details=True)` expands each
admission into its original closed statement and reason, as below. `axioms()`
continues to include admission declarations because they are kernel axioms.

<!-- example: docs/examples/library/explicit_admission.mojo -->

`proof.refresh()` explicitly adopts later declarations when the canonical
signature has not changed. For example, an enclosing proof can refresh after an
independent calculation step creates an admission. Refresh invalidates saved
foci and suggestions; it never silently installs an arithmetic canonicalization
change in an older proof.

## Specifications and overloaded constants

A specification introduces constants that satisfy a proved property, with no
defining equation; an overloaded constant gets one opaque equation per instance:

<!-- example: docs/examples/library/specifications.mojo -->

The witness is a completed theorem `∀v. v = t → φ`; the law is `φ` with the new
constant for `v`. Instance definitions at concrete types take the types directly;
`instance_definition(constant)` is a header for one with type parameters. The
kernel refuses a second instance at an overlapping type or a definition that
refers to itself. A generic witness specifies generic constants. Generic constants use `symbol(name)` with `type_var` the same way.

## Type classes and instances

A class names a property of types: one type variable, overloaded parameters
over it, superclasses, and an axiom. `membership(τ)` states that `τ` belongs to
the class; an instance declares it for a type constructor from a proof:

<!-- example: docs/examples/library/classes.mojo -->

`type_constructor(name, arity)` declares `κ`; applying it gives `κ(τ̄)`.
A header's `type_var(name, sort)` takes a list of classes, shown as `f{semigroup}`
in the header. Sorts are given, never inferred: `use` at a type outside a
parameter's sort is the kernel's `SIDE_CONDITION`. The class predicate is
opaque, so a witness applies `class_.intro()`, which turns the goal into the
superclass memberships and the axiom; `split` separates them and
`Session.of_class` proves each superclass from the declared instances. Over a
sorted parameter, `class_.elim()` with `of_class` gives the axiom. A witness
must state exactly `class.c(TYPE[κ(α₁, …, αₖ)])` at parameters of the argument
sorts; another statement, an arity that adds nothing, and arities with no weakest
domain (coregularity) are the kernel's `DECLARATION`. `class_relation(sub, super,
witness)` adds a later superclass edge from a generic proof of
`class.sub(TYPE[α]) → class.super(TYPE[α])`. A theorem whose proof uses a sorted
parameter that its statement does not mention keeps a sort hypothesis; `finish`
refuses it, naming the sort, unless an instance witnesses the sort.

The list instance is proved from a generic instance definition:
`instance_definition(times)` is a header whose `finish([list(g)], append[g])`
states `times[list(g)] = append[g]` over `g`. The witness rewrites each
occurrence of `times` at `list(f)` with that equation at `f`, then uses
`append`'s law. `subset(name)` and `specification` take generic witnesses the
same way, and `import_class(name)` reads a class declared before the session.

## Subset types

`session.subset(name, predicate, inhabited)` requires a closed, monomorphic
predicate and checked evidence of its nonemptiness. The result exposes `kind()`,
`abstract(value)`, `represent(value)`, and the exact generated `abs_rep()` and
`rep_abs()` laws. The reverse law retains its membership condition. Construction
introduces no additional axiom beyond the witness's existing dependencies.

<!-- example: docs/examples/library/subset_types.mojo -->

The round-trip goal fixes the argument to `singleton.abs_rep()`, so
`proof.apply(singleton.abs_rep())` checks that theorem directly against the goal.
Explicit `use` remains useful when the specialized fact is needed inside another
proof operation or its arguments cannot be determined from the goal.

## Exact polynomial literals

`arithmetic.polynomials(name, base, coeff, indet, laws)` registers a polynomial
carrier over an explicitly registered rational profile. Its twelve named laws
are the eight ring laws and `coeff_zero`, `coeff_one`, `coeff_add`, and `coeff_mul`.
Every law is checked against the selected operations before publication.

`indeterminate(index)` constructs literal data, and `polynomial(coefficients,
variable=0)` accepts rational coefficients in ascending degree order. Empty
coefficients mean zero. Multiple indeterminates compose multivariate literals
using ordinary arithmetic. A symbolic theorem parameter still needs a theorem
for distribution.

<!-- example: docs/examples/library/polynomial_arithmetic.mojo -->

`setup.register_polynomials("polynomials")` supplies the record's base, coefficient
embedding, indeterminate operation, and law bundle to `Arithmetic.polynomials`.
It requires the client's chosen registration name and enables the same checked
canonical arithmetic as the full call.

The teaching setup reuses the [shared ring assumptions](#shared-ring-assumptions)
for both its rational base and its polynomial carrier, then adds the respective
order/inverse and coefficient laws. Its result retains all 28 axiom dependencies:
sixteen from the base and twelve from the polynomial structure. It does not
construct the standard rationals or a mathematical polynomial model. The example's
expected coefficients are supplied independently of the multiplication being checked.

<!-- source: docs/examples/library/polynomial_setup.mojo -->

### Share an exact rational base

The `polynomial_setup(s)` convenience call creates the original `Q` base and
`Polynomial` carrier. Its second overload accepts `base_kind`, `carrier_name`,
and `prefix`. Pass the carrier of a rational profile already registered in the
session; the helper retrieves that profile through `s.arithmetic(base_kind)`.
It checks rational-literal support before declaring the new polynomial carrier
or its twelve assumptions. It creates no further base laws or registration.

The carrier name identifies the new type; the prefix qualifies its operations
and axioms. Each caller then explicitly registers polynomial literals under a
fresh name. Two carriers can therefore share their coefficient base:

<!-- example: docs/examples/library/shared_polynomial_base.mojo -->

The session has one set of sixteen `Q` assumptions and twelve assumptions for
each polynomial carrier. The two carriers remain distinct: sharing a coefficient
base does not provide an implicit conversion between their polynomial values.

The first result has 28 dependencies. After the second polynomial registration,
the active canonical signature includes both registrations, so the second result
reports 40 dependencies. The saved first result retains its original 28. These
are the checked derivation's signature dependencies, not a claim that all forty
laws are mathematically necessary for that polynomial identity.

The supplied-base overload preserves `LibError`: an unbound base reports
`NO_MATCH`, symbolic-only and integer profiles report `UNSUPPORTED`, and a foreign
carrier reports `WRONG_KERNEL`. These checks precede polynomial declarations.
Setup remains an ordinary sequence of declarations: a later name collision or
budget failure can leave earlier declarations. Existing transactions provide
allocation rollback when needed.

## Theory snapshots and transactions

`session.snapshot()` captures the session's theory, completed-theorem
namespace, and arithmetic bindings as a `TheorySnapshot`; it needs every
transaction closed. `checkout(snapshot)` returns the session to it,
charging the rollback work; `rollback(snapshot)` does the same without
charging. Handles made after the snapshot are then stale. A snapshot
supports historical `fact(name)` and `theorem(name, target)` access.

<!-- example: docs/examples/library/theory_branches.mojo -->

`session.transaction()` opens a nested transaction. Close transactions in
reverse creation order. `discard()` restores the session to its state when
the transaction opened, and every handle made inside is stale.
`commit(expressions, facts, types, definitions, subsets, steps,
declarations)` keeps the session's work and returns a `Retained` object
with replacement lists in request order; proof rows are always kept.

<!-- example: docs/examples/library/transactions.mojo -->

Use replacements after commit: every other handle made inside the
transaction is stale. Drafts are not retention results; a proof modified
with objects made inside a transaction must be discarded or restored to an
earlier live checkpoint. The theorem namespace, profiles, generic
parameters, generated subset laws, and admission provenance survive the
commit with their evidence. Retrieve a retained arithmetic profile with
`session.arithmetic(retained_type)`. Logical `finish()` and `commit()` are
separate operations; unfinished drafts are not retainable. Transactions
require explicit closure rather than implicit destructor rollback.

`session.fork(work)` makes an independent session over a child of the
session's workspace; a session can fork any number of times.
`session.merge(fork)` commits the fork's work back when the parent has
declared nothing and made no variable since the fork. It is also refused when
a variable the fork made is one the parent made after the fork, at the same
binding site (`SHAPE`), or when the two sessions registered different claims of
one decider on one frame (`FORMAT`). A refused merge leaves the parent as it
was; the forks contract says which refusals also
close the fork.

## Work over a sealed snapshot

A theory built elsewhere, by another session, a Scalar profile, or Store,
becomes a session's starting point as a checked `Snapshot`:
`session.seal()` closes a session and returns its snapshot, and
`Session.open(snapshot, work)` opens a new session over it. Read the
declarations you need with `import_type`, `import_symbol`, and
`import_fact`, and take library theorems with `import_theorem`:

<!-- example: docs/examples/library/imported_theory.mojo -->

Imported facts behave like registered theorems: `use`, `apply`, and `exact` take
them, `Session.fact(name)` finds them, and `axioms()` names the imported axioms
a proof rests on. Bound variables get fresh display names, because the
stored statement keeps no binder names. `Fact.step()` exposes the checked
step for inspection, and `Session.export(theorem, name)` gives a theorem
with its checked proof for library publication. See the
import contract for
the forms it does not support.

## Scope and limits

The proof-authoring specification records the API, its
failure and lifetime rules, and the example acceptance mapping. All
transformations are explicit. Equality calculations and typed recipe holes are
supported; shared unresolved inference metavariables, mixed-relation chains,
and serialization of unfinished drafts are not. Checkpoints are in-process
logical snapshots, not durable storage.

The lower-level `judgment_shell` interfaces remain available alongside `Session`,
for example for the import forms a session does not support and for the
conversion and engine protocols. Class-level ACU notation, locales, a
constructed real-number theory, implicit ACU subset selection, recursive
definitions, and automatic simplification are outside the API; the
specification's deferred extensions
list them. See the [API reference](../reference/judgment_shell.md#proof-authoring)
for exact signatures.
