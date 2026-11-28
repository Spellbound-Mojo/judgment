"""Interactive proofs over the bank session: `Proof`, `Refinement` and `Calculation`.

`_DagProof` keeps a goal tree (`_DagGoalState`, `_DagProofState`), its structural goal paths and its goal
snapshots, over `Session`'s frames and steps: a goal's context is a `Frame`, a solution a `Step`, and
finishing a declared proof reconstructs one closed step from the tree and declares it with `prove_step`. The proof
records each frame it makes (a header premise, an introduced premise or variable, a claim, a case, an obtained witness
and property, a local definition and its equation) with its display text; a goal's display walks those records, so
it never reads the bank.

The operations: creating a proof (`dag_theorem`, `dag_proof`), the header (`given`, `goal`), inspection (`target`,
`obligations`, `current_goal`, `select`, `format`), the goal rules for implication and negation (`intro`),
conjunction and equivalence (`split`), universals (`intro_var`), existentials (`witness`) and disjunctions
(`choose_left`, `choose_right`), the forward `assume`, the fact operations `left`, `right` and `conjoin`, `exact`, and
both `finish`es (`_dag_proof_core`); the context and fact rules `have`, `rewrite` at a `Focus` (`lhs`, `rhs`,
`focus`, `at`), `define` and `defining_eq`, `cases`, `obtain`, `fact` and `variable`, `use`, `apply` (with its
inference and diagnostics, `_dag_proof_infer`), `suggest` with `Suggestion`, `assumption`, `refl` and `rfl`,
`truth`, `false_elim` and `contradiction` (`_dag_proof_rules`). A rewritten goal keeps its equation to the original
statement (`transport`), which closing it substitutes back.

The steps that change a goal in place: a focus's `to` (by evidence, or by a theorem whose arguments its endpoints and
premises determine), `rw` (with `reverse`), `change` and `unfold` (a local definition by its equation, a definition's
application by its equation at the head's type arguments, β-reduced in authored syntax), and the proof's `change`
(with an optional unfolding set) and `unfold`. Each carries the occurrence's equation up its path by congruence and
joins it to the goal's transport (`_advance`). The tactic steps `rw`, `change` and `unfold` and their data forms run
these rules.

Tactics (`_dag_proof_tactics`): `tactics` with its `Tactics` constructors and the `Tactic` combinators, `by` (a
tactic, a capped tactic, or a `Candidate` checked against its goal's revision token), `trial` and `compile` of
`TacticData`, reporting a `TacticReport`; `Goal.data` describes a goal for a data program. Forks: `fork` (the
draft copied into a fork of its session, with an optional `StopSignal` that each tactic step of the copy reads
first), `fork_cost`, `work_remaining` and `spend`, and `checkpoint` and `restore` with `Checkpoint`.

Evidence is a `Step` (a proof-local fact) or a `Fact` (a declared one, cited where it is used), and a forward
proof's `finish` returns its closed step. A variable that `intro_var` fixes is the proof's own: it is not a session
`bound_var`, so its name may repeat the binder's, and its name stays the proof's: the session's tables never record
it. Each proof also owns its syntax variables' names and construction frames (`bound_var`), copied by captures and
forks and restored by checkpoints. The session's low-level `bound_var` remains separate. Kernel refusals are
`KERNEL`, with the kernel's message, except where this module checks first (a witness's type, a declaration made
after the proof began). A claim's premise prints `name: [claim]` in the goal display, but the step `fact()` returns
prints as any named hypothesis, without `[claim]`. `suggest` lists the session's registered facts by name, in
registration order; a probe's rows are kept for the premises it returns, and a refused probe's are truncated. A
fork's own allowance also pays for its engine adopting the parent's declarations (`Session.fork`), and
`fork_cost` counts the bank session's tables and the handles of the draft that `fork` reads to refuse a stale one.
`restore` restores the proof's syntax-name reservations and construction frames without invalidating otherwise-live
expression handles or rolling the session back. It also refuses a checkpoint that a later return of the session (a
checkout) went below, as `KERNEL` (a stale snapshot's kind). `fork` refuses a draft that holds a stale handle, since
a fork's draft holds no handle of its parent.
"""
from std.collections import Dict
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import (
    NONE, CtxId, DeclId, HeadId, LocalId, NodeId, PoolId, ProofId, TheoryId, DECL_DEFINITION, DECL_PROVEN, T_DECL,
)
from termbank.dag import K_LOCAL

from ._authored_format import format_syntax, format_type
from .errors import LibError, LibErrorKind
from ._ws_state import _DagState, _OP_APPLY, _OP_EQ, _OP_NOT, _fact_key, _rollback, _DagTypeSyntax, _pool_string
from ._ws_rows import TypeExpr, _atom_row, _node_type, _pool, _settle
from ._ws_terms import _build_expr, _deepest_free, _first_tvars, _infix, _substitute, _substitute_all, _substitute_types
from ._ws_replay import _Author, _author_type, _ensure_authored, _entry_frame, _head_label
from ._ws_handles import Class, Definition, Expr, Fact, Frame, Step, _FRAME_FIX, implies
from .ws_session import Session
from ._dag_views import _decl_name
from ._dag_derived import (
    _cases, _contradiction, exists_elim, exists_intro, iff_intro, iff_left, iff_right, move_to, not_intro,
    _rewrite,
)
from .tactic_data import Candidate, ExprData, TacticData
from ._dag_proof_state import (
    Goal, _DagProofState, _revision_token,
)
from ._dag_proof_core import (
    _p_admit, _p_assume, _p_choose_left, _p_choose_right, _p_conjoin, _p_current_goal, _p_exact, _p_finish, _p_refresh, _p_format,
    _p_format_fact, _p_given, _p_goal, _p_intro, _p_intro_var, _p_left, _p_obligations, _p_right, _p_select, _p_split,
    _p_target, _p_type_var, _p_variables, _p_vars, _p_witness,
)
from ._dag_proof_rules import (
    Focus, Suggestion, _p_apply, _p_assumption, _p_cases, _p_change, _p_contradiction, _p_define, _p_defining_eq,
    _p_fact, _p_false_elim, _p_focus, _p_have, _p_lhs, _p_obtain, _p_refl, _p_rewrite, _p_rfl, _p_rhs, _p_suggest,
    _p_truth, _p_unfold, _p_use, _p_variable,
)
from ._dag_proof_tactics import (
    Checkpoint, Tactic, TacticReport, Tactics, _dag_attempt, _dag_checkpoint, _dag_compile, _dag_fork,
    _dag_fork_cost, _dag_restore, _data_expr, _fork_step,
)
from ._dag_refinement import ProofRecipe, _DagRefinement, _p_refine
from ._dag_calculation import _DagCalculation, _p_calc
from ._dag_transformation import Transformation, _p_transform
from .stop import StopSignal


def dag_theorem(d: Session, name: String) raises LibError -> _DagProof:
    """Start a named theorem header before declaring its goal, as `Session.theorem(name)`.

    Args:
        d: The session.
        name: The name declared only after checked completion.

    Returns:
        A header accepting given, then goal.

    Raises:
        LibError: For an empty or registered name, or resource exhaustion.
    """
    d._state[].fmt_charge(UInt64(name.byte_length()) + 2)
    if name.byte_length() == 0 or name in d._state[].tables.names:
        raise LibError(LibErrorKind.SHAPE, "theorem name is empty or already registered")
    var root = d.root()
    var state = ArcPointer(_DagProofState(d._state, root, None, name, False))
    return _DagProof(state^, 0, True)


def dag_theorem(d: Session, name: String, target: Expr) raises LibError -> _DagProof:
    """Start a named proof with its expected conclusion fixed in advance, as `Session.theorem(name, target)`.

    Args:
        d: The session.
        name: The name declared only on successful completion.
        target: The proposition to prove.

    Returns:
        An unfinished root proof.

    Raises:
        LibError: For a registered name, an invalid target or owner, or exhausted work.
    """
    # The header's root frame (a rebase row) goes with a refused goal (G9).
    var marks = d._marks()
    try:
        var proof = dag_theorem(d, name)
        proof.goal(target)
        return proof^
    except e:
        _rollback(d._state[], marks)
        raise e^


def dag_lemma(d: Session, name: String) raises LibError -> _DagProof:
    """Start a named lemma header before declaring its goal, as `Session.lemma(name)`.

    Args:
        d: The session.
        name: The name declared only after checked completion.

    Returns:
        A header accepting type_var, var, given, then goal.

    Raises:
        LibError: As `dag_theorem`.
    """
    return dag_theorem(d, name)


def dag_lemma(d: Session, name: String, target: Expr) raises LibError -> _DagProof:
    """Start a named lemma with its expected conclusion fixed in advance, as `Session.lemma(name, target)`.

    Args:
        d: The session.
        name: The name declared only on successful completion.
        target: The proposition to prove.

    Returns:
        An unfinished root proof.

    Raises:
        LibError: As `dag_theorem`.
    """
    return dag_theorem(d, name, target)


def dag_proof(d: Session) raises LibError -> _DagProof:
    """Start a forward proof whose conclusion is supplied to finish, as `Session.proof()`.

    Args:
        d: The session.

    Returns:
        A proof accepting explicit assumptions and derived facts.

    Raises:
        LibError: If the base frame cannot be made or work is exhausted.
    """
    d._state[].fmt_charge(2)
    var root = d.root()
    var state = ArcPointer(_DagProofState(d._state, root, None, "", True))
    return _DagProof(state^, 0, True)


struct Proof(Movable):
    """An incremental proof over a `Session`, or an explicitly selected subgoal, as `Proof`.

    Every step is a checked session step. A failed operation leaves the goal tree and the session's rows as they
    were (G9); spent work remains.
    """

    var _state: ArcPointer[_DagProofState]
    var _goal: Int
    var _root: Bool
    var _premise: Optional[Step]

    def __init__(out self, var _state: ArcPointer[_DagProofState], _goal: Int, _root: Bool,
                 _premise: Optional[Step] = None):
        """Internal constructor; create proofs with `dag_theorem` or `dag_proof`.

        Args:
            _state: Owned proof state.
            _goal: Selected goal index.
            _root: Whether this handle may finish the complete proof.
            _premise: The retained local premise of a handle from have, rewrite or cases.
        """
        self._state = _state^
        self._goal = _goal
        self._root = _root
        self._premise = _premise

    def type_var(mut self, name: String, sort: List[Class] = List[Class]()) raises LibError -> TypeExpr:
        """Declare a type parameter in this proof's header, as `Proof.type_var`.

        Args:
            name: A unique name within this header.
            sort: The classes the parameter belongs to (Definition Y-11); empty by default.

        Returns:
            The type parameter. The theorem's positional type arguments follow the header's order, unused parameters
            included.

        Raises:
            LibError: For a fixed header, a used name, a class of another session, or exhaustion.
        """
        var g = self._goal
        var r = _p_type_var(self._state, g, self._root, name, sort)
        self._goal = g
        return r^

    def var(mut self, name: String, kind: TypeExpr) raises LibError -> Expr:
        """Introduce an arbitrary term parameter before declaring the goal.

        Args:
            name: A unique header name.
            kind: Its type, global or parameterized in this proof's scope.

        Returns:
            A local expression; named completion universally quantifies it, including an unused parameter.

        Raises:
            LibError: For a fixed header, invalid name, stale or foreign type, incompatible proof scope, an
                invisible type, or exhausted work. Failure leaves the header and session rows unchanged.
        """
        var g = self._goal
        var result = _p_variables(self._state, g, self._root, [name], kind)
        self._goal = g
        return result.pop()

    def bound_var(self, name: String, kind: TypeExpr) raises LibError -> Expr:
        """Create a proof-owned syntax variable for an explicit lambda, forall or exists expression.

        Args:
            name: A fresh syntax name, distinct from this proof's header and visible local/declaration names.
            kind: A live type available in the selected context, with only this proof's rigid parameters.

        Returns:
            A construction variable below the selected context, distinct from every variable the session records
            over that frame (its local's name is `variant` of `name`), without a theorem parameter, assumption,
            goal-frame change or new proof authority. Bind it before using the result as a goal or evidence;
            create syntax variables after the header parameters they may reference.

        Raises:
            LibError: For an inactive proof, invalid name, foreign/stale/invisible type, incompatible rigid scope,
                stale construction frame or exhausted work. Failure leaves reservations and construction frames
                unchanged. Spent work stays spent.
        """
        return self._state[]._bound_var(self._goal, name, kind)

    def vars(mut self, names: String, kind: TypeExpr) raises LibError -> List[Expr]:
        """Introduce a whitespace-separated batch of term parameters atomically.

        Args:
            names: Nonempty whitespace-separated unique names.
            kind: Their common type.

        Returns:
            The parameters in input order.

        Raises:
            LibError: As `var`, or for an empty batch or repeated name. No partial batch is published.
        """
        var g = self._goal
        var result = _p_vars(self._state, g, self._root, names, kind)
        self._goal = g
        return result^

    def prop(mut self, name: String) raises LibError -> Expr:
        """Introduce an arbitrary proposition parameter in the proof header.

        Args:
            name: Its unique header name.

        Returns:
            A local proposition, generalized on named completion.

        Raises:
            LibError: For a fixed header, invalid name, or exhausted work.
        """
        var kind = self._state[]._session().prop_type()
        return self.var(name, kind)

    def props(mut self, names: String) raises LibError -> List[Expr]:
        """Introduce a whitespace-separated batch of proposition parameters atomically.

        Args:
            names: Nonempty whitespace-separated unique header names.

        Returns:
            An ordered list of arbitrary proposition parameters.

        Raises:
            LibError: For invalid names, a fixed header, or exhausted work.
        """
        var kind = self._state[]._session().prop_type()
        return self.vars(names, kind)

    def format_fact(self, fact: Step) raises LibError -> String:
        """Render a fact, with what the proof knows of it.

        A premise of this proof (`given`, `intro`, `have`, `rewrite`, `cases`, `obtain`, `define`, `assume`) prints
        as a premise, a claim's with its `[claim]` marker; any other step prints as `Step.format`.

        Args:
            fact: A step of this proof's session.

        Returns:
            The text.

        Raises:
            LibError: `WRONG_KERNEL` for another session's step; `KERNEL` for a stale one; `LIMIT`.
        """
        var g = self._goal
        var r = _p_format_fact(self._state, g, self._root, fact)
        return r^

    def format_fact(self, fact: Fact) raises LibError -> String:
        """Render a declared fact: a theorem a proof declared with type parameters lists
        them in its header's order, `[B, A] ⊢ φ`; any other fact prints as `Fact.format`.

        Args:
            fact: A fact of this proof's session.

        Returns:
            The text.

        Raises:
            LibError: `WRONG_KERNEL` for another session's fact; `KERNEL` for a stale one; `LIMIT`.
        """
        var g = self._goal
        var r = _p_format_fact(self._state, g, self._root, fact)
        return r^

    def given(mut self, name: String, proposition: Expr) raises LibError -> Step:
        """Declare a named header premise, preserved even when unused.

        Args:
            name: A unique header name for the premise.
            proposition: A proposition in the current header context.

        Returns:
            Its hypothesis, usable in the eventual proof body.

        Raises:
            LibError: For a fixed or forward header, an invalid name, proposition or scope, or limits.
        """
        var g = self._goal
        var r = _p_given(self._state, g, self._root, name, proposition)
        self._goal = g
        return r^

    def goal(mut self, target: Expr) raises LibError:
        """Fix the theorem header and its expected body proposition.

        Args:
            target: The proposition to prove in the complete header context.

        Raises:
            LibError: For a fixed or forward header, an invalid target or scope, or limits. Failure leaves the
                header editable.
        """
        var g = self._goal
        _p_goal(self._state, g, self._root, target)
        self._goal = g

    def target(self) raises LibError -> Expr:
        """Read the selected goal's current statement.

        Returns:
            Its authored expression.

        Raises:
            LibError: For a forward proof or a header without a declared target.
        """
        var g = self._goal
        var r = _p_target(self._state, g, self._root)
        return r^

    def obligations(self) raises LibError -> List[Goal]:
        """Snapshot every open or deferred obligation in the whole proof.

        Returns:
            Goals in stable creation order. A finished proof returns an empty list; an empty list before finish
            means ready for reconstruction.

        Raises:
            LibError: For a forward or header proof, or exhausted work. Inspection changes nothing.
        """
        var g = self._goal
        var r = _p_obligations(self._state, g, self._root)
        return r^

    def current_goal(self) raises LibError -> Goal:
        """Snapshot exactly this handle's selected outstanding goal and context.

        Returns:
            An immutable goal with its identity, path, status, target, variables and assumptions.

        Raises:
            LibError: For a header, forward or finished proof, a solved or replaced selection, or limits.
        """
        var g = self._goal
        var r = _p_current_goal(self._state, g, self._root)
        return r^

    def select(self, name: String) raises LibError -> Self:
        """Select the unique outstanding goal with this final path component.

        Args:
            name: A branch name; the main continuation uses the theorem name when its path is empty.

        Returns:
            A subgoal handle, without changing this handle or proving anything.

        Raises:
            LibError: `SHAPE` for an ambiguous name or an unavailable proof; `NO_MATCH` when absent; `LIMIT`.
        """
        var g = self._goal
        var r = _p_select(self._state, g, self._root, name)
        return Self(self._state.copy(), r, False)

    def select(self, path: List[String]) raises LibError -> Self:
        """Select an outstanding goal by its complete structural path.

        Args:
            path: Components returned by `Goal.path`, relative to the theorem root; the empty path selects the
                main continuation.

        Returns:
            An ordinary subgoal handle, from a fresh lookup in the current tree.

        Raises:
            LibError: `NO_MATCH` when the path is not outstanding; `SHAPE` for an unavailable proof; `LIMIT`.
        """
        var g = self._goal
        var r = _p_select(self._state, g, self._root, path)
        return Self(self._state.copy(), r, False)

    def select(self, goal: Goal) raises LibError -> Self:
        """Open a handle to the current state of the same outstanding goal.

        Args:
            goal: A snapshot from this proof's obligations.

        Returns:
            An ordinary subgoal handle; solved or replaced goals are refused instead of retargeted.

        Raises:
            LibError: `WRONG_KERNEL` for another session's goal; `SHAPE` for another proof's, a finished proof or a
                goal no longer outstanding; `LIMIT`.
        """
        var g = self._goal
        var r = _p_select(self._state, g, self._root, goal)
        return Self(self._state.copy(), r, False)

    def format(self) raises LibError -> String:
        """Describe all outstanding goals and their local contexts.

        Returns:
            Text distinguishing outstanding obligations, ready to finish, and finished.

        Raises:
            LibError: For a forward or header proof, or limits.
        """
        var g = self._goal
        var r = _p_format(self._state, g, self._root)
        return r^

    def intro(mut self, var name: String = "h", fresh: Bool = False) raises LibError -> Step:
        """Introduce an implication or negation premise.

        Args:
            name: A display name for the returned assumption.
            fresh: Use the first of name, name_1, name_2, ... that no visible header name, premise, variable or
                declaration uses; it depends only on those names. Without it the name is taken as given.

        Returns:
            The assumption's hypothesis, under the new goal's frame. A negation introduces its positive proposition
            and leaves False to prove.

        Raises:
            LibError: Unless the active target is an implication or negation, for an empty or reserved fresh name,
                or on exhaustion. Failure preserves the goal and context.
        """
        var g = self._goal
        var r = _p_intro(self._state, g, self._root, name^, fresh)
        self._goal = g
        return r^

    def intro_var(mut self, var name: String = "x", fresh: Bool = False) raises LibError -> Expr:
        """Open a universal goal with an arbitrary variable fixed over the goal's frame.

        The variable is distinct from every variable the session records over that frame: its local's name is
        `variant` of `name`, and `name` its label. It occurs in no term usable at the goal's frame, so the
        eigenvariable condition holds whatever its name.

        Args:
            name: A fresh proof-local name; it may reuse the target binder's name. A reserved name (one that begins
                with `·`) is refused.
            fresh: Use the first of name, name_1, name_2, ... that no visible header name, premise, variable or
                declaration uses, instead of refusing a used name.

        Returns:
            The variable, usable in the new goal. Finish restores the original universal statement.

        Raises:
            LibError: For a nonuniversal or inactive goal, an invalid name, or limits. Failure leaves the selected
                goal and the proof's names unchanged.
        """
        var g = self._goal
        var r = _p_intro_var(self._state, g, self._root, name^, fresh)
        self._goal = g
        return r^

    def witness(mut self, value: Expr) raises LibError:
        """Reduce an existential goal to its predicate at an explicit witness.

        Args:
            value: A correctly typed expression available in the selected context.

        Raises:
            LibError: For a nonexistential or inactive goal, an invalid witness, or limits. Failure leaves the
                selected goal unchanged; success still requires a proof of the resulting predicate.
        """
        var g = self._goal
        _p_witness(self._state, g, self._root, value)
        self._goal = g

    def split(mut self) raises LibError -> List[Self]:
        """Split a conjunction or equivalence into two explicit subgoals.

        Returns:
            Left and right conjuncts, or the forward and backward implications of an equivalence, in that order.

        Raises:
            LibError: Unless the target is a conjunction or equivalence, or on exhaustion. Failure preserves the
                goal tree and selection.
        """
        var g = self._goal
        var r = _p_split(self._state, g, self._root)
        self._goal = g
        var result = List[Self]()
        for i in r:
            result.append(Self(self._state.copy(), i, False))
        return result^

    def choose_left(mut self) raises LibError:
        """Reduce a disjunction goal to its left proposition.

        The same handle selects the new obligation in the unchanged context; finish reconstructs the disjunction by
        ∨-introduction once the selected proposition is proved.

        Raises:
            LibError: For an inactive or forward goal, a target other than a disjunction, or exhausted work. Failure
                preserves the goal tree and selection.
        """
        var g = self._goal
        _p_choose_left(self._state, g, self._root)
        self._goal = g

    def choose_right(mut self) raises LibError:
        """Reduce a disjunction goal to its right proposition.

        The same handle selects the new obligation in the unchanged context; finish reconstructs the disjunction by
        ∨-introduction once the selected proposition is proved.

        Raises:
            LibError: For an inactive or forward goal, a target other than a disjunction, or exhausted work. Failure
                preserves the goal tree and selection.
        """
        var g = self._goal
        _p_choose_right(self._state, g, self._root)
        self._goal = g

    def assume(mut self, proposition: Expr) raises LibError -> Step:
        """Add an assumption to a forward proof.

        Args:
            proposition: The proposition to assume.

        Returns:
            Its hypothesis.

        Raises:
            LibError: For a declared goal, an invalid scope or owner, or exhausted work.
        """
        var g = self._goal
        var r = _p_assume(self._state, g, self._root, proposition)
        self._goal = g
        return r^

    def left(self, fact: Step) raises LibError -> Step:
        """Extract a left conjunct or an equivalence's forward implication.

        Args:
            fact: Conjunction or equivalence evidence visible in this context.

        Returns:
            Its left conjunct, or the implication from left to right, under the goal's frame.

        Raises:
            LibError: For an incorrect shape, owner or scope, or exhausted work.
        """
        var g = self._goal
        var r = _p_left(self._state, g, self._root, fact)
        return r^

    def right(self, fact: Step) raises LibError -> Step:
        """Extract a right conjunct or an equivalence's reverse implication.

        Args:
            fact: Conjunction or equivalence evidence visible in this context.

        Returns:
            Its right conjunct, or the implication from right to left, under the goal's frame.

        Raises:
            LibError: For an incorrect shape, owner or scope, or exhausted work.
        """
        var g = self._goal
        var r = _p_right(self._state, g, self._root, fact)
        return r^

    def conjoin(self, left: Step, right: Step) raises LibError -> Step:
        """Combine two visible facts by conjunction introduction.

        Args:
            left: Evidence for the left conjunct.
            right: Evidence for the right conjunct.

        Returns:
            Evidence for their conjunction, under the goal's frame.

        Raises:
            LibError: For an incompatible scope or owner, or exhausted work.
        """
        var g = self._goal
        var r = _p_conjoin(self._state, g, self._root, left, right)
        return r^

    def exact(mut self, fact: Step) raises LibError:
        """Close the selected goal with evidence of its stated proposition.

        Args:
            fact: Evidence available in this goal's context.

        Raises:
            LibError: For an inactive or mismatched goal, a wrong scope, or exhausted work.
        """
        var g = self._goal
        _p_exact(self._state, g, self._root, fact)
        self._goal = g

    def exact(mut self, fact: Fact) raises LibError:
        """Close the selected goal with a declared fact of its stated proposition.

        Args:
            fact: An axiom or theorem of this session, cited in the goal's context.

        Raises:
            LibError: For an inactive or mismatched goal, a generic fact, or exhausted work.
        """
        var g = self._goal
        _p_exact(self._state, g, self._root, fact)
        self._goal = g

    def refresh(mut self) raises LibError:
        """Adopt later declarations in every surviving goal of this draft.

        The canonical signature must agree with the captured one. Success invalidates earlier foci and
        suggestions while preserving the identities of the proof's fixed variables and assumptions.

        Raises:
            LibError: SHAPE for a forward, header or finished proof, incompatible theory, or changed canonical
                signature; LIMIT for exhausted work or revision capacity; KERNEL for a stale or refused frame.
        """
        _p_refresh(self._state)

    def finish(mut self) raises LibError -> Fact:
        """Check every subgoal and declare the exact original theorem.

        Returns:
            The theorem, its statement the header's premises over the declared goal.

        Raises:
            LibError: For open or deferred goals, a repeated finish, a child handle, a registered theorem name, or
                exhaustion. Failure leaves the proof and the session's rows unchanged.
        """
        var g = self._goal
        var r = _p_finish(self._state, g, self._root)
        self._goal = g
        return r^

    def finish(mut self, fact: Step) raises LibError -> Step:
        """Finish a forward proof, discharging only its used assumptions.

        Args:
            fact: The final visible fact.

        Returns:
            The closed step, its unused assumptions skipped. The session declares a theorem only under a name
            (`prove_step`), so the evidence is returned as a step; `exact` and the session's rules take it as they
            take any step.

        Raises:
            LibError: For declared or inactive proofs, scope or owner errors, or exhaustion.
        """
        var g = self._goal
        var r = _p_finish(self._state, g, self._root, fact)
        self._goal = g
        return r^

    def finish(mut self, fact: Fact) raises LibError -> Step:
        """Finish a forward proof with a declared fact.

        Args:
            fact: An axiom or theorem of this session.

        Returns:
            The closed step, its unused assumptions skipped: a `Step`, as `finish(step)`.

        Raises:
            LibError: For declared or inactive proofs, a generic fact, or exhaustion.
        """
        var g = self._goal
        var r = _p_finish(self._state, g, self._root, fact)
        self._goal = g
        return r^

    def fact(self) raises LibError -> Step:
        """Read the retained local premise of a handle from have, rewrite or cases.

        Returns:
            For have or rewrite, the continuation's claim premise; for cases, the branch's assumption.

        Raises:
            LibError: Unless this handle came from have, rewrite or cases, or on exhaustion.
        """
        self._state[]._charge()
        if not self._premise:
            raise LibError(LibErrorKind.SHAPE, "fact requires a handle returned by have, rewrite, or cases")
        return self._premise.value()

    def fact(self, name: String) raises LibError -> Step:
        """Find a unique named local premise in the selected outstanding context.

        Args:
            name: The name given by given, intro, cases, have, rewrite, or obtain's property.

        Returns:
            Its hypothesis, in this goal's context.

        Raises:
            LibError: `NO_MATCH` for an absent name; `SHAPE` for duplicate visible names or an inactive selection;
                `LIMIT`.
        """
        var g = self._goal
        var r = _p_fact(self._state, g, self._root, name)
        return r^

    def variable(self, name: String) raises LibError -> Expr:
        """Find a unique named variable in the selected outstanding context.

        Args:
            name: The name given by intro_var, obtain or define.

        Returns:
            The variable, usable in this goal and its descendants.

        Raises:
            LibError: `NO_MATCH` for an absent name; `SHAPE` for duplicate visible names or an inactive selection;
                `LIMIT`.
        """
        var g = self._goal
        var r = _p_variable(self._state, g, self._root, name)
        return r^

    def truth(self) raises LibError -> Step:
        """Construct evidence of True in the selected context.

        Returns:
            A step usable with exact or forward proof operations.

        Raises:
            LibError: For an inactive proof or exhausted resources.
        """
        var g = self._goal
        var r = _p_truth(self._state, g, self._root)
        return r^

    def false_elim(self, contradiction: Step, target: Expr) raises LibError -> Step:
        """Derive a proposition from evidence of False.

        Args:
            contradiction: Visible evidence of False.
            target: The proposition to derive in this proof context.

        Returns:
            Evidence of the target.

        Raises:
            LibError: For wrong owners, scopes, types, evidence, or limits.
        """
        var g = self._goal
        var r = _p_false_elim(self._state, g, self._root, contradiction, target)
        return r^

    def contradiction(self, negative: Step, positive: Step) raises LibError -> Step:
        """Derive False from evidence of a proposition and of its negation.

        Args:
            negative: Visible evidence of a negation.
            positive: Visible evidence of exactly its proposition.

        Returns:
            False, for exact, false_elim or a forward proof.

        Raises:
            LibError: For mismatched propositions, unavailable evidence, owners, scopes, or exhausted work.
        """
        var g = self._goal
        var r = _p_contradiction(self._state, g, self._root, negative, positive)
        return r^

    def refl(self, expression: Expr) raises LibError -> Step:
        """Construct reflexivity evidence without closing the goal.

        Args:
            expression: A visible expression of this session.

        Returns:
            Its equality to itself.

        Raises:
            LibError: For an incorrect owner or scope, or exhausted work.
        """
        var g = self._goal
        var r = _p_refl(self._state, g, self._root, expression)
        return r^

    def lhs(self) raises LibError -> Focus:
        """Select the left side of the active equality goal.

        Returns:
            A versioned focus.

        Raises:
            LibError: Unless this is an active equality goal.
        """
        var g = self._goal
        var r = _p_lhs(self._state, g, self._root)
        return r^

    def rhs(self) raises LibError -> Focus:
        """Select the right side of the active equality goal.

        Returns:
            A versioned focus.

        Raises:
            LibError: Unless this is an active equality goal.
        """
        var g = self._goal
        var r = _p_rhs(self._state, g, self._root)
        return r^

    def transform(self, expression: Expr) raises LibError -> Transformation:
        """Start an independent expression transformation in the selected proof context.

        Args:
            expression: The visible expression to transform.

        Returns:
            A transformation with checked equality evidence, leaving this proof unchanged.

        Raises:
            LibError: For an inactive proof, invalid ownership, lifetime or scope, or exhausted work.
        """
        return _p_transform(self._state, self._goal, expression)

    def calc(self, start: Expr) raises LibError -> Calculation:
        """Start an independent equality chain with checked or deferred steps in the selected context.

        Args:
            start: The first expression, visible in this selected context.

        Returns:
            A calculation yielding a checked local step without changing or finishing its parent proof.

        Raises:
            LibError: For an inactive goal, invalid ownership, lifetime or scope, or exhausted work.
        """
        return Calculation(_p_calc(self._state, self._goal, start))

    def focus(self) raises LibError -> Focus:
        """Select the entire active proposition.

        Returns:
            A versioned focus.

        Raises:
            LibError: For inactive or forward goals, or exhaustion.
        """
        var g = self._goal
        var r = _p_focus(self._state, g, self._root)
        return r^

    def change(mut self, target: Expr, unfold: List[Definition] = List[Definition]()) raises LibError:
        """Replace the target by a convertible one, as `Proof.change`.

        Args:
            target: The convertible replacement proposition.
            unfold: Transparent definitions the conversion may unfold; none by default.

        Raises:
            LibError: For an inactive goal, scope or owner errors, or a failed conversion. Failure leaves the goal
                and the session's rows unchanged.
        """
        var g = self._goal
        _ = _p_change(self._state, g, self._root, target, unfold, False)
        self._goal = g

    def unfold(mut self, definition: Definition) raises LibError:
        """Expand one definition at the root of the active target, as `Proof.unfold(definition)`.

        Args:
            definition: The transparent or opaque definition at the target's head.

        Raises:
            LibError: For an inactive goal, a different head, scope errors, or limits. Failure leaves the goal and
                the session's rows unchanged; nested calls are not expanded.
        """
        var g = self._goal
        _p_unfold(self._state, g, self._root, definition)
        self._goal = g

    def unfold(mut self, symbol: Expr) raises LibError:
        """Expand a local definition at the root of the selected proposition, as `Proof.unfold(symbol)`.

        Args:
            symbol: A visible symbol returned by define.

        Raises:
            LibError: For an inactive goal, a different head, an invalid scope, or limits. Failure leaves the goal
                and the session's rows unchanged.
        """
        var g = self._goal
        _p_unfold(self._state, g, self._root, symbol)
        self._goal = g

    def rfl(mut self) raises LibError:
        """Close an equality goal by reflexivity and conversion.

        Raises:
            LibError: If the sides differ, the goal is inactive, or work is exhausted.
        """
        var g = self._goal
        _p_rfl(self._state, g, self._root)
        self._goal = g

    def assumption(mut self) raises LibError:
        """Close the selected goal with an exactly matching visible assumption.

        Raises:
            LibError: `NO_MATCH` when no assumption matches; for inactive goals or exhausted work.
        """
        var g = self._goal
        _p_assumption(self._state, g, self._root)
        self._goal = g

    def sorry(mut self) raises LibError:
        """Defer this goal without creating evidence or allowing finish.

        Raises:
            LibError: If the goal is inactive, forward, or work is exhausted.
        """
        self._state[]._defer(self._goal)

    def admit(mut self, name: String, reason: String) raises LibError:
        """Explicitly assume this scoped obligation and record its admission, as `Proof.admit`.

        Args:
            name: A fresh global admission name, distinct from the theorem name.
            reason: A nonempty explanation retained in dependency inspection.

        Raises:
            LibError: For inactive/forward goals, invalid names, changed canonical signatures, or exhaustion.
        """
        var g = self._goal
        _p_admit(self._state, g, self._root, name, reason)
        self._goal = g

    def refine(mut self, plan: ProofRecipe) raises LibError -> Refinement:
        """Check a typed partial recipe and expose its named proof obligations.

        Args:
            plan: A recipe of checked facts and explicit proposition holes.

        Returns:
            Stable named handles. Equal names share an obligation only for the same proposition.

        Raises:
            LibError: For a wrong conclusion, malformed rule, unavailable fact, invalid hole name or scope,
                foreign ownership, or exhaustion. Failure publishes no goals or names.
        """
        var selected = self._goal
        var result = _p_refine(self._state, selected, self._root, plan)
        self._goal = selected
        return Refinement(result^)

    def resume(mut self) raises LibError:
        """Reactivate the deferred goal selected by this handle.

        Raises:
            LibError: Unless this handle selects an unfinished deferred goal, or on exhausted work or revisions.
                Failure preserves the draft; success invalidates its old foci and candidate revision token.
        """
        self._state[]._resume(self._goal)

    def have(mut self, name: String, proposition: Expr) raises LibError -> Self:
        """Create a named intermediate claim and continue under its local premise.

        Args:
            name: A fresh name in the selected context.
            proposition: The claim to prove, well scoped in that context.

        Returns:
            A separate handle for the claim. The receiving handle advances to a continuation where the claim's
            `fact()` is a local premise. Both obligations must be proved before the root can finish.

        Raises:
            LibError: For inactive or forward goals, invalid names, proposition owner, type or scope errors, or
                exhaustion. Failure changes no goal or name reservation.
        """
        var g = self._goal
        var r = _p_have(self._state, g, self._root, name, proposition)
        self._goal = g
        return Self(self._state.copy(), r[0], False, r[1])

    def rewrite(mut self, name: String, at: Focus, to: Expr) raises LibError -> Self:
        """Rewrite one occurrence and keep its equality as a named obligation.

        Args:
            name: A fresh claim name, as have's.
            at: A current focus on this handle's selected goal.
            to: The replacement, of the same type and visible in the original context.

        Returns:
            A claim handle whose target is the selected expression's equality with the replacement. The receiving
            handle advances to the rewritten continuation, where the claim's `fact()` is a local premise.

        Raises:
            LibError: For inactive or forward goals, mismatched or stale selections, invalid names, types, scopes,
                owners, or exhausted work. Failure preserves the goal tree, the focus and the names.
        """
        var g = self._goal
        var r = _p_rewrite(self._state, g, self._root, name, at, to)
        self._goal = g
        return Self(self._state.copy(), r[0], False, r[1])

    def define(mut self, name: String, body: Expr) raises LibError -> Expr:
        """Name a local expression and continue in its definition's scope.

        Args:
            name: A fresh name in the selected goal's context.
            body: The expression to abbreviate, visible there.

        Returns:
            A local symbol of the body's type. `defining_eq` reads its equation. Completion eliminates the symbol
            and the equation through the session's rules, with no global axiom.

        Raises:
            LibError: For inactive or forward goals, invalid names, owner or scope errors, or exhaustion. Failure
                preserves all logical state.
        """
        var g = self._goal
        var r = _p_define(self._state, g, self._root, name, body)
        self._goal = g
        return r^

    def defining_eq(self, symbol: Expr) raises LibError -> Step:
        """Read a local definition's equation in the selected scope.

        Args:
            symbol: A symbol returned by define on this proof.

        Returns:
            Its equation's hypothesis.

        Raises:
            LibError: For foreign, unavailable or non-definition symbols, a finished proof, or exhaustion.
        """
        var g = self._goal
        var r = _p_defining_eq(self._state, g, self._root, symbol)
        return r^

    def cases(mut self, disjunction: Step, left_name: String = "left",
              right_name: String = "right") raises LibError -> List[Self]:
        """Prove the selected goal in two separately scoped cases of a disjunction.

        Args:
            disjunction: Visible evidence of a disjunction.
            left_name: A fresh name for the left case's assumption.
            right_name: A fresh name for the right case's assumption; the two may coincide.

        Returns:
            The left and right handles, each retaining its assumption through `fact()`.

        Raises:
            LibError: For inactive or forward goals, invalid evidence, a non-disjunction, conflicting names, or
                exhausted work. Failure publishes neither case.
        """
        var g = self._goal
        var r = _p_cases(self._state, g, self._root, disjunction, left_name, right_name)
        self._goal = g
        var goals = r[0].copy()
        var premises = r[1].copy()
        var result = List[Self]()
        for i in range(len(goals)):
            result.append(Self(self._state.copy(), goals[i], False, premises[i]))
        return result^

    def cases(mut self, disjunction: Fact, left_name: String = "left",
              right_name: String = "right") raises LibError -> List[Self]:
        """Prove the selected goal in the cases of a declared disjunction, as `cases` of a step.

        Args:
            disjunction: A declared disjunction.
            left_name: A fresh name for the left case's assumption.
            right_name: A fresh name for the right case's assumption.

        Returns:
            The left and right handles.

        Raises:
            LibError: As `cases` of a step.
        """
        var g = self._goal
        var r = _p_cases(self._state, g, self._root, disjunction, left_name, right_name)
        self._goal = g
        var goals = r[0].copy()
        var premises = r[1].copy()
        var result = List[Self]()
        for i in range(len(goals)):
            result.append(Self(self._state.copy(), goals[i], False, premises[i]))
        return result^

    def obtain(mut self, existence: Step, var name: String = "w", var property: String = "",
               fresh: Bool = False) raises LibError -> Tuple[Expr, Step]:
        """Use an existential fact through a scoped witness and its property.

        Args:
            existence: Visible evidence of an existential proposition.
            name: A fresh local name for the witness.
            property: A fresh name for the property's assumption; empty leaves it unnamed. It differs from `name`.
            fresh: Use, for the witness and then for a named property, the first of name, name_1, name_2, ... that
                no visible name uses, instead of refusing a used name.

        Returns:
            The witness and its property's hypothesis. The selected goal continues in their scope.

        Raises:
            LibError: For an inactive or forward goal, non-existential or unavailable evidence, invalid names, or
                exhausted work. Failure changes no goal or name reservation.
        """
        var g = self._goal
        var r = _p_obtain(self._state, g, self._root, existence, name^, property^, fresh)
        self._goal = g
        return r^

    def obtain(mut self, existence: Fact, var name: String = "w", var property: String = "",
               fresh: Bool = False) raises LibError -> Tuple[Expr, Step]:
        """Use a declared existential fact, as `obtain` of a step.

        Args:
            existence: A declared existential.
            name: A fresh local name for the witness.
            property: A fresh name for the property's assumption, or empty.
            fresh: Choose fresh names instead of refusing used ones.

        Returns:
            The witness and its property's hypothesis.

        Raises:
            LibError: As `obtain` of a step.
        """
        var g = self._goal
        var r = _p_obtain(self._state, g, self._root, existence, name^, property^, fresh)
        self._goal = g
        return r^

    def use(self, theorem: Step, type_args: List[TypeExpr] = List[TypeExpr](),
            terms: List[Expr] = List[Expr](), using: List[Step] = List[Step]()) raises LibError -> Step:
        """Specialize a proof-local fact and discharge a prefix of its premises.

        Args:
            theorem: A visible local fact.
            type_args: Explicit type arguments; a local fact has none.
            terms: Arguments for successive outer universal quantifiers.
            using: Evidence for successive outer implications; a terminal negation consumes its proposition and
                yields False.

        Returns:
            Evidence of the residual statement, under the goal's frame.

        Raises:
            LibError: For a finished proof, wrong argument counts, types or scopes, or exhausted work. Failure
                changes nothing.
        """
        var g = self._goal
        var r = _p_use(self._state, g, self._root, theorem, type_args, terms, using)
        return r^

    def use(self, theorem: Fact, type_args: List[TypeExpr] = List[TypeExpr](),
            terms: List[Expr] = List[Expr](), using: List[Step] = List[Step]()) raises LibError -> Step:
        """Specialize a declared fact and discharge a prefix of its premises.

        Args:
            theorem: An axiom or theorem of this session.
            type_args: Explicit type arguments in its parameters' order; when omitted, every parameter the terms and
                premises determine is inferred.
            terms: Arguments for successive outer universal quantifiers.
            using: Evidence for successive outer implications.

        Returns:
            Evidence of the residual statement, under the goal's frame.

        Raises:
            LibError: As `use` of a step; `SHAPE` for type arguments that cannot be inferred.
        """
        var g = self._goal
        var r = _p_use(self._state, g, self._root, theorem, type_args, terms, using)
        return r^

    def suggest(self, prefix: String = "", limit: Int = 20) raises LibError -> List[Suggestion]:
        """Inspect applicable registered facts without changing the draft.

        Args:
            prefix: Optional name prefix.
            limit: Maximum candidates, in registration order.

        Returns:
            Application plans with their inferred arguments and remaining premises.

        Raises:
            LibError: For inactive goals, negative limits, or exhaustion. No candidate changes the proof.
        """
        var g = self._goal
        var r = _p_suggest(self._state, g, self._root, prefix, limit)
        return r^

    def apply(mut self, suggestion: Suggestion) raises LibError -> List[Self]:
        """Apply a discovered plan after rechecking its goal and evidence.

        Args:
            suggestion: A candidate from this exact selected goal and revision.

        Returns:
            The premise obligations of the application.

        Raises:
            LibError: For foreign or stale plans, invalid evidence, or exhaustion.
        """
        var g = self._goal
        var r = _p_apply(self._state, g, self._root, suggestion)
        self._goal = g
        var result = List[Self]()
        for i in r:
            result.append(Self(self._state.copy(), i, False))
        return result^

    def apply(mut self, theorem: Fact, type_args: List[TypeExpr] = List[TypeExpr](),
              terms: List[Expr] = List[Expr](),
              using: List[Step] = List[Step]()) raises LibError -> List[Self]:
        """Reduce the selected goal to a declared fact's unproved premises.

        Args:
            theorem: An axiom or theorem of this session.
            type_args: Explicit type arguments, or omitted for unambiguous inference.
            terms: Arguments for successive outer universal quantifiers; when omitted, inferred from the conclusion.
            using: Evidence for a prefix of the implication premises; the others become subgoals. Applying a
                negation to False exposes its proposition as a premise.

        Returns:
            Subgoal handles in premise order, in the original context; none means the goal is solved.

        Raises:
            LibError: For inactive or forward goals, invalid arguments or evidence, missing universal arguments,
                `NO_MATCH` for a different conclusion, or exhausted work. Failure preserves the proof.
        """
        var g = self._goal
        var r = _p_apply(self._state, g, self._root, theorem, type_args, terms, using)
        self._goal = g
        var result = List[Self]()
        for i in r:
            result.append(Self(self._state.copy(), i, False))
        return result^

    def apply(mut self, theorem: Step, type_args: List[TypeExpr] = List[TypeExpr](),
              terms: List[Expr] = List[Expr](),
              using: List[Step] = List[Step]()) raises LibError -> List[Self]:
        """Reduce the selected goal to a local fact's unproved premises, as `apply` of a declared fact.

        Args:
            theorem: A visible local fact.
            type_args: Explicit type arguments; a local fact has none.
            terms: Arguments for successive outer universal quantifiers.
            using: Evidence for a prefix of the implication premises.

        Returns:
            Subgoal handles in premise order.

        Raises:
            LibError: As `apply` of a declared fact.
        """
        var g = self._goal
        var r = _p_apply(self._state, g, self._root, theorem, type_args, terms, using)
        self._goal = g
        var result = List[Self]()
        for i in r:
            result.append(Self(self._state.copy(), i, False))
        return result^

    def tactics(self) -> Tactics:
        """Obtain explicit tactic constructors sharing this session's budget.

        Returns:
            A factory for composable, untrusted tactic values.
        """
        return Tactics(self._state[].session)

    def by(mut self, tactic: Tactic) raises LibError -> TacticReport:
        """Run a composed tactic atomically and report its logical outcome.

        Args:
            tactic: An explicit tactic value from this session.

        Returns:
            A report distinguishing solved, progress, no_change, no_match, and resource_exhausted, with the paths of
            the goals it leaves active and the work it spent. A failed attempt preserves the whole draft and the
            session's rows; a successful one retains existing goal identities and selects the first goal it leaves.

        Raises:
            LibError: For inactive or forward goals, foreign tactics, invalid evidence, a step the session's proof
                does not provide yet (`UNSUPPORTED`), or implementation errors. These are not alternatives.
        """
        return _dag_attempt(self._state, self._goal, tactic, True, None)

    def by(mut self, tactic: Tactic, work: UInt64) raises LibError -> TacticReport:
        """Run a tactic atomically with at most `work` units of authoring work.

        Args:
            tactic: An explicit tactic value from this session.
            work: The cap for this attempt; work it does not spend stays in the session's allowance.

        Returns:
            As by(tactic); an attempt that reaches its cap reports resource_exhausted and changes nothing.

        Raises:
            LibError: As by(tactic).
        """
        return _dag_attempt(self._state, self._goal, tactic, True, Optional(work))

    def by(mut self, candidate: Candidate) raises LibError -> TacticReport:
        """Run a candidate's data program on the goal it names, if that goal is unchanged.

        Args:
            candidate: A program bound to a goal's path and revision token (`Goal.data`).

        Returns:
            As by(tactic) on the selected goal. After a change this handle selects the first goal the program left
            active; otherwise its selection is unchanged.

        Raises:
            LibError: `SHAPE` for an obsolete revision token (another revision, goal or proof), a goal that is no
                longer outstanding at the path, or an ambiguous path; `NO_MATCH` for an absent path; otherwise as
                compile and by(tactic).
        """
        var g = self._goal
        var selected = _p_select(self._state, g, self._root, candidate.path())
        var token = _revision_token(self._state[].identity, selected, self._state[].goals[selected].revision)
        if token != candidate.revision():
            raise LibError(LibErrorKind.SHAPE, "the candidate was made for an earlier revision of its goal")
        var tactic = self.compile(candidate.tactic())
        var report = _dag_attempt(self._state, selected, tactic, True, None)
        if report.changed():
            self._goal = selected
        return report^

    def trial(mut self, tactic: Tactic) raises LibError -> TacticReport:
        """Run a tactic on a staged copy of the draft and report, committing nothing.

        Args:
            tactic: An explicit tactic value from this session.

        Returns:
            The status, goal paths, and work by(tactic) would report, with changed() false; the draft, this handle's
            selection and the session's rows are unchanged.

        Raises:
            LibError: As by(tactic).
        """
        var g = self._goal
        return _dag_attempt(self._state, g, tactic, False, None)

    def compile(self, data: TacticData) raises LibError -> Tactic:
        """Turn a data program into a tactic of this session.

        Combinators are translated as they stand; each step stays data until it runs, when its names and
        expressions are resolved in each selected goal. Compiling resolves nothing, so the same data compiles in any
        session.

        Args:
            data: The program.

        Returns:
            A tactic; compiling charges in proportion to the program's size and the bytes of its names.

        Raises:
            LibError: `SHAPE` for a negative repeat bound; `LIMIT` on exhaustion.
        """
        return _dag_compile(self._state[].session, data)

    def resolve(self, data: ExprData) raises LibError -> Expr:
        """Resolve an expression description in the selected goal or unfinished header's context.

        Args:
            data: The description, using visible variables, header type parameters and session declarations.

        Returns:
            The resolved expression, without asserting it or changing the draft.

        Raises:
            LibError: NO_MATCH for an absent name; SHAPE for a forward, finished, or inactive selection;
                otherwise as a data step's resolution. Failure restores the header and leaves no session rows.
        """
        if self._state[].finished:
            raise LibError(LibErrorKind.SHAPE, "proof is already finished")
        if self._state[].forward:
            raise LibError(LibErrorKind.SHAPE, "resolution requires a declared proof")
        var header = self._state[].header_open
        var state = self._state[].session.copy()
        var marks = self._state[]._session()._marks()
        self._state[].header_open = False
        var result: Expr
        try:
            self._state[]._outstanding(self._goal)
            var found = _data_expr(self._state, self._goal, data)
            if not found:
                raise LibError(LibErrorKind.NO_MATCH, "a name of the description is not visible here")
            result = found.value()
        except error:
            self._state[].header_open = header
            _rollback(state[], marks)
            raise error^
        self._state[].header_open = header
        return result

    def fork(self, work: UInt64, stop: Optional[StopSignal] = None) raises LibError -> Self:
        """Copy this draft into a fork of its session (`Session.fork`), selecting the same goal, as `Proof.fork`.

        Goal paths, identities, and revision tokens are the same in the copy, so a Candidate made from this draft's
        goal data runs there with by(candidate). The copy and its session share nothing mutable with this draft;
        this draft is not changed. With a stop signal, every tactic step in the copy first reads it, and once it is
        requested the attempt reports resource_exhausted.

        Args:
            work: The fork's own allowance.
            stop: An optional stop request shared with the caller.

        Returns:
            The copy, a handle of the fork's draft.

        Raises:
            LibError: As `Session.fork`; `SHAPE` while a transaction is open; `KERNEL` when the draft or this
                handle holds a stale handle (a fork's draft holds no handle of its parent); `LIMIT` when this
                session's allowance cannot pay for `fork_cost`. Every refusal charges nothing and leaves this draft
                and the session's rows unchanged; a fork charges exactly `fork_cost`.
        """
        var draft = _dag_fork(self._state, work, stop, self._premise)
        var premise = Optional[Step]()
        if self._premise:
            premise = _fork_step(self._premise.value(), draft[].session)
        return Self(draft^, self._goal, self._root, premise)

    def fork_cost(self) -> UInt64:
        """Read what fork would charge this draft's session now.

        Returns:
            The current session/draft copy allowance, including owned syntax-name bytes and the checked-handle
            reads. Reading it charges nothing. UInt64.MAX when the total exceeds capacity; fork separately
            detects overflow and refuses it even when the remaining allowance is UInt64.MAX.
        """
        return _dag_fork_cost(self._state, self._premise)

    def work_remaining(self) -> UInt64:
        """Read the remaining allowance of this draft's session.

        Returns:
            Remaining units, as `Session.work_remaining`.
        """
        return self._state[]._session().work_remaining()

    def spend(self, amount: UInt64) raises LibError:
        """Charge this draft's session for work done on its behalf elsewhere, such as in its forks.

        Args:
            amount: Units to charge.

        Raises:
            LibError: `LIMIT`, charging nothing, when the allowance is smaller.
        """
        self._state[]._session().spend(amount)

    def checkpoint(self) raises LibError -> Checkpoint:
        """Capture the entire draft's logical state and this handle's selection.

        Returns:
            An owned checkpoint usable only with this unfinished declared proof. Work and the session's rows are
            deliberately not rolled back by a restore.

        Raises:
            LibError: `SHAPE` for forward, header, or finished proofs or a closed session; `LIMIT`, charging nothing,
                on exhaustion.
        """
        return _dag_checkpoint(self._state, self._goal)

    def restore(mut self, checkpoint: Checkpoint) raises LibError:
        """Restore a draft checkpoint without refunding spent work.

        Args:
            checkpoint: A checkpoint from this exact proof.

        The proof's syntax-name reservations and construction frames return to the saved state. Syntax expressions
        already returned remain live when their session rows do; no bank row or spent work is rolled back.

        Raises:
            LibError: `WRONG_KERNEL` for another session's checkpoint; `SHAPE` for another proof's, a finished proof,
                a closed session, or a checkpoint taken in a transaction that has closed; `KERNEL` for a checkpoint
                that a later return of the session went below; `LIMIT` on exhaustion. Success invalidates all old
                foci and discards later goals without reusing their identities. Failed restoration changes nothing
                and charges nothing.
        """
        var g = self._goal
        _dag_restore(self._state, g, checkpoint)
        self._goal = g


struct Refinement(Movable):
    """Stable named handles for the obligations of a checked partial recipe."""

    var _data: _DagRefinement

    def __init__(out self, var data: _DagRefinement):
        """Internal constructor; obtain named holes through `_DagProof.refine`.

        Args:
            data: The checked refinement's owned names and goal identities.
        """
        self._data = data^

    def __getitem__(self, name: String) raises LibError -> _DagProof:
        """Select the same named obligation, including after it is solved or deferred.

        Args:
            name: A label returned by `names`.

        Returns:
            A proof handle for that exact goal. Lookup never allocates a new identity.

        Raises:
            LibError: NO_MATCH for an unknown name; LIMIT on exhausted work.
        """
        return _DagProof(self._data.proof.copy(), self._data.goal(name), False)

    def names(self) raises LibError -> List[String]:
        """Copy distinct labels in deterministic recipe order, including solved holes.

        Returns:
            An owned list of labels.

        Raises:
            LibError: LIMIT on exhausted work.
        """
        return self._data.names()


struct Calculation(Movable):
    """An equality chain with independent named obligations, yielding evidence only through checked completion."""

    var _data: _DagCalculation

    def __init__(out self, var data: _DagCalculation):
        """Internal constructor; obtain a captured chain through `_DagProof.calc`.

        Args:
            data: The owned endpoints, captured context, and checked or deferred edges.
        """
        self._data = data^

    def eq(mut self, to: Expr, using: Step, label: String = "",
           premises: List[Step] = List[Step]()) raises LibError:
        """Append a checked equality, specializing its theorem from both endpoints and explicit premises.

        Args:
            to: The next endpoint in the original captured context.
            using: Checked local evidence or a theorem step.
            label: Owned display text with no proof authority.
            premises: Checked implication premises in order.

        Raises:
            LibError: For invalid endpoints, evidence, inference, scope, ownership, lifetime, or exhaustion.
        """
        self._data.eq(to, using, label, premises)

    def eq(mut self, to: Expr, using: Fact, label: String = "",
           premises: List[Step] = List[Step]()) raises LibError:
        """Append a checked equality using a declared theorem.

        Args:
            to: The next endpoint in the original captured context.
            using: A declared equality or equality theorem.
            label: Owned display text, which reserves no step name.
            premises: Checked implication premises in order.

        Raises:
            LibError: For invalid endpoints, evidence, inference, scope, ownership, lifetime, or exhaustion.
        """
        self._data.eq(to, using, label, premises)

    def change(mut self, to: Expr, unfold: List[Definition] = List[Definition](),
               label: String = "") raises LibError:
        """Append an endpoint justified only by checked definitional equality.

        Args:
            to: The convertible next expression in the captured context.
            unfold: Visible definitions explicitly permitted for conversion.
            label: Owned display text without logical authority.

        Raises:
            LibError: For unavailable definitions, invalid conversion, scope, type, owner, lifetime, or limits.
        """
        self._data.change(to, unfold, label)

    def step(mut self, name: String, to: Expr) raises LibError -> _DagProof:
        """Append a named equality obligation without assuming or proving its equality.

        Args:
            name: A nonempty literal name unique among this chain's named steps.
            to: The next expression, visible in the original captured context.

        Returns:
            An independent proof of the previous endpoint equals `to`, without a retained fact or publication rights.

        Raises:
            LibError: For invalid names or endpoints, scope, ownership, lifetime, or exhaustion. Failure appends nothing.
        """
        return _DagProof(self._data._step(name, to), 0, False)

    def obligations(self) raises LibError -> List[Goal]:
        """Snapshot open and deferred leaves in chain order, then creation order within each named step.

        Returns:
            Owned goals with step-qualified paths and their actual owning proof identities.

        Raises:
            LibError: For expired contexts, invalid inspection metadata, or exhausted work. Inspection mutates nothing.
        """
        return self._data.obligations()

    def select(self, name: String) raises LibError -> _DagProof:
        """Recover the unique outstanding goal with this final path component or main-continuation step name.

        Args:
            name: The literal short name, without parsing.

        Returns:
            A selected step handle with deferred status preserved and no retained fact or publication rights.

        Raises:
            LibError: SHAPE for ambiguity, NO_MATCH when absent, or for expired contexts or exhausted work.
        """
        var selected = self._data._select(name)
        return _DagProof(selected[0].copy(), selected[1], False)

    def select(self, path: List[String]) raises LibError -> _DagProof:
        """Recover an outstanding goal by its complete literal step-qualified structural path.

        Args:
            path: The step name followed by components returned by `obligations`.

        Returns:
            A fresh lookup, preserving deferred status. After restoration the same path may identify new work.

        Raises:
            LibError: NO_MATCH when absent, or for invalid contexts or exhausted work. Lookup changes no state.
        """
        var selected = self._data._select(path)
        return _DagProof(selected[0].copy(), selected[1], False)

    def select(self, goal: Goal) raises LibError -> _DagProof:
        """Recover the same outstanding goal in its actual owning step, including after rewriting or resumption.

        Args:
            goal: A snapshot from this calculation or a direct step handle.

        Returns:
            That exact goal, never another goal with the same numeric ID or path; no extra authority is granted.

        Raises:
            LibError: For foreign owners/steps, solved, replaced or restored-away identities, expired contexts, or limits.
        """
        var selected = self._data._select(goal)
        return _DagProof(selected[0].copy(), selected[1], False)

    def current(self) -> Expr:
        """Read the last authored endpoint without asserting any deferred equality.

        Returns:
            The current expression with its original session lifetime.
        """
        return self._data.current()

    def format(self) raises LibError -> String:
        """Display the chain's literal labels and live checked/open/deferred/solved construction statuses.

        Returns:
            Owned text; solved means no outstanding leaves, not reconstructed or assumption-free evidence.

        Raises:
            LibError: For expired contexts, endpoints, reasons or solved-leaf evidence, or exhaustion.
        """
        return self._data.format()

    def finish(self) raises LibError -> Step:
        """Reconstruct every solved named step and compose checked equality of the chain's endpoints.

        Returns:
            Local checked evidence, reflexivity for an empty chain. Neither a theorem nor a cached solution is published.

        Raises:
            LibError: For open/deferred work, inconsistent or expired evidence, or limits. The chain remains retryable.
        """
        return self._data.finish()


comptime _DagProof = Proof
