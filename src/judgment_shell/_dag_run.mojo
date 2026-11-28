"""Recipe execution over the bank session: `run`, `run_persistent`, `register_derived_rules`.

`dag_run` executes a `Recipe` step by step through the session's checked operations, iteratively, with explicit
levels for cited facts and expansions; `dag_run_persistent` adds the persistence rules (no SEARCH, only deterministic
and versioned expanders at any depth, checked before any expander is called) and reports every expander version
actually used. `_dag_public`'s `run`, `run_persistent` and `register_derived_rules` call them. A rule step names its checker rule by `RuleTag` and is
dispatched to the session's method for it; its operands follow `rule_layout`, with frames for contexts, locals and
hypotheses. Execution is atomic: a run opens a nested transaction, commits it with the root's step retained on
success and discards it on failure, so a failed run leaves no rows, and a run inside the caller's own transaction
nests. An expander or engine cannot fork the session: a fork is refused while the run's transaction is open
(`SHAPE`), and the run's transaction is then discarded.

Citation, certificate and search claims are checked by the proposition's canonical node (structural equality, which
is node identity in the bank) at the claimed frame's entry frame: rebased frames over one entry are the same
assumptions over a later signature, so a claim's meaning does not change with the rebase.

A rule step whose authored form the session checks before the kernel is refused `SHAPE` (`and_left` of a
non-conjunction, an `exists_intro` predicate not authored as a λ); stale handles are `KERNEL`, and foreign ones
`WRONG_KERNEL`.

The session's rows are the proof DAG; a caller persists a run's result with the session's own `prove`/`prove_step`
and commit. Every session step keeps its proof row. Rules with no session operation (`UNCONSTRAIN`, `CERTIFICATE`,
`SEALED`, and any unknown tag) are `UNSUPPORTED`: the session's steps carry no sort hypotheses (admissibility is
checked where a type is instantiated), so `UNCONSTRAIN` has nothing to discharge, and no persisted recipe uses it.
`OF_CLASS` is the session's membership evidence moved into its context.

`dag_register_derived_rules` installs the built-in derived names at version "1", each expanded by the session's
derived helper (`_dag_derived`, `_dag_connective_laws`): the expansion runs the helper and returns a one-step recipe
holding its checked result.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from judgment_core import RuleTag, rule_layout
from termbank import Budget
from termbank.dag import CtxId, ProofId

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _failed
from ._ws_rows import TypeExpr, _same
from ._ws_terms import _frame_chain
from ._ws_replay import _entry_frame
from ._ws_transactions import Transaction
from ._ws_handles import Class, Expr, Fact, Frame, Step, _FRAME_ASSUME, _FRAME_FIX, compare, _own
from .ws_session import Session
from ._dag_derived import move_to
from ._dag_views import _decl_name
from ._dag_recipes import (
    CertificateStep, DeclList, DerivedStep, EngineRegistry, ExpanderInfo, ExpanderRegistry,
    FactTable, Operand, Recipe, RecipeStep, RuleStep, SearchStep, RecipeStepRef, TermPath,
    TermPaths, TheoremStep, _Expander, _root, _step,
)
from ._dag_derived import (
    apply_theorem, by_contradiction, _cases, _chain, classical_cases, congruence, _contradiction, equal_of_iff,
    exists_elim, exists_intro, _frame_of, funext_of, guarded_export, iff_intro, iff_left, iff_right, move_to,
    not_intro, _rewrite,
)
from ._dag_connective_laws import _law


comptime _charge = _charge_work["recipe execution work: ", True]


@fieldwise_init
struct RunResult(Copyable):
    """The designated root's checked step and the number of executed recipe steps."""

    var step: Step
    """The root's checked step."""
    var steps_run: Int
    """Completed source steps, including expansion wrappers and memoized citations."""


@fieldwise_init
struct RunFailure(Copyable, Movable, Writable):
    """Identify the first failing top-level step and preserve its library error."""

    var step: RecipeStepRef
    """The outer recipe's step; the root reference for recipe-level errors."""
    var error: LibError
    """The original library error, including any kernel kind and message."""

    def write_to(self, mut writer: Some[Writer]):
        """Write the step and failure.

        Args:
            writer: The destination.
        """
        writer.write("step ", self.step.index, ": ", self.error)


# ---------------------------------------------------------------------------------------------------------------------
# Frames read from the session's rows: the chain an export leaves, an assumption's parent.


def _chain_of(d: Session, ctx: UInt32) raises LibError -> List[Tuple[UInt32, Int, Int]]:
    # The session's frames from `ctx` to the root (`_frame_chain`): context, entry kind, authored row.
    ref st = d._state[]
    try:
        return _frame_chain(st, ctx)
    except e:
        raise _failed(st, e, String("reading the frames: ", e))


def _frame_handle(d: Session, chain: List[Tuple[UInt32, Int, Int]], i: Int) raises LibError -> Frame:
    # The frame handle of the chain's i-th frame, an entry frame (a fix, a bound variable's copy or an assumption) the
    # session authored; it has a parent entry when a later frame of the chain has an entry.
    var kind = chain[i][1]
    var row = chain[i][2]
    if kind == 0 or row < 0:
        raise LibError(LibErrorKind.SHAPE, "a frame on the chain is not one the session authored")
    var nested = False
    for j in range(i + 1, len(chain)):
        if chain[j][1] != 0 and chain[j][0] != 0:
            nested = True
            break
    var k = _FRAME_ASSUME if kind == 2 else _FRAME_FIX
    return Frame(d._state, d._state[].epoch, chain[i][0], k, row, True, nested)


def _frame_at(d: Session, ctx: UInt32, mut budget: Budget) raises LibError -> Frame:
    # The frame handle of an entry frame the session authored, or the base frame for the empty frame 0.
    if ctx == 0:
        return d.base()
    _charge(budget)
    return _frame_handle(d, _chain_of(d, ctx), 0)


def _step_entry(d: Session, step: Step) raises LibError -> UInt32:
    # The entry frame a step lies at: a natural-deduction step's; the empty frame for a sequent step.
    step._check()
    var result: UInt32
    try:
        var view = d._state[].engine.w[].view()
        var row = view.proof(ProofId(step._proof))
        result = _entry_frame(view, row.context.index) if row.rule >= 0x40 else UInt32(0)
    except e:
        raise _kernel_error("reading the bank: ", e)
    return result


def _frame_entry(d: Session, frame: Frame) raises LibError -> UInt32:
    frame._check()
    var result: UInt32
    try:
        result = _entry_frame(d._state[].engine.w[].view(), frame._context)
    except e:
        raise _kernel_error("reading the bank: ", e)
    return result


def _chain_frames(d: Session, step: Step, outer: Frame, mut budget: Budget) raises LibError -> List[Frame]:
    # The frames a step leaves to reach an enclosing frame, innermost first: its entry frame's chain up to, not
    # including, the outer frame's entry frame.
    _same(d._state, step._state)
    _same(d._state, outer._state)
    var at = _step_entry(d, step)
    var target = _frame_entry(d, outer)
    var frames = List[Frame]()
    if at == target:
        return frames^
    if at == 0:
        raise LibError(LibErrorKind.SHAPE, "the target frame does not enclose the step")
    # One read of the chain (`_frame_chain`), its entry frames up to the target's.
    var chain = _chain_of(d, at)
    for i in range(len(chain)):
        _charge(budget)
        var c = chain[i][0]
        if c == target:
            return frames^
        if chain[i][1] != 0 and c != 0:
            frames.append(_frame_handle(d, chain, i))
    raise LibError(LibErrorKind.SHAPE, "the target frame does not enclose the step")


def _parent_frame(d: Session, frame: Frame, mut budget: Budget) raises LibError -> Frame:
    # The frame an assumption or a variable was made under (its parent's entry frame).
    _own(d._state, frame)
    var parent: UInt32
    try:
        var view = d._state[].engine.w[].view()
        parent = _entry_frame(view, view.context(CtxId(frame._context)).parent.index)
    except e:
        raise _kernel_error("reading the bank: ", e)
    return _frame_at(d, parent, budget)


# ---------------------------------------------------------------------------------------------------------------------
# Rule steps: operands decoded by `rule_layout`, then the session's method for the tag.


struct _Inputs(Movable):
    # The operands of one rule step by kind, each in operand order.
    var steps: List[Step]
    var terms: List[Expr]
    var types: List[TypeExpr]
    var facts: List[Fact]
    var frames: List[Frame]
    var constants: List[Expr]
    var counts: List[Int]

    def __init__(out self):
        self.steps = List[Step]()
        self.terms = List[Expr]()
        self.types = List[TypeExpr]()
        self.facts = List[Fact]()
        self.frames = List[Frame]()
        self.constants = List[Expr]()
        self.counts = List[Int]()


def _fits(kind: UInt8, letter: UInt8) -> Bool:
    if letter == UInt8(ord("J")):
        return kind == Operand.STEP
    if letter == UInt8(ord("R")):
        return kind == Operand.TERM
    if letter == UInt8(ord("T")):
        return kind == Operand.TYPE
    if letter == UInt8(ord("C")):
        return kind == Operand.CONTEXT
    if letter == UInt8(ord("D")):
        return kind == Operand.DECL
    if letter == UInt8(ord("L")):
        return kind == Operand.LOCAL
    if letter == UInt8(ord("H")):
        return kind == Operand.HYP
    return False


def _input(mut data: _Inputs, o: Operand, results: List[Step], mut budget: Budget) raises LibError:
    _charge(budget)
    var kind = o.kind()
    if kind == Operand.STEP:
        var pos = o.as_step().index
        if pos < 0 or pos >= len(results):
            raise LibError(LibErrorKind.FORMAT, "a premise is not an earlier step")
        data.steps.append(results[pos])
    elif kind == Operand.TERM:
        data.terms.append(o.as_term())
    elif kind == Operand.TYPE:
        data.types.append(o.as_type_())
    elif kind == Operand.DECL:
        data.facts.append(o.as_decl())
    elif kind == Operand.LOCAL:
        data.frames.append(o.as_local())
    elif kind == Operand.HYP:
        data.frames.append(o.as_hyp())
    elif kind == Operand.CONTEXT:
        data.frames.append(o.as_context())
    else:
        raise LibError(LibErrorKind.FORMAT, "a declaration list is only valid in a repeated declaration slot")


def _supported(tag: RuleTag) -> Bool:
    return not (tag == RuleTag.UNCONSTRAIN or tag == RuleTag.CERTIFICATE
                or tag == RuleTag.SEALED or Int(tag.code) >= RuleTag.COUNT)


def _decode(tag: RuleTag, operands: List[Operand], results: List[Step],
            mut budget: Budget) raises LibError -> _Inputs:
    var layout = rule_layout(tag)
    if len(layout.as_bytes()) == 0:
        raise LibError(LibErrorKind.UNSUPPORTED, "this rule tag has no executable layout")
    if not _supported(tag):
        raise LibError(LibErrorKind.UNSUPPORTED, String("the session has no rule for ", tag))
    var bytes = layout.as_bytes()
    var data = _Inputs()
    var pos = 0
    var g = 0
    while g < len(bytes):
        _charge(budget)
        var letter = bytes[g]
        g += 1
        if letter != UInt8(ord("*")):
            if pos == len(operands) or not _fits(operands[pos].kind(), letter):
                raise LibError(LibErrorKind.FORMAT, "rule operands do not match rule_layout")
            _input(data, operands[pos], results, budget)
            pos += 1
            continue
        var start = g
        while g < len(bytes) and bytes[g] != UInt8(ord(";")):
            _charge(budget)
            g += 1
        var width = g - start
        if width == 0 or g == len(bytes):
            raise LibError(LibErrorKind.UNSUPPORTED, "an unsupported rule layout")
        g += 1
        var count = 0
        var listed = pos < len(operands) and operands[pos].kind() == Operand.DECLS
        if width == 1 and bytes[start] == UInt8(ord("D")) and listed:
            for c in operands[pos].as_decls():
                _charge(budget)
                data.constants.append(c)
                count += 1
            pos += 1
        else:
            while pos < len(operands) and _fits(operands[pos].kind(), bytes[start]):
                _charge(budget)
                for offset in range(width):
                    _charge(budget)
                    if pos == len(operands) or not _fits(operands[pos].kind(), bytes[start + offset]):
                        raise LibError(LibErrorKind.FORMAT, "an incomplete repeated operand group")
                    _input(data, operands[pos], results, budget)
                    pos += 1
                count += 1
        if count > 4294967294:
            raise LibError(LibErrorKind.LIMIT, "an operand group exceeds the count ceiling")
        data.counts.append(count)
    if pos != len(operands):
        raise LibError(LibErrorKind.FORMAT, "extra operands after rule_layout")
    return data^


def _call(d: Session, tag: RuleTag, data: _Inputs, mut budget: Budget) raises LibError -> Step:
    # The session's method for each supported tag; `_decode` has fixed every queue's length by the layout.
    ref s = data.steps
    if tag == RuleTag.HYPOTHESIS:
        return d.hypothesis(data.frames[1], data.frames[0])
    if tag == RuleTag.USE:
        return d.use(data.frames[0], data.facts[0], data.terms, data.types)
    if tag == RuleTag.TRUTH:
        return d.truth(data.frames[0])
    if tag == RuleTag.OF_CLASS:
        # "CTD": the membership evidence (Definition Y-14), made under the base frame and moved into the context.
        var fact = data.facts[0]
        var name: String
        try:
            name = _decl_name(d._state[].ws[][].view(), fact._decl)
        except e:
            raise _kernel_error("reading the class: ", e)
        var membership = d.of_class(data.types[0], Class(fact._state, fact._generation, fact._decl, name))
        return move_to(d, membership, data.frames[0])
    if tag == RuleTag.IMP_INTRO:
        return d.imp_intro(data.frames[0], s[0])
    if tag == RuleTag.IMP_ELIM:
        return d.imp_elim(s[0], s[1])
    if tag == RuleTag.AND_INTRO:
        return d.and_intro(s[0], s[1])
    if tag == RuleTag.AND_LEFT:
        return d.and_left(s[0])
    if tag == RuleTag.AND_RIGHT:
        return d.and_right(s[0])
    if tag == RuleTag.OR_LEFT:
        return d.or_left(s[0], data.terms[0])
    if tag == RuleTag.OR_RIGHT:
        return d.or_right(data.terms[0], s[0])
    if tag == RuleTag.OR_ELIM:
        return d.or_elim(s[0], s[1], s[2])
    if tag == RuleTag.FALSE_ELIM:
        return d.false_elim(s[0], data.terms[0])
    if tag == RuleTag.FORALL_INTRO:
        return d.forall_intro(data.frames[0], s[0])
    if tag == RuleTag.FORALL_ELIM:
        return d.forall_elim(s[0], data.terms[0])
    if tag == RuleTag.EQ_REFL:
        return d.eq_refl(data.frames[0], data.terms[0])
    if tag == RuleTag.EQ_SYM:
        return d.eq_sym(s[0])
    if tag == RuleTag.EQ_TRANS:
        return d.eq_trans(s[0], s[1])
    if tag == RuleTag.EQ_APPLY:
        var arguments = List[Step]()
        for i in range(1, len(s)):
            arguments.append(s[i])
        return d.congruence(s[0], arguments)
    if tag == RuleTag.EQ_ABSTRACT:
        return d.eq_abstract(data.frames[0], s[0])
    if tag == RuleTag.EQ_SUBST:
        return d.eq_subst(data.terms[0], s[0], s[1])
    if tag == RuleTag.CONVERT:
        if len(data.facts) > 0:
            raise LibError(LibErrorKind.FORMAT, "a conversion unfolds constants: pass them as one DECLS operand")
        return d.convert(s[0], data.terms[0], data.constants)
    if tag == RuleTag.TRANSPORT:
        var n = data.counts[0]
        var locals = List[Tuple[Frame, Expr]]()
        for i in range(n):
            _charge(budget)
            locals.append((data.frames[1 + i], data.terms[i]))
        var hypotheses = List[Tuple[Frame, Step]]()
        for i in range(data.counts[1]):
            _charge(budget)
            hypotheses.append((data.frames[1 + n + i], s[1 + i]))
        return d.transport(s[0], data.frames[0], locals, hypotheses)
    if tag == RuleTag.EXPORT:
        return d.discharge(s[0], _chain_frames(d, s[0], data.frames[0], budget))
    if tag == RuleTag.LIFT:
        return d.lift(s[0])
    raise LibError(LibErrorKind.UNSUPPORTED, String("the session has no rule for ", tag))


# ---------------------------------------------------------------------------------------------------------------------
# Execution.


def _copy_operands(operands: List[Operand], mut budget: Budget) raises LibError:
    # Only the list forms carry payload beyond the per-operand unit.
    for o in operands:
        _charge(budget)
        ref form = o.form()
        if form.isa[DeclList]():
            _charge(budget, UInt64(len(form[DeclList].constants)))
        elif form.isa[TermPath]():
            _charge(budget, UInt64(len(form[TermPath].path)))
        elif form.isa[TermPaths]():
            for path in form[TermPaths].paths:
                _charge(budget, UInt64(len(path)) + 1)


def _copy(recipe: Recipe, mut budget: Budget) raises LibError -> Recipe:
    # Charge the payload copy without validating later steps ahead of their turn.
    _charge(budget)
    for step in recipe.steps:
        _charge(budget)
        ref f = step.form()
        if f.isa[RuleStep]():
            _copy_operands(f[RuleStep].operands, budget)
        elif f.isa[TheoremStep]():
            _charge(budget, UInt64(len(f[TheoremStep].type_args)) + UInt64(len(f[TheoremStep].terms)))
        elif f.isa[DerivedStep]():
            _charge(budget, UInt64(f[DerivedStep].name.byte_length()))
            _copy_operands(f[DerivedStep].operands, budget)
        elif f.isa[CertificateStep]():
            ref c = f[CertificateStep]
            _charge(budget, UInt64(c.name.byte_length()) + UInt64(len(c.certificate)))
        elif f.isa[SearchStep]():
            _charge(budget, UInt64(f[SearchStep].engine.byte_length()))
    return recipe.copy()


@fieldwise_init
struct _Level(Movable):
    # One recipe being executed: the outer recipe, a cited fact's or an expansion's, with its claim.
    var recipe: Recipe
    var results: List[Step]
    var outer: Int
    var fact: Int
    var claim: Optional[Expr]
    var frame: Optional[Frame]


def _claim(d: Session, result: Step, frame: Frame, claim: Expr) raises LibError:
    # The result lies at the claimed frame (the same entry frame) and states the claim (structurally equal).
    _same(d._state, frame._state)
    _own(d._state, claim)
    var actual = _step_entry(d, result)
    var expected = _frame_entry(d, frame)
    if actual != expected or compare(d, result.statement(), claim) != 0:
        raise LibError(LibErrorKind.SHAPE,
                       "an expanded recipe does not prove its claimed proposition in its claimed frame")


def _execute(d: Session, recipe: Recipe, facts: FactTable, expanders: ExpanderRegistry,
             engines: EngineRegistry, mut budget: Budget, persistent: Bool, mut used: List[ExpanderInfo],
             mut failing: RecipeStepRef) raises LibError -> RunResult:
    _charge(budget)
    _same(facts._state, d._state)
    _root(recipe, d._state)
    var levels = List[_Level]()
    levels.append(_Level(_copy(recipe, budget), [], -1, -1, None, None))
    var active = Dict[Int, Bool]()
    var memo = Dict[Int, Step]()
    var used_names = Dict[String, Bool]()
    var completed = 0
    while len(levels):
        var top = len(levels) - 1
        var pos = len(levels[top].results)
        var outer = pos if top == 0 else levels[top].outer
        if top == 0 and pos == len(levels[top].recipe.steps):
            outer = levels[top].recipe.root.index
        failing = RecipeStepRef(outer)
        _charge(budget)
        if pos == len(levels[top].recipe.steps):
            var done = levels.pop()
            var result = done.results[done.recipe.root.index]
            if done.claim:
                _claim(d, result, done.frame.value(), done.claim.value())
            if done.fact >= 0:
                active[done.fact] = False
                memo[done.fact] = result
            if len(levels) == 0:
                return RunResult(result, completed)
            levels[len(levels) - 1].results.append(result)
            completed += 1
            continue
        var step = levels[top].recipe.steps[pos].copy()
        _step(step, pos, d._state, budget)
        var kind = step.kind()
        if kind == RecipeStep.CITE:
            var slot = facts._get(step.as_cite())
            if active.get(slot, False):
                raise LibError(LibErrorKind.FORMAT, "a citation cycle")
            var cached = memo.get(slot)
            if cached:
                levels[top].results.append(cached.value())
                completed += 1
                continue
            ref fact = facts._facts[slot]
            _root(fact.recipe, d._state)
            active[slot] = True
            levels.append(_Level(_copy(fact.recipe, budget), [], outer, slot, fact.proposition, fact.frame))
            continue
        if kind == RecipeStep.DERIVED or kind == RecipeStep.CERTIFICATE or kind == RecipeStep.SEARCH:
            var expanded: Recipe
            var claim: Optional[Expr] = None
            var frame: Optional[Frame] = None
            if kind == RecipeStep.SEARCH:
                if persistent:
                    raise LibError(LibErrorKind.UNSUPPORTED, "SEARCH inside a closed expansion")
                ref data = step.as_search()
                claim = data.query
                frame = data.frame
                var callback = engines._get(data.engine, budget)
                expanded = callback(d, data.query, data.frame, budget)
            else:
                var certificate = kind == RecipeStep.CERTIFICATE
                var name: String
                if certificate:
                    ref data = step.as_certificate()
                    name = data.name
                    claim = data.proposition
                    frame = data.frame
                else:
                    name = step.as_derived().name
                var entry = expanders._get(name, certificate, budget)
                if persistent and not entry.deterministic:
                    raise LibError(LibErrorKind.UNSUPPORTED, "a nondeterministic expander in a closed recipe")
                if persistent:
                    if entry.version.byte_length() == 0:
                        raise LibError(LibErrorKind.UNSUPPORTED,
                                       "persistent execution requires a versioned expander: " + name)
                    _charge(budget, UInt64(name.byte_length()) + UInt64(entry.version.byte_length()) + 1)
                    var key = String("c:" if certificate else "d:", name)
                    if key not in used_names:
                        used_names[key] = True
                        used.append(ExpanderInfo(name, certificate, entry.version, entry.deterministic))
                expanded = entry.callback(d, step, levels[top].results, budget)
            _root(expanded, d._state)
            levels.append(_Level(expanded^, [], outer, -1, claim, frame))
            continue
        var result: Step
        if kind == RecipeStep.STORED:
            result = step.as_stored()
            result._check()
        elif kind == RecipeStep.THEOREM:
            ref data = step.as_theorem()
            result = d.use(data.frame, data.fact, data.terms, data.type_args)
        else:
            ref data = step.as_rule()
            var decoded = _decode(data.tag, data.operands, levels[top].results, budget)
            result = _call(d, data.tag, decoded, budget)
        levels[top].results.append(result)
        completed += 1
    raise LibError(LibErrorKind.FORMAT, "an empty execution stack")


def _undo(tx: Transaction, var error: LibError) -> LibError:
    # Discard the run's transaction; a refused discard is reported with the original failure, whose kind it keeps.
    try:
        tx.discard()
    except e:
        error.message = String(error.message, "; discarding the run's transaction failed: ", e)
    return error^


def _kept(tx: Transaction, var result: RunResult) raises LibError -> RunResult:
    # Commit the run's transaction, retaining the root's step (reissued in the parent).
    var retained = tx.commit(steps=[result.step])
    result.step = retained._steps[0]
    return result^


def dag_run(d: Session, recipe: Recipe, facts: FactTable, expanders: ExpanderRegistry,
            engines: EngineRegistry, mut budget: Budget) raises RunFailure -> RunResult:
    """Execute every recipe step in order through the session's checked operations, atomically.

    Args:
        d: The owner of all recipe and fact handles.
        recipe: Untrusted steps and designated result.
        facts: The originating session's provisional facts.
        expanders: Derived-rule and certificate callbacks.
        engines: SEARCH callbacks.
        budget: Shared work allowance, including nested recipes and callbacks.

    Returns:
        The root's checked step and completed step count; repeated citations share their previously checked result
        within this execution.

    Raises:
        RunFailure: The first failing outer step, preserving library and kernel errors; the session is then back at
            its state on entry (the run's nested transaction is discarded), its later handles stale. Citation,
            certificate and search claims are verified by entry frame and structural equality of the proposition.
    """
    var failing = recipe.root
    var used = List[ExpanderInfo]()
    var tx: Transaction
    try:
        tx = d.transaction()
    except error:
        raise RunFailure(failing, error^)
    var result: RunResult
    try:
        result = _execute(d, recipe, facts, expanders, engines, budget, False, used, failing)
    except error:
        raise RunFailure(failing, _undo(tx, error^))
    try:
        return _kept(tx, result^)
    except error:
        raise RunFailure(failing, _undo(tx, error^))


def dag_run_persistent(d: Session, recipe: Recipe, facts: FactTable, expanders: ExpanderRegistry,
                       mut budget: Budget) raises RunFailure -> Tuple[RunResult, List[ExpanderInfo]]:
    """Execute a closed recipe and report every actually used expander version, atomically.

    This includes callbacks reached inside expansions or cited facts. No executable code or expanded proof is kept in
    the returned metadata; unused registry entries do not affect the result.

    Args:
        d: The owner of all recipe and fact handles.
        recipe: The untrusted recipe to check through the session's operations.
        facts: The originating session's provisional facts.
        expanders: Deterministic, explicitly versioned callbacks.
        budget: Shared allowance for execution, nested callbacks, and metadata.

    Returns:
        The checked execution result and distinct expander metadata in first execution order. Persistence consumers
        canonicalize and compare this list with their recorded version manifest on replay.

    Raises:
        RunFailure: The failing outer step, including `UNSUPPORTED` for SEARCH, nondeterministic callbacks, or
            unversioned callbacks at any depth; no expander is called before its metadata is checked. The session is
            then back at its state on entry (the run's nested transaction is discarded).
    """
    var failing = recipe.root
    var engines = EngineRegistry()
    var used = List[ExpanderInfo]()
    var tx: Transaction
    try:
        tx = d.transaction()
    except error:
        raise RunFailure(failing, error^)
    var result: RunResult
    try:
        result = _execute(d, recipe, facts, expanders, engines, budget, True, used, failing)
    except error:
        raise RunFailure(failing, _undo(tx, error^))
    try:
        return (_kept(tx, result^), used^)
    except error:
        raise RunFailure(failing, _undo(tx, error^))


# ---------------------------------------------------------------------------------------------------------------------
# Built-in derived rules.


comptime _NAMES: List[StaticString] = [
    "move_to", "chain", "apply_theorem", "iff_left", "iff_right", "congruence", "rewrite",
    "exists_intro", "exists_elim", "iff_intro", "not_intro", "contradiction", "cases",
    "classical_cases", "by_contradiction", "equal_of_iff", "funext_of", "guarded_export",
    "connective_laws.and_assoc", "connective_laws.and_comm", "connective_laws.and_idem",
    "connective_laws.and_unit", "connective_laws.or_assoc", "connective_laws.or_comm",
    "connective_laws.or_idem", "connective_laws.or_unit",
]
"""Every built-in derived name, in registration order; the connective laws come last."""
comptime _FIRST_LAW = 18
"""The index in `_NAMES` of the first connective law."""


struct _Args(Movable):
    # One derived step's operands read in order, one unit per operand (G3).
    var operands: List[Operand]
    var cursor: Int

    def __init__(out self, var operands: List[Operand]):
        self.operands = operands^
        self.cursor = 0

    def at(mut self, kind: UInt8, mut budget: Budget) raises LibError -> Int:
        _charge(budget)
        if self.cursor >= len(self.operands) or self.operands[self.cursor].kind() != kind:
            raise LibError(LibErrorKind.FORMAT, "derived operands do not match their rule's signature")
        self.cursor += 1
        return self.cursor - 1

    def _read(mut self, kind: UInt8, mut budget: Budget) raises LibError -> Operand:
        var i = self.at(kind, budget)
        return self.operands[i].copy()

    def more(self, kind: UInt8) -> Bool:
        return self.cursor < len(self.operands) and self.operands[self.cursor].kind() == kind

    def step(mut self, previous: List[Step], mut budget: Budget) raises LibError -> Step:
        var index = self._read(Operand.STEP, budget).as_step().index
        if index < 0 or index >= len(previous):
            raise LibError(LibErrorKind.FORMAT, "a derived premise is not an earlier step")
        return previous[index]

    def steps(mut self, previous: List[Step], mut budget: Budget) raises LibError -> List[Step]:
        var result = List[Step]()
        while self.more(Operand.STEP):
            result.append(self.step(previous, budget))
        return result^

    def context(mut self, mut budget: Budget) raises LibError -> Frame:
        return self._read(Operand.CONTEXT, budget).as_context()

    def local(mut self, mut budget: Budget) raises LibError -> Frame:
        return self._read(Operand.LOCAL, budget).as_local()

    def hyp(mut self, mut budget: Budget) raises LibError -> Frame:
        return self._read(Operand.HYP, budget).as_hyp()

    def decl(mut self, mut budget: Budget) raises LibError -> Fact:
        return self._read(Operand.DECL, budget).as_decl()

    def term(mut self, mut budget: Budget) raises LibError -> Expr:
        return self._read(Operand.TERM, budget).as_term()

    def types(mut self, mut budget: Budget) raises LibError -> List[TypeExpr]:
        var result = List[TypeExpr]()
        while self.more(Operand.TYPE):
            result.append(self._read(Operand.TYPE, budget).as_type_())
        return result^

    def terms(mut self, mut budget: Budget) raises LibError -> List[Expr]:
        var result = List[Expr]()
        while self.more(Operand.TERM):
            result.append(self.term(budget))
        return result^

    def done(self) raises LibError:
        if self.cursor != len(self.operands):
            raise LibError(LibErrorKind.FORMAT, "extra derived-rule operands")


def _exists_from(d: Session, predicate: Expr, witness: Expr, evidence: Step) raises LibError -> Step:
    # `∃x. φ` from the predicate `λx. φ` (authored as a λ), the witness and `φ[w/x]`, at the evidence's frame.
    _own(d._state, predicate)
    ref row = d._state[].syntax[predicate._row]
    if row.form != 4:
        raise LibError(LibErrorKind.SHAPE, "exists_intro takes a predicate authored as a λ")
    var variable = Expr(predicate._state, predicate._generation, row.binder)
    var body = Expr(predicate._state, predicate._generation, row.args[0])
    return exists_intro(d, _frame_of(d, evidence), variable, body, witness, evidence)


def _derive(d: Session, name: String, mut a: _Args, previous: List[Step],
            mut budget: Budget) raises LibError -> Step:
    if name == "move_to":
        var p = a.step(previous, budget)
        var target = a.context(budget)
        a.done()
        return move_to(d, p, target)
    if name == "chain":
        var steps = a.steps(previous, budget)
        a.done()
        return _chain(d, steps)
    if name == "apply_theorem":
        var frame = a.context(budget)
        var fact = a.decl(budget)
        var type_args = a.types(budget)
        var terms = a.terms(budget)
        var evidence = a.steps(previous, budget)
        a.done()
        return apply_theorem(d, frame, fact, terms, evidence, type_args)
    if name == "iff_left" or name == "iff_right":
        var p = a.step(previous, budget)
        a.done()
        return iff_left(d, p) if name == "iff_left" else iff_right(d, p)
    if name == "congruence":
        var equation = a.step(previous, budget)
        var term = a.term(budget)
        var at = a.at(Operand.POSITION, budget)
        var position = a.operands[at].as_position().copy()
        a.done()
        return congruence(d, equation, term, position)
    if name == "rewrite":
        var equation = a.step(previous, budget)
        var p = a.step(previous, budget)
        var at = a.at(Operand.POSITIONS, budget)
        var positions = a.operands[at].as_positions().copy()
        a.done()
        return _rewrite(d, equation, p, positions)
    if name == "exists_intro":
        var predicate = a.term(budget)
        var witness = a.term(budget)
        var evidence = a.step(previous, budget)
        a.done()
        return _exists_from(d, predicate, witness, evidence)
    if name == "exists_elim":
        var existence = a.step(previous, budget)
        var fixed = a.local(budget)
        var assumed = a.hyp(budget)
        var branch = a.step(previous, budget)
        a.done()
        return exists_elim(d, existence, fixed, assumed, branch)
    if name == "iff_intro":
        var forward = a.step(previous, budget)
        var backward = a.step(previous, budget)
        a.done()
        return iff_intro(d, forward, backward)
    if name == "not_intro":
        var h = a.hyp(budget)
        var falsehood = a.step(previous, budget)
        a.done()
        return not_intro(d, h, falsehood)
    if name == "contradiction":
        var negative = a.step(previous, budget)
        var positive = a.step(previous, budget)
        a.done()
        return _contradiction(d, negative, positive)
    if name == "cases":
        var disjunction = a.step(previous, budget)
        var left_h = a.hyp(budget)
        var left = a.step(previous, budget)
        var right_h = a.hyp(budget)
        var right = a.step(previous, budget)
        a.done()
        return _cases(d, disjunction, left_h, left, right_h, right)
    if name == "classical_cases":
        var em = a.decl(budget)
        var left_h = a.hyp(budget)
        var left = a.step(previous, budget)
        var right_h = a.hyp(budget)
        var right = a.step(previous, budget)
        a.done()
        return classical_cases(d, em, _parent_frame(d, left_h, budget), left_h, left, right_h, right)
    if name == "by_contradiction":
        var em = a.decl(budget)
        var h = a.hyp(budget)
        var falsehood = a.step(previous, budget)
        a.done()
        return by_contradiction(d, em, _parent_frame(d, h, budget), h, falsehood)
    if name == "equal_of_iff":
        var p = a.step(previous, budget)
        a.done()
        return equal_of_iff(d, p)
    if name == "funext_of":
        var axiom = a.decl(budget)
        var type_args = a.types(budget)
        var f = a.term(budget)
        var g = a.term(budget)
        var x = a.local(budget)
        var pointwise = a.step(previous, budget)
        a.done()
        return funext_of(d, axiom, type_args, f, g, x, pointwise)
    if name == "guarded_export":
        var p = a.step(previous, budget)
        var outer = a.context(budget)
        a.done()
        return guarded_export(d, p, _chain_frames(d, p, outer, budget))
    var number = -1
    var names = materialize[_NAMES]()
    for i in range(_FIRST_LAW, len(names)):
        _charge(budget)
        if name == names[i]:
            number = i - _FIRST_LAW
    if number < 0:
        raise LibError(LibErrorKind.UNSUPPORTED, "no built-in derived rule has this name")
    var frame = a.context(budget)
    a.done()
    return move_to(d, _law(d, number, budget), frame)


def _expand_derived(d: Session, step: RecipeStep, previous: List[Step],
                    mut budget: Budget) raises LibError -> Recipe:
    # Run the session's derived helper; the expansion is one stored step holding its checked result.
    ref data = step.as_derived()
    var a = _Args(data.operands.copy())
    var result = _derive(d, data.name, a, previous, budget)
    var recipe = Recipe(d)
    recipe.root = recipe.add(RecipeStep.stored(result))
    return recipe^


def dag_register_derived_rules(mut registry: ExpanderRegistry, mut budget: Budget) raises LibError:
    """Register every built-in derived rule, as `register_derived_rules`: deterministic, at version "1".

    Each expansion runs the session's derived helper for its name and yields its checked step. The operands are
    frames for contexts, locals and hypotheses and facts for declarations; `exists_intro` takes its predicate
    authored as a λ.

    Args:
        registry: The registry to extend.
        budget: Shared allowance for checking and publishing the names.

    Raises:
        LibError: `FORMAT` when a built-in name is already registered; `LIMIT` on exhaustion. Failure leaves the
            registry unchanged.
    """
    var names = materialize[_NAMES]()
    var insertion = UInt64(0)
    for i in range(len(names)):
        var name = String(names[i])
        _charge(budget, UInt64(name.byte_length()) + 1)
        if name in registry._derived:
            raise LibError(LibErrorKind.FORMAT, "a built-in derived name is already registered")
        insertion += UInt64(name.byte_length()) + 2
    # Precharge publication so duplicate and exhausted-budget failures are atomic.
    _charge(budget, insertion)
    for i in range(len(names)):
        registry._derived[String(names[i])] = len(registry._entries)
        registry._entries.append(_Expander(_expand_derived, True, "1"))
