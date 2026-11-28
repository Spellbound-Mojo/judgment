"""Checked and deferred equality calculations in a captured proof context.

Every edge carries checked evidence or an independent goal draft, never an assumed equality. The chain retains
an independent copy of the original context metadata, so later parent edits or completion neither widen its
scope nor invalidate its checked work.
Labels are display text only. The authoring wrapper lives beside Proof to avoid an import cycle.
"""
from std.collections import Dict
from std.memory import ArcPointer

from .errors import LibError, LibErrorKind
from ._ws_state import _failed, _rollback
from ._ws_rows import _same
from ._ws_terms import _infix
from ._ws_handles import Definition, Expr, Fact, Step
from ._dag_equalities import dag_equality, reflexivity, transitive
from ._dag_proof_state import (
    Goal, _DagProofState, _GOAL_DISCARDED, _copy_goal_path, _goal_paths, _goal_snapshot,
)
from ._dag_proof_infer import _Theorem
from ._dag_proof_rules import _endpoint_equality, _unfolded
from ._dag_proof_capture import _captured_expression, _captured_proof


@fieldwise_init
struct _DagCalculationStep(Copyable):
    var target: Expr
    var reason: Optional[Step]
    var proof: Optional[ArcPointer[_DagProofState]]
    var label: String


def _calculation_path(proof: ArcPointer[_DagProofState], ref paths: Dict[Int, List[String]],
                      id: Int) raises LibError -> ref[origin_of(paths[id])] List[String]:
    # Translate only the borrowed dictionary lookup here. The caller's existing path-copy helper precharges
    # its owned copy outside this DictKeyError catch, preserving its direct LibError.LIMIT without conversion.
    try:
        return paths[id]
    except error:
        raise _failed(proof[].session[], error, String("reading a calculation goal path: ", error))


def _calculation_reason(proof: ArcPointer[_DagProofState], left: Expr, right: Expr,
                        reason: Step) raises LibError -> Step:
    # Moving evidence to the captured frame does not establish the desired endpoints: check both, then ask the
    # session to restate its checked proof with the authored equality. No authored row can stand in for evidence.
    var d = proof[]._session()
    var frame = proof[].goals[0].frame
    d._require_step_scope(reason, frame)
    var adapted = proof[]._evidence(0, reason)
    d._require_step_scope(adapted, frame)
    proof[]._proposition(adapted.statement(), frame)
    ref state = proof[].session[]
    ref equation = state.syntax[adapted._row]
    if (not _infix(state, adapted._row, "=") or len(equation.args) != 2
            or state.syntax[equation.args[0]].node != state.syntax[left._row].node
            or state.syntax[equation.args[1]].node != state.syntax[right._row].node):
        raise LibError(LibErrorKind.SHAPE, "calculation evidence has different equality endpoints")
    var converted = d.convert(adapted, left == right)
    d._require_step_scope(converted, frame)
    return converted


struct _DagCalculation(Movable):
    """The owned calculation payload, independent of subsequent changes to its parent proof."""

    var _proof: ArcPointer[_DagProofState]
    var _start: Expr
    var _current: Expr
    var _steps: List[_DagCalculationStep]

    def __init__(out self, var proof: ArcPointer[_DagProofState], start: Expr):
        """Internal constructor; start a chain with the proof's calculation factory.

        Args:
            proof: The independent captured context and metadata.
            start: The validated starting expression.
        """
        self._proof = proof^
        self._start = start
        self._current = start
        self._steps = List[_DagCalculationStep]()

    def _live(self) raises LibError:
        self._proof[]._charge()
        self._proof[].goals[0].frame._check()
        _captured_expression(self._proof, 0, self._start)
        _captured_expression(self._proof, 0, self._current)

    def _target(self, to: Expr) raises LibError -> Expr:
        self._live()
        _captured_expression(self._proof, 0, to)
        # The checked equality constructor also requires the two endpoints to have the same type.
        return self._current == to

    def _append(mut self, to: Expr, reason: Step, label: String) raises LibError:
        # Conversion may rebuild under a later producer signature. Authenticate the final checked edge at the
        # captured lexical frame and theory before any chain state is published, for both eq and change.
        self._proof[]._session()._require_step_scope(reason, self._proof[].goals[0].frame)
        if len(self._steps) == Int.MAX:
            raise LibError(LibErrorKind.LIMIT, "calculation step capacity exhausted")
        self._proof[]._charge(UInt64(label.byte_length()) + 1)
        var entry = _DagCalculationStep(to, reason, None, label.copy())
        # The caller has completed every check. Nothing fallible follows the publication of this edge.
        self._steps.append(entry^)
        self._current = to

    def _eq(mut self, to: Expr, target: Expr, using: _Theorem, label: String,
            premises: List[Step]) raises LibError:
        _same(self._proof[].session, using.state())
        var reason: Step
        if len(premises) or len(using.params) or not _infix(self._proof[].session[], using.row, "="):
            reason = _endpoint_equality(self._proof, 0, self._current._row, to._row, using, premises, "eq")
        elif using.fact:
            reason = self._proof[]._evidence(0, using.fact.value())
        else:
            reason = self._proof[]._evidence(0, using.step.value())
        reason = _calculation_reason(self._proof, self._current, to, reason)
        # Preserve this append's authored target, including an alternative convertible presentation.
        reason = self._proof[]._session().convert(reason, target)
        self._append(to, reason, label)

    def eq(mut self, to: Expr, using: Step, label: String = "",
           premises: List[Step] = List[Step]()) raises LibError:
        """Append an equality justified by local checked evidence or an inferred equality theorem.

        Args:
            to: The next endpoint, in the chain's captured context.
            using: The equality or theorem whose arguments both endpoints and premises determine.
            label: Owned trace text; it confers no evidence or provenance.
            premises: Checked evidence for every implication premise, in order.

        Raises:
            LibError: For wrong endpoints, unresolved arguments, missing or invalid premises, scope/lifetime or
                ownership errors, or exhaustion. Failure publishes no endpoint, edge, or label.
        """
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            var target = self._target(to)
            _same(self._proof[].session, using._state)
            self._eq(to, target, _Theorem(using), label, premises)
        except error:
            _rollback(d._state[], marks)
            raise error^

    def eq(mut self, to: Expr, using: Fact, label: String = "",
           premises: List[Step] = List[Step]()) raises LibError:
        """Append an equality justified by a declared theorem, specializing it from both endpoints.

        Args:
            to: The next endpoint, in the chain's captured context.
            using: A visible declared equality or equality theorem.
            label: Owned trace text, without logical authority.
            premises: Checked evidence for every implication premise, in order.

        Raises:
            LibError: For unavailable evidence, incorrect or ambiguous specialization, scope/lifetime or ownership
                errors, or exhaustion. Failure leaves the chain unchanged.
        """
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            var target = self._target(to)
            _same(self._proof[].session, using._state)
            self._eq(to, target, _Theorem(using), label, premises)
        except error:
            _rollback(d._state[], marks)
            raise error^

    def change(mut self, to: Expr, unfold: List[Definition] = List[Definition](),
               label: String = "") raises LibError:
        """Append an endpoint justified only by checked definitional equality.

        Args:
            to: The convertible next expression in the original context.
            unfold: Visible definitions explicitly permitted to unfold.
            label: Owned trace text; no theorem is looked up from it.

        Raises:
            LibError: For a nondefinitional change, unavailable definitions, invalid scope/type/owner/lifetime, or
                exhaustion. Previous edges, labels and endpoints remain unchanged on failure.
        """
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            var target = self._target(to)
            var constants = _unfolded(self._proof, unfold)
            for constant in constants:
                # Even an unused permitted definition must be visible in the captured theory. Its declared
                # schematic type is not a consumer type parameter, so this is a visibility check, not instantiation.
                self._proof[]._visible(self._proof[].goals[0].frame, constant)
            var reflexive = d.eq_refl(self._proof[].goals[0].frame, self._current)
            var reason = d.convert(reflexive, target, constants)
            self._append(to, reason, label)
        except error:
            _rollback(d._state[], marks)
            raise error^

    def current(self) -> Expr:
        """Read the last authored endpoint without producing evidence.

        Returns:
            The current expression, with its original session lifetime.
        """
        return self._current

    def _step(mut self, name: String, to: Expr) raises LibError -> ArcPointer[_DagProofState]:
        # A finite edge scan validates unique literal names. Capture charges and copies all inherited metadata
        # before allocating its identity; nothing fallible follows it or the publication of the new edge (G3/G9).
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            self._proof[]._charge(UInt64(name.byte_length()) + 1)
            if name.byte_length() == 0:
                raise LibError(LibErrorKind.SHAPE, "calculation step needs a name")
            for step in self._steps:
                self._proof[]._charge(UInt64(name.byte_length()) + 1)
                if step.proof and step.proof.value()[].name == name:
                    raise LibError(LibErrorKind.SHAPE, "calculation step name is already used")
            var target = self._target(to)
            if len(self._steps) == Int.MAX:
                raise LibError(LibErrorKind.LIMIT, "calculation step capacity exhausted")
            self._proof[]._charge(1)
            var nested = _captured_proof(self._proof, 0, target, name)
            self._steps.append(_DagCalculationStep(to, None, nested, String()))
            self._current = to
            return nested^
        except error:
            _rollback(d._state[], marks)
            raise error^

    def obligations(self) raises LibError -> List[Goal]:
        """Snapshot every outstanding leaf, ordered by chain position then goal creation.

        Returns:
            Owned snapshots whose literal paths start with their step name and retain their actual step owner.

        Raises:
            LibError: For expired captured contexts or targets, invalid inspection metadata, or exhausted work.
        """
        self._live()
        var result = List[Goal]()
        for step in self._steps:
            self._proof[]._charge()
            if not step.proof:
                continue
            var nested = step.proof.value()
            var paths = _goal_paths(nested)
            for id in range(len(nested[].goals)):
                self._proof[]._charge()
                if id not in paths:
                    continue
                var relative = _copy_goal_path(nested[].session, _calculation_path(nested, paths, id))
                self._proof[]._charge(UInt64(nested[].name.byte_length()) + 1)
                var path: List[String] = [nested[].name.copy()]
                for part in relative:
                    self._proof[]._charge(UInt64(part.byte_length()) + 1)
                    path.append(part.copy())
                if len(result) == Int.MAX:
                    raise LibError(LibErrorKind.LIMIT, "calculation obligation capacity exhausted")
                result.append(_goal_snapshot(nested, id, path))
        return result^

    def _select(self, name: String) raises LibError -> Tuple[ArcPointer[_DagProofState], Int]:
        self._proof[]._charge(UInt64(name.byte_length()) + 1)
        return self._select_name([name], True)

    def _select(self, path: List[String]) raises LibError -> Tuple[ArcPointer[_DagProofState], Int]:
        return self._select_name(path, False)

    def _select_name(self, path: List[String], short: Bool) raises LibError -> Tuple[ArcPointer[_DagProofState], Int]:
        # Every outstanding path is inspected, so ambiguity never depends on the first matching step. Goal IDs
        # and paths are copied/compared with input-sized charges; no proof state or selection is mutated.
        self._live()
        var selected = Optional[ArcPointer[_DagProofState]]()
        var selected_id = -1
        for step in self._steps:
            self._proof[]._charge()
            if not step.proof:
                continue
            var nested = step.proof.value()
            if not short:
                if len(path) == 0:
                    continue
                self._proof[]._charge(UInt64(path[0].byte_length()) + 1)
                if path[0] != nested[].name:
                    continue
            var paths = _goal_paths(nested)
            for id in range(len(nested[].goals)):
                self._proof[]._charge()
                if id not in paths:
                    continue
                var candidate = _copy_goal_path(nested[].session, _calculation_path(nested, paths, id))
                var matches = True
                if short:
                    self._proof[]._charge(UInt64(path[0].byte_length()) + 1)
                    matches = path[0] == (candidate[len(candidate) - 1] if len(candidate) else nested[].name)
                elif len(path) - 1 != len(candidate):
                    matches = False
                else:
                    for i in range(len(candidate)):
                        self._proof[]._charge(UInt64(path[i + 1].byte_length()) + 1)
                        if path[i + 1] != candidate[i]:
                            matches = False
                            break
                if matches:
                    if selected:
                        raise LibError(LibErrorKind.SHAPE, "calculation goal name is ambiguous; select its full path")
                    selected = nested.copy()
                    selected_id = id
        if not selected:
            raise LibError(LibErrorKind.NO_MATCH, "no outstanding calculation goal has this name or path")
        var nested = selected.value()
        nested[]._outstanding(selected_id)
        return (nested^, selected_id)

    def _select(self, goal: Goal) raises LibError -> Tuple[ArcPointer[_DagProofState], Int]:
        _same(self._proof[].session, goal._data[].proof[].session)
        self._live()
        for step in self._steps:
            self._proof[]._charge()
            if not step.proof:
                continue
            var nested = step.proof.value()
            if Pointer(to=nested[]) == Pointer(to=goal._data[].proof[]):
                nested[]._outstanding(goal._data[].id)
                return (nested^, goal._data[].id)
        raise LibError(LibErrorKind.SHAPE, "goal belongs to another calculation or proof")

    def _step_status(self, step: _DagCalculationStep) raises LibError -> String:
        self._proof[]._charge()
        if not step.proof:
            if not step.reason:
                raise LibError(LibErrorKind.SHAPE, "calculation step has no reason or proof")
            var reason = step.reason.value()
            reason._check()
            _captured_expression(self._proof, 0, reason.statement())
            self._proof[]._session()._require_step_scope(reason, self._proof[].goals[0].frame)
            return "checked"
        var nested = step.proof.value()
        var open_count = 0
        var deferred_count = 0
        # All nondiscarded goals are counted, including claims whose main continuation is already solved. This
        # finite charged scan validates evidence without reconstructing or discharging any local assumptions.
        for goal in nested[].goals:
            self._proof[]._charge()
            if goal.status == _GOAL_DISCARDED:
                continue
            goal.frame._check()
            if goal.solution:
                goal.solution.value()._check()
            if goal.is_open():
                open_count += 1
            elif goal.is_deferred():
                deferred_count += 1
        self._proof[]._charge(96)
        if open_count and deferred_count:
            return String(open_count, " open, ", deferred_count, " deferred")
        if open_count:
            return "open" if open_count == 1 else String(open_count, " open")
        if deferred_count:
            return "deferred" if deferred_count == 1 else String(deferred_count, " deferred")
        return "solved"

    def format(self) raises LibError -> String:
        """Display endpoints, literal labels and checked/open/deferred/solved statuses without deriving anything.

        Returns:
            An owned trace. Checked means evidence exists; it does not assert absence of assumptions.

        Raises:
            LibError: For an expired context, endpoint or reason, or exhausted formatting work.
        """
        self._live()
        var text = self._start.format()
        for step in self._steps:
            self._proof[]._charge()
            _captured_expression(self._proof, 0, step.target)
            var spelling = step.target.format()
            var status = self._step_status(step)
            self._proof[]._charge(UInt64(spelling.byte_length()) + UInt64(status.byte_length()) + 6)
            text += String("\n= ", spelling, " [")
            if step.proof:
                var nested = step.proof.value()
                self._proof[]._charge(UInt64(nested[].name.byte_length()) + 2)
                text += String(nested[].name, ": ")
            elif step.label.byte_length():
                self._proof[]._charge(UInt64(step.label.byte_length()) + 2)
                text += String(step.label, ": ")
            text += String(status, "]")
        return text^

    def finish(self) raises LibError -> Step:
        """Compose the checked edges into equality of the chain's starting and current endpoints.

        Returns:
            A checked local step, reflexivity for an empty chain. No theorem is registered or parent finished.

        Raises:
            LibError: For open/deferred work, expired or inconsistent evidence, or exhaustion. Failure preserves
                the chain for retry; success also leaves it available for further appends.
        """
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            self._live()
            var frame = self._proof[].goals[0].frame
            var result = reflexivity(d, frame, self._start)
            d._require_step_scope(result.proof, frame)
            var previous = self._start
            for step in self._steps:
                self._proof[]._charge()
                _captured_expression(self._proof, 0, step.target)
                var evidence = step.proof.value()[]._reconstruct() if step.proof else step.reason.value()
                var reason = _calculation_reason(self._proof, previous, step.target, evidence)
                var next = dag_equality(d, previous, step.target, reason)
                result = transitive(d, result, next)
                d._require_step_scope(result.proof, frame)
                previous = step.target
            var final = d.convert(result.proof, self._start == self._current)
            d._require_step_scope(final, frame)
            return final
        except error:
            _rollback(d._state[], marks)
            raise error^


def _p_calc(source: ArcPointer[_DagProofState], goal: Int, start: Expr) raises LibError -> _DagCalculation:
    # Check activity once; the independent captured owner never consults the parent's later selected goal/status.
    var d = source[]._session()
    var marks = d._marks()
    try:
        if goal < 0 or goal >= len(source[].goals):
            raise LibError(LibErrorKind.SHAPE, "the selected proof goal does not exist")
        source[]._open(goal)
        _captured_expression(source, goal, start)
        var target = start == start
        var captured = _captured_proof(source, goal, target)
        return _DagCalculation(captured^, start)
    except error:
        _rollback(d._state[], marks)
        raise error^
