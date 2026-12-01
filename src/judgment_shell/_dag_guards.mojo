"""Factored guards with iterative normalization and constructive equivalence proofs over the bank session.

`Guard`, `GuardProofs` (exported), `meaning` and `normalize` work over a `Session`, its frames,
expressions and steps, with a flat arena, iterative traversals and caller-charged work. A guard keeps its session's state: guards and atoms of another session
are `WRONG_KERNEL`, and a stale atom is refused when its meaning is built (`KERNEL`, G6). Term identity is the
canonical bank node (`Expr.node`); the normal form orders conjuncts and disjuncts by the structural term order
(`compare`, T1.6). Connectives are read through the session's views and recognized by the core's declarations
(`core.and`, `core.or`, `core.True`, `core.False`).
"""
from .errors import _charge as _charge_work
from ._dag_order import _sort_term_indices

from std.collections import Dict
from std.memory import ArcPointer
from termbank import Budget
from fp.adt import (
    Cases,
    Choice,
    Data,
    GraphFoldHandler,
    GraphScratch,
    GraphView,
    GraphVisitor,
    Value,
    dag_fold_memoized,
    dag_visit_memoized,
)
from fp.matching import `match` as _match_cases

from .errors import LibError, LibErrorKind
from ._ws_state import _DagState
from ._ws_rows import _same
from ._ws_handles import Expr, Frame, Step, implies
from .ws_session import Session
from ._dag_builders import Props
from ._dag_derived import _frame_of, _lies_under
from ._dag_propositions import _Core, _core
from ._dag_views import TermView, dag_view


comptime _charge = _charge_work["guard work: ", True]


# ---------------------------------------------------------------- constructive, budgeted folds


def _fold(d: Session, terms: List[Expr], all_: Bool, mut budget: Budget, frame: Optional[Frame] = None) raises LibError -> Expr:
    # A right-nested conjunction (True for none) or disjunction (False for none), as `Props.all_`/`any_`.
    var p = Props(d, frame)
    return p.all_(terms, budget) if all_ else p.any_(terms, budget)


def _identity(d: Session, frame: Frame, p: Expr, mut budget: Budget) raises LibError -> Step:
    # p → p under the frame.
    _charge(budget)
    var h = d.assume(frame, p)
    return d.imp_intro(h, d.hypothesis(h))


def _compose(d: Session, frame: Frame, source: Expr, first: Step, second: Step,
             mut budget: Budget) raises LibError -> Step:
    # From source → b and b → c, source → c under the frame.
    _charge(budget)
    var h = d.assume(frame, source)
    return d.imp_intro(h, d.imp_elim(second, d.imp_elim(first, d.hypothesis(h))))


def _parts(d: Session, proof: Step, count: Int, mut budget: Budget) raises LibError -> List[Step]:
    # The members of a right-nested conjunction of `count` members, authored as one.
    var result = List[Step]()
    var rest = proof
    for i in range(count):
        _charge(budget)
        if i == count - 1:
            result.append(rest)
        else:
            result.append(d.and_left(rest))
            rest = d.and_right(rest)
    return result^


def _conjoin(d: Session, frame: Frame, proofs: List[Step], mut budget: Budget) raises LibError -> Step:
    # The right-nested conjunction of the proofs, `True` under the frame for none.
    _charge(budget)
    if len(proofs) == 0:
        return d.truth(frame)
    var result = proofs[len(proofs) - 1]
    for i in range(len(proofs) - 2, -1, -1):
        _charge(budget)
        result = d.and_intro(proofs[i], result)
    return result


def _inject(d: Session, terms: List[Expr], at: Int, proof: Step,
            mut budget: Budget) raises LibError -> Step:
    var frame = _frame_of(d, proof)
    # From a proof of terms[at], the right-nested disjunction of the terms.
    var result = proof
    if at < len(terms) - 1:
        var tail = List[Expr]()
        for i in range(at + 1, len(terms)):
            _charge(budget)
            tail.append(terms[i])
        var other = _fold(d, tail, False, budget, frame)
        result = d.or_left(result, other)
    for i in range(at - 1, -1, -1):
        _charge(budget)
        result = d.or_right(terms[i], result)
    return result


def _cases(d: Session, frame: Frame, terms: List[Expr], branches: List[Step], conclusion: Expr,
           mut budget: Budget) raises LibError -> Step:
    # From terms[i] → conclusion for each i, the disjunction of the terms implying the conclusion (False → it for
    # none).
    _charge(budget)
    if len(terms) == 0:
        var bottom = _fold(d, [], False, budget, frame)
        var h = d.assume(frame, bottom)
        return d.imp_intro(h, d.false_elim(d.hypothesis(h), conclusion))
    var result = branches[len(branches) - 1]
    var tail = terms[len(terms) - 1]
    for i in range(len(terms) - 2, -1, -1):
        _charge(budget)
        tail = _fold(d, [terms[i], tail], False, budget, frame)
        var h = d.assume(frame, tail)
        result = d.imp_intro(h, d.or_elim(d.hypothesis(h), branches[i], result))
    return result


def _lift(d: Session, frame: Frame, before: List[Expr], after: List[Expr], implications: List[Step],
          all_: Bool, mut budget: Budget) raises LibError -> Step:
    # From before[i] → after[i] for each i, the fold of `before` implying the fold of `after`.
    var source = _fold(d, before, all_, budget, frame)
    if len(before) == 0:
        return _identity(d, frame, source, budget)
    if all_:
        var h = d.assume(frame, source)
        var premise = d.hypothesis(h)
        var parts = _parts(d, premise, len(before), budget)
        var outputs = List[Step]()
        for i in range(len(before)):
            _charge(budget)
            outputs.append(d.imp_elim(implications[i], parts[i]))
        var proof = _conjoin(d, h, outputs, budget)
        return d.imp_intro(h, proof)
    var branches = List[Step]()
    for i in range(len(before)):
        _charge(budget)
        var h = d.assume(frame, before[i])
        var proof = d.imp_elim(implications[i], d.hypothesis(h))
        proof = _inject(d, after, i, proof, budget)
        branches.append(d.imp_intro(h, proof))
    var target = _fold(d, after, False, budget, frame)
    return _cases(d, frame, before, branches, target, budget)


# ---------------------------------------------------------------- the guard arena


@fieldwise_init
struct _Top(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _Bottom(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _Atom(Copyable):
    var term: Expr


@fieldwise_init
struct _All(Copyable):
    var edges: List[Int]


@fieldwise_init
struct _Any(Copyable):
    var edges: List[Int]


struct _GuardForm(Data):
    # The closed node forms: only an atom has a term, only a connective has edges.
    comptime Layer[R: Value] = Cases[_Top, _Bottom, _Atom, _All, _Any]


@fieldwise_init
struct _GuardNode(Copyable):
    var form: Choice[_GuardForm]


def _branch(all_: Bool, var edges: List[Int]) -> _GuardNode:
    # A connective node: a conjunction when `all_`, otherwise a disjunction.
    if all_:
        return _GuardNode(_All(edges^))
    return _GuardNode(_Any(edges^))


def _code(node: _GuardNode) -> UInt8:
    # The public variant tag of one node.
    comptime L = Choice[_GuardForm].Layer
    comptime assert L.count == 5 and L.Case[0] == _Top and L.Case[4] == _Any
    return UInt8(node.form.tag())


struct _GuardGraphView[o: ImmOrigin](GraphView, Movable):
    comptime Node = Int
    comptime Error = Never
    var nodes: Pointer[List[_GuardNode], Self.o]

    @always_inline
    def __init__(out self, nodes: Pointer[List[_GuardNode], Self.o]):
        self.nodes = nodes

    @always_inline
    def node_key(self, node: Int) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: Int) -> Int:
        ref form = self.nodes[][node].form
        if form.isa[_All]():
            return len(form[_All].edges)
        if form.isa[_Any]():
            return len(form[_Any].edges)
        return 0

    @always_inline
    def child(self, node: Int, index: Int) -> Int:
        ref form = self.nodes[][node].form
        if form.isa[_All]():
            return form[_All].edges[index]
        return form[_Any].edges[index]


def _edges(node: _GuardNode) -> List[Int]:
    # A copy of one node's child edges in order; leaves have none.
    return _match_cases(node.form,
        lambda (n: _Top) -> List[Int]: List[Int](),
        lambda (n: _Bottom) -> List[Int]: List[Int](),
        lambda (n: _Atom) -> List[Int]: List[Int](),
        lambda (n: _All) -> List[Int]: n.edges.copy(),
        lambda (n: _Any) -> List[Int]: n.edges.copy())


@fieldwise_init
struct _Relink[bo: MutOrigin, mo: MutOrigin](ImplicitlyCopyable):
    # Copying one node into another arena: its edges are shifted by `offset`,
    # or translated through `remap` when `remapped`, charging one unit each.
    var budget: Pointer[Budget, Self.bo]
    var remap: Pointer[Dict[Int, Int], Self.mo]
    var offset: Int
    var remapped: Bool


def _relinked[bo: MutOrigin, mo: MutOrigin](edges: List[Int], x: _Relink[bo, mo]) raises LibError -> List[Int]:
    var result = List[Int]()
    for edge in edges:
        _charge(x.budget[])
        result.append(x.remap[].get(edge).value() if x.remapped else x.offset + edge)
    return result^


def _relink[bo: MutOrigin, mo: MutOrigin](node: _GuardNode, ref[bo] budget: Budget, ref[mo] remap: Dict[Int, Int],
                                          offset: Int, remapped: Bool) raises LibError -> _GuardNode:
    var x = _Relink[bo, mo](Pointer(to=budget), Pointer(to=remap), offset, remapped)
    return _match_cases(node.form,
        lambda (n: _Top, x: _Relink[bo, mo]) raises LibError -> _GuardNode: _GuardNode(n),
        lambda (n: _Bottom, x: _Relink[bo, mo]) raises LibError -> _GuardNode: _GuardNode(n),
        lambda (n: _Atom, x: _Relink[bo, mo]) raises LibError -> _GuardNode: _GuardNode(n.copy()),
        lambda (n: _All, x: _Relink[bo, mo]) raises LibError -> _GuardNode: _branch(True, _relinked(n.edges, x)),
        lambda (n: _Any, x: _Relink[bo, mo]) raises LibError -> _GuardNode: _branch(False, _relinked(n.edges, x)),
        context=x)


@fieldwise_init
struct Guard(Movable):
    """Structured propositional guard over a `Session`."""

    var _state: ArcPointer[_DagState]
    var _nodes: List[_GuardNode]
    var _root: Int
    comptime TOP = UInt8(0)
    """The always-satisfied guard, with meaning True."""
    comptime BOTTOM = UInt8(1)
    """The impossible guard, with meaning False."""
    comptime ATOM = UInt8(2)
    """An opaque proposition."""
    comptime ALL = UInt8(3)
    """A conjunction of child guards, preserving their order."""
    comptime ANY = UInt8(4)
    """A disjunction of child guards, preserving their order."""

    @staticmethod
    def top(session: Session) -> Self:
        """Return the unconditionally true guard.

        Args:
            session: Owning session.

        Returns:
            `TOP` guard.
        """
        return Self(session._state.copy(), [_GuardNode(_Top())], 0)

    @staticmethod
    def bottom(session: Session) -> Self:
        """Return the unsatisfiable guard.

        Args:
            session: Owning session.

        Returns:
            `BOTTOM` guard.
        """
        return Self(session._state.copy(), [_GuardNode(_Bottom())], 0)

    @staticmethod
    def atom(proposition: Expr) -> Self:
        """Wrap an atomic proposition as a guard.

        Args:
            proposition: Proposition expression.

        Returns:
            `ATOM` guard.
        """
        return Self(proposition._state.copy(), [_GuardNode(_Atom(proposition))], 0)

    @staticmethod
    def all_(session: Session, var children: List[Self], mut budget: Budget) raises LibError -> Self:
        """Conjoin child guards.

        Args:
            session: Owning session.
            children: Child guards.
            budget: Work allowance.

        Returns:
            Conjunction guard.

        Raises:
            LibError: `WRONG_KERNEL` for another session's child, or `LIMIT`.
        """
        return _combine(session, True, children, budget)

    @staticmethod
    def any_(session: Session, var children: List[Self], mut budget: Budget) raises LibError -> Self:
        """Disjoin child guards.

        Args:
            session: Owning session.
            children: Child guards.
            budget: Work allowance.

        Returns:
            Disjunction guard.

        Raises:
            LibError: `WRONG_KERNEL` for another session's child, or `LIMIT`.
        """
        return _combine(session, False, children, budget)

    def kind(self) -> UInt8:
        """Return the guard tag (`TOP`, `BOTTOM`, `ATOM`, `ALL`, or `ANY`).

        Returns:
            Guard kind code.
        """
        return _code(self._nodes[self._root])

    def atom_term(self) raises LibError -> Expr:
        """Read the atomic proposition of an `ATOM` guard.

        Returns:
            Atomic proposition expression.

        Raises:
            LibError: `SHAPE` if the root is not ATOM.
        """
        ref form = self._nodes[self._root].form
        if not form.isa[_Atom]():
            raise LibError(LibErrorKind.SHAPE, "Expected an atomic guard")
        return form[_Atom].term

    def child_count(self) -> Int:
        """Number of child guards.

        Returns:
            Child count.
        """
        return len(_edges(self._nodes[self._root]))

    def child(self, index: Int, mut budget: Budget) raises LibError -> Self:
        """Read the `index`-th child guard.

        Args:
            index: Zero-based child index.
            budget: Work allowance.

        Returns:
            Child guard.

        Raises:
            LibError: `FORMAT` for an invalid position, or `LIMIT`.
        """
        var edges = _edges(self._nodes[self._root])
        if index < 0 or index >= len(edges):
            raise LibError(LibErrorKind.FORMAT, "Invalid guard child")
        return _compact(self, edges[index], budget)

    def clone(self, mut budget: Budget) raises LibError -> Self:
        """Copy this guard, charging `budget`.

        Args:
            budget: Work allowance.

        Returns:
            Deep copy of this guard.

        Raises:
            LibError: `LIMIT` on exhaustion.
        """
        return _compact(self, self._root, budget)

def _combine(d: Session, all_: Bool, children: List[Guard], mut budget: Budget) raises LibError -> Guard:
    var nodes = List[_GuardNode]()
    var roots = List[Int]()
    var unused = Dict[Int, Int]()
    for i in range(len(children)):
        _charge(budget)
        ref child = children[i]
        _same(child._state, d._state)
        var offset = len(nodes)
        for node in child._nodes:
            _charge(budget)
            nodes.append(_relink(node, budget, unused, offset, False))
        roots.append(offset + child._root)
    var root = len(nodes)
    nodes.append(_branch(all_, roots^))
    return Guard(d._state.copy(), nodes^, root)


struct _CompactReachVisitor[no: ImmOrigin, lo: MutOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var nodes: Pointer[List[_GuardNode], Self.no]
    var live: Pointer[List[Bool], Self.lo]
    var budget: Pointer[Budget, Self.bo]

    def __init__(
        out self,
        nodes: Pointer[List[_GuardNode], Self.no],
        live: Pointer[List[Bool], Self.lo],
        budget: Pointer[Budget, Self.bo],
    ):
        self.nodes = nodes
        self.live = live
        self.budget = budget

    @always_inline
    def visit(mut self, node: Int) raises LibError -> Bool:
        _charge(self.budget[])
        self.live[][node] = True
        ref form = self.nodes[][node].form
        if form.isa[_All]():
            _charge(self.budget[], UInt64(len(form[_All].edges)))
            return True
        if form.isa[_Any]():
            _charge(self.budget[], UInt64(len(form[_Any].edges)))
            return True
        return False


def _compact(g: Guard, root: Int, mut budget: Budget) raises LibError -> Guard:
    var live = List[Bool](length=len(g._nodes), fill=False)
    var graph = _GuardGraphView(Pointer(to=g._nodes))
    var visitor = _CompactReachVisitor(Pointer(to=g._nodes), Pointer(to=live), Pointer(to=budget))
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, root, visitor, scratch)
    var nodes = List[_GuardNode]()
    var remap = Dict[Int, Int]()
    for i in range(len(g._nodes)):
        _charge(budget)
        if not live[i]:
            continue
        var node = _relink(g._nodes[i], budget, remap, 0, True)
        remap[i] = len(nodes)
        nodes.append(node^)
    return Guard(g._state.copy(), nodes^, remap.get(root).value())


# ---------------------------------------------------------------- meanings


@fieldwise_init
struct _Meaning[po: ImmOrigin, bo: MutOrigin, ro: MutOrigin](ImplicitlyCopyable):
    # The builder, allowance, and meanings of earlier nodes, for one node's clauses.
    var p: Pointer[Props, Self.po]
    var budget: Pointer[Budget, Self.bo]
    var result: Pointer[List[Expr], Self.ro]


def _meaning_parts[po: ImmOrigin, bo: MutOrigin, ro: MutOrigin](
    edges: List[Int], x: _Meaning[po, bo, ro]
) raises LibError -> List[Expr]:
    var children = List[Expr]()
    for child in edges:
        _charge(x.budget[])
        children.append(x.result[][child])
    return children^


def _meaning_unit[po: ImmOrigin, bo: MutOrigin, ro: MutOrigin](
    top: Bool, x: _Meaning[po, bo, ro]
) raises LibError -> Int:
    x.result[].append(x.p[].true_() if top else x.p[].false_())
    return 0


def _meaning_atom[po: ImmOrigin, bo: MutOrigin, ro: MutOrigin](
    a: _Atom, x: _Meaning[po, bo, ro]
) raises LibError -> Int:
    # The builder checks the atom's session (WRONG_KERNEL), its liveness (KERNEL) and its type (SHAPE).
    x.result[].append(x.p[]._proposition(a.term))
    return 0


def _meaning_all[po: ImmOrigin, bo: MutOrigin, ro: MutOrigin](edges: List[Int], all_: Bool,
                                                              x: _Meaning[po, bo, ro]) raises LibError -> Int:
    var children = _meaning_parts(edges, x)
    x.result[].append(x.p[].all_(children, x.budget[]) if all_ else x.p[].any_(children, x.budget[]))
    return 0


def _meaning_of[po: ImmOrigin, bo: MutOrigin, ro: MutOrigin](ref[po] p: Props, node: _GuardNode,
                                                            ref[bo] budget: Budget,
                                                            ref[ro] result: List[Expr]) raises LibError:
    var x = _Meaning[po, bo, ro](Pointer(to=p), Pointer(to=budget), Pointer(to=result))
    _ = _match_cases(node.form,
        lambda (n: _Top, x: _Meaning[po, bo, ro]) raises LibError -> Int: _meaning_unit(True, x),
        lambda (n: _Bottom, x: _Meaning[po, bo, ro]) raises LibError -> Int: _meaning_unit(False, x),
        lambda (n: _Atom, x: _Meaning[po, bo, ro]) raises LibError -> Int: _meaning_atom(n, x),
        lambda (n: _All, x: _Meaning[po, bo, ro]) raises LibError -> Int: _meaning_all(n.edges, True, x),
        lambda (n: _Any, x: _Meaning[po, bo, ro]) raises LibError -> Int: _meaning_all(n.edges, False, x),
        context=x)


def _meanings(p: Props, g: Guard, mut budget: Budget) raises LibError -> List[Expr]:
    _same(g._state, p._session._state)
    var result = List[Expr]()
    for node in g._nodes:
        _charge(budget)
        _meaning_of(p, node, budget, result)
    return result^


def meaning(session: Session, g: Guard, mut budget: Budget, frame: Optional[Frame] = None) raises LibError -> Expr:
    """Build the propositional meaning of guard `g`.

    Args:
        session: Owning session.
        g: Structured guard.
        budget: Work allowance.
        frame: Optional frame.

    Returns:
        Guard proposition expression.

    Raises:
        LibError: `WRONG_KERNEL` for another session's guard or atom, `SHAPE` for a non-proposition atom,
            `KERNEL` for a stale atom, or `LIMIT`.
    """
    var p = Props(session, frame)
    var values = _meanings(p, g, budget)
    return values[g._root]


struct GuardProofs(Movable):
    """Retain a normalized guard and constructive proofs in both directions, as `GuardProofs`."""

    var normalized: Guard
    """The factored normal form; no distribution or classical simplification."""
    var forward: Step
    """A proof of the original meaning implying the normalized meaning."""
    var backward: Step
    """A proof of the normalized meaning implying the original meaning."""

    def __init__(out self, var normalized: Guard, forward: Step, backward: Step):
        """Retain the normal form and the two implication proofs.

        Args:
            normalized: The normalized guard, consumed by construction.
            forward: The checked forward implication.
            backward: The checked backward implication.
        """
        self.normalized = normalized^
        self.forward = forward
        self.backward = backward


def _child_terms(g: Guard, node: Int, values: List[Expr], mut budget: Budget) raises LibError -> List[Expr]:
    var result = List[Expr]()
    for child in _edges(g._nodes[node]):
        _charge(budget)
        result.append(values[child])
    return result^


# ---------------------------------------------------------------- reading a proposition's positive structure


comptime _LEAF = 0
comptime _AND = 1
comptime _OR = 2
comptime _TRUE = 3
comptime _FALSE = 4


def _connective(d: Session, core: _Core, term: Expr,
                mut budget: Budget) raises LibError -> Tuple[Int, List[Expr]]:
    # The positive core connective at a term's head and, for ∧ and ∨, its two operands; `_LEAF` for anything else.
    var operands = List[Expr]()
    var inspected = dag_view(d, term, budget)
    var declaration: Optional[UInt32] = None
    if inspected.kind() == TermView.CONSTANT:
        declaration = inspected._constant_id()
    elif inspected.kind() == TermView.APPLY:
        var head = dag_view(d, inspected.apply()[0], budget)
        if head.kind() == TermView.CONSTANT:
            declaration = head._constant_id()
    if not declaration:
        return (_LEAF, operands^)
    var k = declaration.value()
    if k == core.and_ or k == core.or_:
        if inspected.kind() != TermView.APPLY or len(inspected.apply()[1]) != 2:
            raise LibError(LibErrorKind.SHAPE, "the derived rule requires the stated core connective")
        operands = inspected.apply()[1].copy()
        return (_AND if k == core.and_ else _OR, operands^)
    if k == core.true_:
        return (_TRUE, operands^)
    if k == core.false_:
        return (_FALSE, operands^)
    return (_LEAF, operands^)


def _dag_from_term(d: Session, term: Expr, mut budget: Budget) raises LibError -> Guard:
    """Read the core positive connectives of a proposition as a guard without guessing any theorem metadata: ∧ and
    ∨ become ALL and ANY, `True` and `False` TOP and BOTTOM, anything else an atom. Shared
    subterms become one node.

    Args:
        d: The session.
        term: An expression of the session.
        budget: Shared allowance for the traversal and the views.

    Returns:
        A guard whose meaning is the term.

    Raises:
        LibError: `WRONG_KERNEL` for another session's term; `KERNEL` for a stale one or a core without the
            connectives; `SHAPE` for ∧ or ∨ not applied to two operands, or an unviewable node; `LIMIT`.
    """
    _same(term._state, d._state)
    var core = _core(d, budget)
    var work: List[Tuple[Expr, Bool]] = [(term, False)]
    var nodes = List[_GuardNode]()
    var mapped = Dict[UInt32, Int]()
    while len(work):
        _charge(budget)
        var task = work.pop()
        var t = task[0]
        var node = t.node()
        if node in mapped:
            continue
        var form = _connective(d, core, t, budget)
        if form[0] == _AND or form[0] == _OR:
            ref children = form[1]
            if not task[1]:
                work.append((t, True))
                work.append((children[1], False))
                work.append((children[0], False))
                continue
            mapped[node] = len(nodes)
            var edges: List[Int] = [mapped.get(children[0].node()).value(), mapped.get(children[1].node()).value()]
            nodes.append(_branch(form[0] == _AND, edges^))
        else:
            var leaf: _GuardNode
            if form[0] == _TRUE:
                leaf = _GuardNode(_Top())
            elif form[0] == _FALSE:
                leaf = _GuardNode(_Bottom())
            else:
                leaf = _GuardNode(_Atom(t))
            mapped[node] = len(nodes)
            nodes.append(leaf^)
    return Guard(d._state.copy(), nodes^, mapped.get(term.node()).value())


# ---------------------------------------------------------------- structural proofs between flattened nodes


def _inject_tree(d: Session, frame: Frame, g: Guard, root: Int, values: List[Expr], premise: Step,
                 mut budget: Budget) raises LibError -> Step:
    var proposition = premise.statement()
    if proposition.node() == d.false_().node():
        return d.false_elim(premise, values[root])
    var paths: List[Tuple[Int, Int, Int]] = [(root, -1, -1)]
    var pending: List[Int] = [0]
    var found = -1
    var result = premise
    while len(pending):
        _charge(budget)
        var at = pending.pop()
        var node = paths[at][0]
        if values[node].node() == proposition.node():
            found = at
            break
        ref form = g._nodes[node].form
        if form.isa[_Top]():
            result = d.truth(frame)
            found = at
            break
        if form.isa[_Any]():
            ref edges = form[_Any].edges
            for i in range(len(edges) - 1, -1, -1):
                _charge(budget)
                pending.append(len(paths))
                paths.append((edges[i], at, i))
    if found < 0:
        raise LibError(LibErrorKind.SHAPE, "Guard normalization lost a disjunct")
    while paths[found][1] >= 0:
        _charge(budget)
        var parent = paths[found][1]
        var children = _child_terms(g, paths[parent][0], values, budget)
        result = _inject(d, children, paths[found][2], result, budget)
        found = parent
    return result


struct _StructuralAnyFold[do: ImmOrigin, go: ImmOrigin, vo: ImmOrigin, bo: MutOrigin](GraphFoldHandler, Movable):
    comptime Node = Int
    comptime Result = Step
    comptime Error = LibError
    var d: Pointer[Session, Self.do]
    var frame: Frame
    var g: Pointer[Guard, Self.go]
    var target: Int
    var values: Pointer[List[Expr], Self.vo]
    var budget: Pointer[Budget, Self.bo]

    def __init__(
        out self,
        d: Pointer[Session, Self.do],
        frame: Frame,
        g: Pointer[Guard, Self.go],
        target: Int,
        values: Pointer[List[Expr], Self.vo],
        budget: Pointer[Budget, Self.bo],
    ):
        self.d = d
        self.frame = frame
        self.g = g
        self.target = target
        self.values = values
        self.budget = budget

    @always_inline
    def enter(mut self, node: Int, state: NoneType) raises LibError -> Optional[Step]:
        _charge(self.budget[])
        ref form = self.g[]._nodes[node].form
        if form.isa[_Any]():
            _charge(self.budget[], UInt64(len(form[_Any].edges)))
            return None
        # Top, Bottom, Atom and All are opaque disjuncts.
        var h = self.d[].assume(self.frame, self.values[][node])
        var premise = self.d[].hypothesis(h)
        var result = _inject_tree(self.d[], h, self.g[], self.target, self.values[], premise, self.budget[])
        return Optional(self.d[].imp_intro(h, result))

    @always_inline
    def fold(mut self, node: Int, state: NoneType, children: Span[Step, _]) raises LibError -> Step:
        var terms = _child_terms(self.g[], node, self.values[], self.budget[])
        var branches = List[Step](capacity=len(children))
        for i in range(len(children)):
            _charge(self.budget[])
            branches.append(children[i])
        return _cases(self.d[], self.frame, terms, branches, self.values[][self.target], self.budget[])


def _structural_any(d: Session, frame: Frame, g: Guard, source: Int, target: Int, values: List[Expr],
                    mut budget: Budget) raises LibError -> Step:
    var graph = _GuardGraphView(Pointer(to=g._nodes))
    var handler = _StructuralAnyFold(
        Pointer(to=d), frame, Pointer(to=g), target, Pointer(to=values), Pointer(to=budget)
    )
    var scratch = GraphScratch[Step]()
    return dag_fold_memoized(graph, source, handler, scratch)


struct _StructuralAllFold[do: ImmOrigin, go: ImmOrigin, vo: ImmOrigin, lo: ImmOrigin, bo: MutOrigin](
    GraphFoldHandler, Movable
):
    comptime Node = Int
    comptime Result = Step
    comptime Error = LibError
    var d: Pointer[Session, Self.do]
    var frame: Frame
    var g: Pointer[Guard, Self.go]
    var values: Pointer[List[Expr], Self.vo]
    var leaves: Pointer[Dict[UInt32, Step], Self.lo]
    var budget: Pointer[Budget, Self.bo]

    def __init__(
        out self,
        d: Pointer[Session, Self.do],
        frame: Frame,
        g: Pointer[Guard, Self.go],
        values: Pointer[List[Expr], Self.vo],
        leaves: Pointer[Dict[UInt32, Step], Self.lo],
        budget: Pointer[Budget, Self.bo],
    ):
        self.d = d
        self.frame = frame
        self.g = g
        self.values = values
        self.leaves = leaves
        self.budget = budget

    @always_inline
    def enter(mut self, node: Int, state: NoneType) raises LibError -> Optional[Step]:
        _charge(self.budget[])
        ref form = self.g[]._nodes[node].form
        if form.isa[_All]():
            _charge(self.budget[], UInt64(len(form[_All].edges)))
            return None
        if form.isa[_Top]():
            return Optional(self.d[].truth(self.frame))
        var found = self.leaves[].get(self.values[][node].node())
        if not found:
            raise LibError(LibErrorKind.SHAPE, "Guard normalization lost a conjunct")
        return Optional(found.value())

    @always_inline
    def fold(mut self, node: Int, state: NoneType, children: Span[Step, _]) raises LibError -> Step:
        var proofs = List[Step](capacity=len(children))
        for i in range(len(children)):
            _charge(self.budget[])
            proofs.append(children[i])
        return _conjoin(self.d[], self.frame, proofs, self.budget[])


def _structural_all(d: Session, frame: Frame, g: Guard, source: Int, target: Int, values: List[Expr],
                    mut budget: Budget) raises LibError -> Step:
    var h = d.assume(frame, values[source])
    var premise = d.hypothesis(h)
    var work: List[Tuple[Int, Step]] = [(source, premise)]
    var leaves = Dict[UInt32, Step]()
    var bottom: Optional[Step] = None
    while len(work):
        _charge(budget)
        var task = work.pop()
        ref node = g._nodes[task[0]].form
        if node.isa[_All]():
            ref edges = node[_All].edges
            var proofs = _parts(d, task[1], len(edges), budget)
            for i in range(len(edges)):
                _charge(budget)
                work.append((edges[i], proofs[i]))
        else:
            # Top, Bottom, Atom and Any are opaque conjuncts.
            leaves[values[task[0]].node()] = task[1]
            if node.isa[_Bottom]():
                bottom = task[1]
    if bottom:
        return d.imp_intro(h, d.false_elim(bottom.value(), values[target]))
    var graph = _GuardGraphView(Pointer(to=g._nodes))
    var handler = _StructuralAllFold(
        Pointer(to=d), h, Pointer(to=g), Pointer(to=values), Pointer(to=leaves), Pointer(to=budget)
    )
    var scratch = GraphScratch[Step]()
    return d.imp_intro(h, dag_fold_memoized(graph, target, handler, scratch))


def _structural(d: Session, frame: Frame, g: Guard, source: Int, target: Int, values: List[Expr],
                all_: Bool, mut budget: Budget) raises LibError -> Step:
    if values[source].node() == values[target].node():
        return _identity(d, frame, values[source], budget)
    if all_:
        return _structural_all(d, frame, g, source, target, values, budget)
    return _structural_any(d, frame, g, source, target, values, budget)


# ---------------------------------------------------------------- normalization


struct _Normalizing(Movable):
    # The normal-form arena under construction and, per original node, its
    # meaning, normal node, and proofs in both directions.
    var result: Guard
    var values: List[Expr]
    var mapped: List[Int]
    var forward: List[Step]
    var backward: List[Step]
    var original: List[Expr]

    def __init__(out self, var result: Guard, var values: List[Expr], var mapped: List[Int],
                 var forward: List[Step], var backward: List[Step], var original: List[Expr]):
        self.result = result^
        self.values = values^
        self.mapped = mapped^
        self.forward = forward^
        self.backward = backward^
        self.original = original^


@fieldwise_init
struct _Normalize[do: ImmOrigin, so: MutOrigin, bo: MutOrigin](ImplicitlyCopyable):
    # The session, normalization state, and allowance for one original node `i`.
    var d: Pointer[Session, Self.do]
    var s: Pointer[_Normalizing, Self.so]
    var budget: Pointer[Budget, Self.bo]
    var frame: Frame
    var i: Int


def _normal_same[do: ImmOrigin, so: MutOrigin, bo: MutOrigin](normal: Int,
                                                              x: _Normalize[do, so, bo]) raises LibError -> Int:
    # The node's meaning is unchanged: both directions are the identity.
    ref s = x.s[]
    var same = _identity(x.d[], x.frame, s.original[x.i], x.budget[])
    s.forward.append(same)
    s.backward.append(same)
    s.mapped.append(normal)
    return 0


def _normal_atom[do: ImmOrigin, so: MutOrigin, bo: MutOrigin](x: _Normalize[do, so, bo]) raises LibError -> Int:
    ref s = x.s[]
    var normal = len(s.result._nodes)
    s.result._nodes.append(_GuardNode(_Atom(s.original[x.i])))
    s.values.append(s.original[x.i])
    return _normal_same(normal, x)


def _normal_branch[do: ImmOrigin, so: MutOrigin, bo: MutOrigin](edges: List[Int], all_: Bool,
                                                                x: _Normalize[do, so, bo]) raises LibError -> Int:
    ref d = x.d[]
    ref s = x.s[]
    ref budget = x.budget[]
    var frame = x.frame
    var i = x.i
    var normal: Int
    var kind = Guard.ALL if all_ else Guard.ANY
    var unit = 0 if all_ else 1
    var annihilator = 1 if all_ else 0
    var children = List[Int]()
    var flat = List[Int]()
    var before = List[Expr]()
    var after = List[Expr]()
    var fs = List[Step]()
    var bs = List[Step]()
    var annihilated = False
    for child in edges:
        _charge(budget)
        var n = s.mapped[child]
        children.append(n)
        before.append(s.original[child])
        after.append(s.values[n])
        fs.append(s.forward[child])
        bs.append(s.backward[child])
        var code = _code(s.result._nodes[n])
        if code == _code(s.result._nodes[annihilator]):
            annihilated = True
        elif code == kind:
            for edge in _edges(s.result._nodes[n]):
                _charge(budget)
                flat.append(edge)
        elif code != _code(s.result._nodes[unit]):
            flat.append(n)
    var stage = len(s.result._nodes)
    s.result._nodes.append(_branch(all_, children^))
    s.values.append(_fold(d, after, all_, budget, frame))
    if annihilated:
        normal = annihilator
    else:
        _sort_term_indices(d, s.values, flat, budget)
        var unique = List[Int]()
        var terms = List[Expr]()
        for child in flat:
            _charge(budget)
            if len(unique) == 0 or s.values[unique[len(unique) - 1]].node() != s.values[child].node():
                unique.append(child)
                terms.append(s.values[child])
        if len(unique) == 0:
            normal = unit
        elif len(unique) == 1:
            normal = unique[0]
        else:
            normal = len(s.result._nodes)
            s.result._nodes.append(_branch(all_, unique^))
            s.values.append(_fold(d, terms, all_, budget, frame))
    if s.original[i].node() != s.values[normal].node():
        var f = _lift(d, frame, before, after, fs, all_, budget)
        var b = _lift(d, frame, after, before, bs, all_, budget)
        var sf = _structural(d, frame, s.result, stage, normal, s.values, all_, budget)
        var sb = _structural(d, frame, s.result, normal, stage, s.values, all_, budget)
        s.forward.append(_compose(d, frame, s.original[i], f, sf, budget))
        s.backward.append(_compose(d, frame, s.values[normal], sb, b, budget))
        s.mapped.append(normal)
        return 0
    return _normal_same(normal, x)


def _normal_node[do: ImmOrigin, so: MutOrigin, bo: MutOrigin](ref[do] d: Session, frame: Frame,
                                                              ref[so] s: _Normalizing, i: Int, node: _GuardNode,
                                                              ref[bo] budget: Budget) raises LibError:
    # Append original node `i`'s normal node, meaning, and both proofs.
    var x = _Normalize[do, so, bo](Pointer(to=d), Pointer(to=s), Pointer(to=budget), frame, i)
    _ = _match_cases(node.form,
        lambda (n: _Top, x: _Normalize[do, so, bo]) raises LibError -> Int: _normal_same(0, x),
        lambda (n: _Bottom, x: _Normalize[do, so, bo]) raises LibError -> Int: _normal_same(1, x),
        lambda (n: _Atom, x: _Normalize[do, so, bo]) raises LibError -> Int: _normal_atom(x),
        lambda (n: _All, x: _Normalize[do, so, bo]) raises LibError -> Int: _normal_branch(n.edges, True, x),
        lambda (n: _Any, x: _Normalize[do, so, bo]) raises LibError -> Int: _normal_branch(n.edges, False, x),
        context=x)


def normalize(session: Session, frame: Frame, g: Guard, mut budget: Budget) raises LibError -> GuardProofs:
    """Normalize guard `g` at `frame` with bidirectional equivalence proofs.

    Children of ALL and ANY nodes are flattened, ordered by their meanings' structural order (`compare`, which
    does not depend on interning history), and deduplicated by node.

    Args:
        session: Owning session.
        frame: Proof frame.
        g: Structured guard.
        budget: Work allowance.

    Returns:
        Normalized `GuardProofs`.

    Raises:
        LibError: `WRONG_KERNEL` for another session's guard, atom or frame, `SHAPE` for a non-proposition atom,
            `KERNEL` for a stale handle or an atom whose locals lie outside the frame, `LIMIT`, or a refused step.
    """
    _same(g._state, session._state)
    _same(frame._state, session._state)
    frame._check()
    var p = Props(session, frame)
    var original = _meanings(p, g, budget)
    for term in original:
        _charge(budget)
        _lies_under(session, frame, term)
    var result = Guard.top(session)
    var values: List[Expr] = [_fold(session, [], True, budget, frame)]
    result._nodes.append(_GuardNode(_Bottom()))
    values.append(_fold(session, [], False, budget, frame))
    var s = _Normalizing(result^, values^, List[Int](), List[Step](), List[Step](), original^)
    for i in range(len(g._nodes)):
        _charge(budget)
        _normal_node(session, frame, s, i, g._nodes[i], budget)
    s.result._root = s.mapped[g._root]
    var compact = _compact(s.result, s.result._root, budget)
    # The session's checked steps are the final authority for both advertised statements.
    var normalized = s.values[s.result._root]
    var expected_f = p.imp(s.original[g._root], normalized)
    var expected_b = p.imp(normalized, s.original[g._root])
    var verified = (s.forward[g._root].statement().node() == expected_f.node()
                    and s.backward[g._root].statement().node() == expected_b.node())
    if not verified:
        raise LibError(LibErrorKind.SHAPE, "Guard proof does not establish the advertised implication")
    return GuardProofs(compact^, s.forward[g._root], s.backward[g._root])
