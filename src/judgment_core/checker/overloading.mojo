"""The theory pass's overloading check: defining declarations stay well formed (K2.7, Lemma Y-3b, Definition Y-5b).

A *unit* is a defining declaration's left-hand item with its body
(Definition Y-4): a definition `c := b` (part 0), a type definition of `κ`
by `P` (part 0), a specification's constant `cᵢ` with its `tᵢ` (part i), a
class's predicate (part 1, Definition Y-8), and an instance definition
`c[τ̄] := b` (part 0). The logic core's declarations are no units.

An *item* is one node: a type headed by a type definition, or a constant
instance `c[τ̄]` of a unit's constant or an overloaded constant, as the
spine of its type arguments alone. Type variables are read without sorts.

`add_defining` checks one new unit `p*` against the theory `T` it is added
to, by Lemma Y-3b: its orthogonality (instance definitions only), the
starts (p*, and for an instance definition every unit of `T` with an end
whose constant reaches p*'s, closed backward through instance definitions),
and Kunčar's reduction from them in rounds over (start, item) pairs, with
acyclicity (no item an instance of its start's left-hand item) and
composability of the final items. A step through a unit that is not a
start replaces the item by that unit's end set, instantiated; the end set
of a unit is its reduction in the theory just after its declaration,
computed once per pass and cached in a frozen form that outlives the
row's scratch (an end that a later instance definition of `T` matches is
expanded again), and indexed per overloaded constant (K2.7's second
index). End sets are recomputed per pass rather
than published as snapshot entries (LC-13): no verdict format changes, at
the cost of reading the visible units once per pass that meets an instance
definition.

Matching and unification walk types with explicit stacks; equality is
structural, so a scratch node and the view node of the same structure
agree. Every step is charged (G3).
"""
from std.collections import Dict
from std.memory import Pointer

from fp.adt import GraphVisitor, dag_visit_memoized
from termbank.dag import (
    DECL_CLASS, DECL_DEFINITION, DECL_INSTANCE_DEFINITION, DECL_LITERAL_KIND, DECL_OVERLOADED_CONSTANT,
    DECL_SPECIFICATION, DECL_TYPE_DEFINITION, T_NODE,
)

from ..checker_base import (
    CheckFail, DETAIL_DECL_FORM, DETAIL_SCRATCH, NO_REF, is_scratch, K_APPLY, K_BOUND, K_CONSTANT, K_LAMBDA, K_LITERAL, K_LOCAL,
    K_TYPE_CONSTRUCTOR, NONE, OP_COUNT, Ref, RefusalKind, fail, scratch_index,
)
from ..checker_engine import J_TYPES, constant_type, make_spine, new_map_job, subst_type, type_arity
from ..checker_facts import th_after, th_count, th_entry, th_includes
from ..checker_graph import _RefGraphView, _ref_head
from ..checker_rules import class_alpha, class_body, class_statement
from ..checker_scratch import SNode, Scratch, charge_steps
from ..checker_terms import make_node, t_arity, t_child, t_head, t_payload, t_spooled, type_params
from .dag_view import DagCheckView
from .literal_kinds import KindLayout

comptime _NEW = -1
"""The unit being added, `p*`."""
comptime _FINAL = -2
"""An item that is an instance of no left-hand item."""
comptime _INERT = -3
"""An item of no unit: a plain constant or type constructor."""


@always_inline
def unit_key(d: UInt32, part: UInt32) -> Int:
    """A unit's key: its declaration and part.

    Args:
        d: The declaration.
        part: The part.

    Returns:
        The declaration in the low 32 bits, the part above.
    """
    return Int(d) | (Int(part) << 32)


struct Defining(Movable):
    """What the overloading check reads per pass: instance definitions per constant, and units' end sets."""

    var instances: Dict[Int, List[UInt32]]
    """Per overloaded constant, the instance definitions scanned so far."""
    var instance_scanned: Dict[Int, Int]
    """Per segment, the last position scanned for instance definitions."""
    var units: List[Int]
    """Every unit of the scanned positions, by key."""
    var unit_scanned: Dict[Int, Int]
    """Per segment, the last position scanned for units."""
    var ends: Dict[Int, List[UInt64]]
    """Per unit, its end set in the theory just after its declaration, frozen (`_freeze`): the scratch is truncated
    after every row, so a cached end holds no scratch node."""
    var holders: Dict[Int, List[Int]]
    """Per overloaded constant, the units with an end of it: K2.7's second index, for the units indexed so far."""
    var indexed: Int
    """How many of `units` are in `holders`."""

    def __init__(out self):
        """Start with nothing scanned."""
        self.instances = Dict[Int, List[UInt32]]()
        self.instance_scanned = Dict[Int, Int]()
        self.units = List[Int]()
        self.unit_scanned = Dict[Int, Int]()
        self.ends = Dict[Int, List[UInt64]]()
        self.holders = Dict[Int, List[Int]]()
        self.indexed = 0


def _core_segment(v: DagCheckView) raises CheckFail -> UInt32:
    return v.decl_segment(v.head_decl(v.core().forall_))


def unit_count(v: DagCheckView, d: UInt32) raises CheckFail -> Int:
    """How many units a declaration has: one per specification constant, one for the other defining forms.

    Args:
        v: The view.
        d: A declaration.

    Returns:
        0 for a declaration that defines nothing, or of the logic core.

    Raises:
        CheckFail: What the view raises.
    """
    if v.decl_segment(d) == _core_segment(v):
        return 0
    var kind = v.decl_kind(d)
    if kind == DECL_SPECIFICATION:
        return Int(v.decl_operand(d, 0))
    if kind == DECL_DEFINITION or kind == DECL_TYPE_DEFINITION or kind == DECL_CLASS or kind == DECL_INSTANCE_DEFINITION:
        return 1
    return 0


def unit_part(v: DagCheckView, d: UInt32, i: Int) raises CheckFail -> UInt32:
    """The part of a declaration's i-th unit: i + 1 for a specification, 1 for a class, else 0.

    Args:
        v: The view.
        d: A declaration with units.
        i: The unit, below `unit_count`.

    Returns:
        The part.

    Raises:
        CheckFail: What the view raises.
    """
    var kind = v.decl_kind(d)
    if kind == DECL_SPECIFICATION:
        return UInt32(i + 1)
    if kind == DECL_CLASS:
        return 1
    return 0


def _spec_parts(v: DagCheckView, mut s: Scratch, d: UInt32, i: Int) raises CheckFail -> Tuple[Ref, Ref]:
    # A specification's witness ∀v₁ … v_k. Eq(v₁, t₁) → … → φ: the type of vᵢ and tᵢ (i from 1).
    var k = Int(v.decl_operand(d, 0))
    var x = Ref(v.decl_operand(v.decl_operand(d, UInt32(k + 1)), 1))
    var tau = Ref(0)
    for j in range(k):
        if j + 1 == i:
            tau = t_child(v, s, x, 0)
        x = t_child(v, s, t_child(v, s, x, 1), 1)
    for _ in range(i - 1):
        x = t_child(v, s, x, 1)
    return (tau, t_child(v, s, t_child(v, s, x, 0), 2))


def unit_lhs_body(v: DagCheckView, mut s: Scratch, sig: UInt32, key: Int) raises CheckFail -> Tuple[Ref, Ref]:
    """A unit's left-hand item and body (Definition Y-4).

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        key: The unit.

    Returns:
        The left-hand item, as a node, and the body.

    Raises:
        CheckFail: `MISMATCH` for a malformed declaration; what the view raises.
    """
    var d = UInt32(key & 0xFFFF_FFFF)
    var part = UInt32(key >> 32)
    var kind = v.decl_kind(d)
    var at = len(s.refs)
    if kind == DECL_DEFINITION:
        for i in range(Int(v.decl_operand(d, 4))):
            s.refs.append(Ref(v.decl_operand(d, UInt32(5 + i))))
        return (make_spine(v, s, sig, v.decl_head(d), at), Ref(v.decl_operand(d, 2)))
    if kind == DECL_TYPE_DEFINITION:
        var n = Int(v.decl_operand(d, 3))
        for i in range(n):
            s.refs.append(Ref(v.decl_operand(d, UInt32(4 + i))))
        return (make_node(v, s, v.part_head(d, 0), 0, 0, at), Ref(v.decl_operand(d, UInt32(4 + n))))
    if kind == DECL_INSTANCE_DEFINITION:
        var c = v.decl_operand(d, 0)
        var n = Int(v.decl_operand(d, 1))
        for i in range(n):
            s.refs.append(Ref(v.decl_operand(d, UInt32(2 + i))))
        return (make_spine(v, s, sig, v.decl_head(c), at), Ref(v.decl_operand(d, UInt32(2 + n))))
    if kind == DECL_CLASS:
        var eq = class_statement(v, s, sig, d)
        return (t_child(v, s, eq, 1), t_child(v, s, eq, 2))
    if kind == DECL_SPECIFICATION:
        var parts = _spec_parts(v, s, d, Int(part))
        var words = len(s.words)
        var m = type_params(v, s, parts[0])
        for i in range(m):
            s.refs.append(Ref(s.words[words + i]))
        s.words.shrink(words)
        return (make_spine(v, s, sig, v.part_head(d, part), at), parts[1])
    raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)


def unit_body(v: DagCheckView, mut s: Scratch, sig: UInt32, key: Int) raises CheckFail -> Ref:
    """A unit's body (Definition Y-4), read without the unit's own head.

    The producer registers a declaration's heads after its row, so the theory pass, whose view may end between the
    two, builds the declaration's own unit from its operands alone.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        key: The unit.

    Returns:
        The body.

    Raises:
        CheckFail: `MISMATCH` for a malformed declaration; what the view raises.
    """
    var d = UInt32(key & 0xFFFF_FFFF)
    var part = UInt32(key >> 32)
    var kind = v.decl_kind(d)
    if kind == DECL_DEFINITION:
        return Ref(v.decl_operand(d, 2))
    if kind == DECL_TYPE_DEFINITION:
        return Ref(v.decl_operand(d, UInt32(4 + Int(v.decl_operand(d, 3)))))
    if kind == DECL_INSTANCE_DEFINITION:
        return Ref(v.decl_operand(d, UInt32(2 + Int(v.decl_operand(d, 1)))))
    if kind == DECL_CLASS:
        return class_body(v, s, sig, d)
    if kind == DECL_SPECIFICATION:
        return _spec_parts(v, s, d, Int(part))[1]
    raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)


def _unit_of_head(v: DagCheckView, h: UInt32) raises CheckFail -> Int:
    # The unit whose left-hand item a constant's or a type's head names; -1 for none (a plain constant or type
    # constructor, a type definition's abs or rep, the logic core's); NONE's key for an overloaded constant.
    var d = v.head_decl(h)
    if d == NONE or v.decl_segment(d) == _core_segment(v):
        return -1
    var kind = v.decl_kind(d)
    var part = v.head_part(h)
    if kind == DECL_OVERLOADED_CONSTANT:
        return -4
    if kind == DECL_DEFINITION and part == 0:
        return unit_key(d, 0)
    if kind == DECL_TYPE_DEFINITION and part == 0 and v.head_class(h) == K_TYPE_CONSTRUCTOR:
        return unit_key(d, 0)
    if kind == DECL_SPECIFICATION and part >= 1:
        return unit_key(d, part)
    if kind == DECL_CLASS and part == 1:
        return unit_key(d, 1)
    return -1


struct _BodyTypesVisitor[
    vo: ImmOrigin,
    no: ImmOrigin,
    so: MutOrigin,
    co: MutOrigin,
    ho: MutOrigin,
    oo: MutOrigin,
](GraphVisitor):
    comptime Node = Ref
    comptime Error = CheckFail

    var v: Pointer[DagCheckView, Self.vo]
    var nodes: Pointer[List[SNode], Self.no]
    var steps: Pointer[UInt64, Self.so]
    var charged: Pointer[UInt64, Self.co]
    var have: Pointer[Dict[Int, Bool], Self.ho]
    var out: Pointer[List[Ref], Self.oo]
    var visited: UInt64
    var max_visits: UInt64

    @always_inline
    def __init__(
        out self,
        ref [Self.vo] v: DagCheckView,
        ref [Self.no] nodes: List[SNode],
        ref [Self.so] steps: UInt64,
        ref [Self.co] charged: UInt64,
        ref [Self.ho] have: Dict[Int, Bool],
        ref [Self.oo] out: List[Ref],
        max_visits: UInt64,
    ):
        self.v = Pointer(to=v)
        self.nodes = Pointer(to=nodes)
        self.steps = Pointer(to=steps)
        self.charged = Pointer(to=charged)
        self.have = Pointer(to=have)
        self.out = Pointer(to=out)
        self.visited = 0
        self.max_visits = max_visits

    @always_inline
    def visit(mut self, node: Ref) raises CheckFail -> Bool:
        self.visited += 1
        if self.visited > self.max_visits:
            raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
        var h = _ref_head(self.v[], self.nodes[], node)
        if h == self.v[].core().tvar:
            charge_steps(self.steps[], self.charged[], 1)
            return False
        var arity = (
            UInt64(self.nodes[][scratch_index(node)].arity)
            if is_scratch(node)
            else UInt64(self.v[].node_arity(UInt32(node)))
        )
        charge_steps(self.steps[], self.charged[], 1 + arity)
        if _unit_of_head(self.v[], h) != -1 and Int(node) not in self.have[]:
            self.have[][Int(node)] = True
            self.out[].append(node)
        return True


def body_items(v: DagCheckView, mut s: Scratch, sig: UInt32, body: Ref, mut out: List[Ref]) raises CheckFail:
    """A closed body's items (Definition Y-4): its instances of units' constants and of overloaded constants, and the
    types headed by a type definition in its binder types and its constants' instantiated types.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        body: A closed, well-typed term.
        out: Receives the items, without repeated nodes.

    Raises:
        CheckFail: `UNSUPPORTED` for a `let`, a class or foreign head; `MISMATCH` for a local; `LIMIT`. A literal
            contributes its kind's carrier and the instances its kind (and a polynomial kind's base) binds.
    """
    var seen = Dict[Int, Bool]()
    var have = Dict[Int, Bool]()
    var terms = List[Ref]()
    var types = List[Ref]()
    terms.append(body)
    while len(terms) > 0:
        s.charge(1)
        var t = terms.pop()
        if Int(t) in seen:
            continue
        seen[Int(t)] = True
        var h = t_head(v, s, t)
        var cls = v.head_class(h)
        if cls == K_BOUND:
            continue
        if cls == K_LAMBDA:
            types.append(t_child(v, s, t, 0))
            terms.append(t_child(v, s, t, 1))
        elif cls == K_APPLY:
            for i in range(t_arity(v, s, t)):
                terms.append(t_child(v, s, t, i))
        elif cls == K_CONSTANT:
            var n = type_arity(v, s, h)
            var at = len(s.refs)
            for i in range(t_arity(v, s, t)):
                if i < n:
                    types.append(t_child(v, s, t, i))
                    s.refs.append(t_child(v, s, t, i))
                else:
                    terms.append(t_child(v, s, t, i))
            var instance = make_node(v, s, h, 0, 0, at)
            var d = v.head_decl(h)
            if d == NONE:
                raise fail(RefusalKind.UNSUPPORTED, DETAIL_DECL_FORM)
            types.append(constant_type(v, s, d, instance))
            if _unit_of_head(v, h) != -1 and Int(instance) not in have:
                have[Int(instance)] = True
                out.append(instance)
        elif cls == K_LITERAL:
            # A literal of kind k means what the instances k binds make of 0 and 1 (Theorem C-11), and canonical
            # construction folds an explicit sum of them into a literal: it counts as an occurrence of each instance
            # k binds, and of each its base kind binds (Definition Y-4); its carrier is the type of the subterm.
            var kind = v.head_decl(h)
            if kind == NONE or v.decl_kind(kind) != DECL_LITERAL_KIND:
                raise fail(RefusalKind.UNSUPPORTED, DETAIL_DECL_FORM)
            var layout = KindLayout(v, kind)
            types.append(layout.carrier)
            var kinds: List[UInt32] = [kind]
            if layout.base != NONE:
                kinds.append(layout.base)
            for kd in kinds:
                var bound = KindLayout(v, kd)
                s.charge(UInt64(OP_COUNT))
                for op in range(OP_COUNT):
                    if bound.bindings[op] != NO_REF:
                        terms.append(bound.bindings[op])
        elif cls == K_LOCAL:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        else:
            raise fail(RefusalKind.UNSUPPORTED, DETAIL_DECL_FORM)
    s.graph_visit_scratch.clear()
    var max_visits = s.graph_visit_budget(extra_per_visit=8)
    var graph = _RefGraphView(v, s.nodes, s.ops)
    var visitor = _BodyTypesVisitor(v, s.nodes, s.steps, s.charged, have, out, max_visits)
    try:
        for root in types:
            charge_steps(visitor.steps[], visitor.charged[], 1)
            dag_visit_memoized(graph, root, visitor, s.graph_visit_scratch, keep_memo=True)
        s.room()
    finally:
        s.graph_visit_scratch.clear()


# ------------------------------------------------------------------ matching and unification


def same(v: DagCheckView, mut s: Scratch, a: Ref, b: Ref) raises CheckFail -> Bool:
    """Structural equality of two nodes, view or scratch.

    Args:
        v: The view.
        s: The scratch.
        a: A node.
        b: A node.

    Returns:
        Whether they have the same head, payload and children, recursively.

    Raises:
        CheckFail: `LIMIT` or `CAPACITY`.
    """
    var reserved = s.temporary_bytes
    try:
        var seen = Dict[Tuple[Ref, Ref], Bool]()
        s.reserve_temporary(32)
        var work = List[Tuple[Ref, Ref]]()
        work.append((a, b))
        while len(work) > 0:
            s.charge(1)
            var p = work.pop()
            if p[0] == p[1] or p in seen:
                continue
            if t_head(v, s, p[0]) != t_head(v, s, p[1]) or t_arity(v, s, p[0]) != t_arity(v, s, p[1]):
                return False
            if t_payload(v, s, p[0]) != t_payload(v, s, p[1]):
                return False
            s.reserve_temporary(64)
            seen[p] = True
            for i in range(t_arity(v, s, p[0])):
                s.charge(1)
                s.reserve_temporary(32)
                work.append((t_child(v, s, p[0], i), t_child(v, s, p[1], i)))
        return True
    finally:
        s.temporary_bytes = reserved


def match_item(v: DagCheckView, mut s: Scratch, pattern: Ref, target: Ref, mut keys: List[Ref], mut values: List[Ref]) raises CheckFail -> Bool:
    """Whether `target` is an instance of `pattern` (same head; children matched), and the substitution.

    Args:
        v: The view.
        s: The scratch.
        pattern: An item.
        target: An item.
        keys: Receives the pattern's type variables bound.
        values: Receives their images, structurally consistent.

    Returns:
        Whether it matches; `keys` and `values` are then the substitution.

    Raises:
        CheckFail: `LIMIT` or `CAPACITY`.
    """
    var reserved = s.temporary_bytes
    try:
        # Bindings only grow; decomposing a pair once leaves all its obligations on the worklist.
        var seen = Dict[Tuple[Ref, Ref], Bool]()
        var slots = Dict[Ref, Int]()
        for i in range(len(keys)):
            s.charge(1)
            s.reserve_temporary(48)
            slots[keys[i]] = i
        s.reserve_temporary(32)
        var tvar = v.core().tvar
        var work = List[Tuple[Ref, Ref]]()
        work.append((pattern, target))
        while len(work) > 0:
            s.charge(1)
            var p = work.pop()
            if p in seen:
                continue
            s.reserve_temporary(64)
            seen[p] = True
            if t_head(v, s, p[0]) == tvar:
                var found = slots.get(p[0], -1)
                if found < 0:
                    s.reserve_temporary(80)
                    slots[p[0]] = len(keys)
                    keys.append(p[0])
                    values.append(p[1])
                elif not same(v, s, values[found], p[1]):
                    return False
                continue
            if t_head(v, s, p[0]) != t_head(v, s, p[1]) or t_arity(v, s, p[0]) != t_arity(v, s, p[1]):
                return False
            for i in range(t_arity(v, s, p[0])):
                s.charge(1)
                s.reserve_temporary(32)
                work.append((t_child(v, s, p[0], i), t_child(v, s, p[1], i)))
        return True
    finally:
        s.temporary_bytes = reserved


def instance_of(v: DagCheckView, mut s: Scratch, target: Ref, pattern: Ref) raises CheckFail -> Bool:
    """Whether `target` is an instance of `pattern`.

    Args:
        v: The view.
        s: The scratch.
        target: An item.
        pattern: An item.

    Returns:
        The answer.

    Raises:
        CheckFail: `LIMIT` or `CAPACITY`.
    """
    var keys = List[Ref]()
    var values = List[Ref]()
    return match_item(v, s, pattern, target, keys, values)


@always_inline
def _key(side: Int, node: Ref) -> Int:
    return Int(node) ^ (side << 62)


def _resolve(mut bound: Dict[Int, Tuple[Int, Ref]], side: Int, node: Ref, v: DagCheckView, mut s: Scratch,
             tvar: UInt32) raises CheckFail -> Tuple[Int, Ref]:
    var x = (side, node)
    while t_head(v, s, x[1]) == tvar:
        var next = bound.get(_key(x[0], x[1]))
        if not next:
            break
        s.charge(1)
        x = next.value()
    # Compress aliases only; bindings still denote the same renamed-apart type.
    var current = (side, node)
    while current != x:
        s.charge(1)
        var key = _key(current[0], current[1])
        var next = bound.get(key).value()
        bound[key] = x
        current = next
    return x


def _occurs(mut bound: Dict[Int, Tuple[Int, Ref]], side: Int, node: Ref, in_side: Int, in_node: Ref, v: DagCheckView,
            mut s: Scratch, tvar: UInt32) raises CheckFail -> Bool:
    var reserved = s.temporary_bytes
    try:
        # The substitution is fixed for this query; no negative answer survives a new binding.
        var seen = Dict[Tuple[Int, Ref], Bool]()
        s.reserve_temporary(32)
        var work = List[Tuple[Int, Ref]]()
        work.append((in_side, in_node))
        while len(work) > 0:
            s.charge(1)
            var p = work.pop()
            var x = _resolve(bound, p[0], p[1], v, s, tvar)
            if x in seen:
                continue
            s.reserve_temporary(64)
            seen[x] = True
            if t_head(v, s, x[1]) == tvar:
                if x[0] == side and x[1] == node:
                    return True
                continue
            for i in range(t_arity(v, s, x[1])):
                s.charge(1)
                s.reserve_temporary(32)
                work.append((x[0], t_child(v, s, x[1], i)))
        return False
    finally:
        s.temporary_bytes = reserved


def unifiable(v: DagCheckView, mut s: Scratch, a: Ref, b: Ref) raises CheckFail -> Bool:
    """Whether two items have a common instance once their type variables are renamed apart, sorts ignored.

    First-order unification with an occurs check; a type variable is a leaf, keyed by its side and node.

    Args:
        v: The view.
        s: The scratch.
        a: An item.
        b: An item.

    Returns:
        The answer.

    Raises:
        CheckFail: `LIMIT` or `CAPACITY`.
    """
    var reserved = s.temporary_bytes
    try:
        var seen = Dict[Tuple[Int, Ref, Int, Ref], Bool]()
        s.reserve_temporary(64)
        var tvar = v.core().tvar
        var bound = Dict[Int, Tuple[Int, Ref]]()
        var work = List[Tuple[Int, Ref, Int, Ref]]()
        work.append((0, a, 1, b))
        while len(work) > 0:
            s.charge(1)
            var p = work.pop()
            var x = _resolve(bound, p[0], p[1], v, s, tvar)
            var y = _resolve(bound, p[2], p[3], v, s, tvar)
            var xv = t_head(v, s, x[1]) == tvar
            var yv = t_head(v, s, y[1]) == tvar
            if xv and yv and x[0] == y[0] and x[1] == y[1]:
                continue
            if xv:
                if _occurs(bound, x[0], x[1], y[0], y[1], v, s, tvar):
                    return False
                s.reserve_temporary(64)
                bound[_key(x[0], x[1])] = (y[0], y[1])
            elif yv:
                if _occurs(bound, y[0], y[1], x[0], x[1], v, s, tvar):
                    return False
                s.reserve_temporary(64)
                bound[_key(y[0], y[1])] = (x[0], x[1])
            else:
                # Only structural obligations are memoized, after resolving both renamed-apart sides.
                var pair = (x[0], x[1], y[0], y[1])
                if pair in seen:
                    continue
                s.reserve_temporary(96)
                seen[pair] = True
                if t_head(v, s, x[1]) != t_head(v, s, y[1]) or t_arity(v, s, x[1]) != t_arity(v, s, y[1]):
                    return False
                for i in range(t_arity(v, s, x[1])):
                    s.charge(1)
                    s.reserve_temporary(64)
                    work.append((x[0], t_child(v, s, x[1], i), y[0], t_child(v, s, y[1], i)))
        return True
    finally:
        s.temporary_bytes = reserved


def instantiate_item(v: DagCheckView, mut s: Scratch, item: Ref, keys: List[Ref], values: List[Ref]) raises CheckFail -> Ref:
    """An item under a type substitution.

    Args:
        v: The view.
        s: The scratch.
        item: The item.
        keys: Type variables.
        values: Their images.

    Returns:
        The image.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`.
    """
    if len(keys) == 0:
        return item
    var start = len(s.words)
    for i in range(len(keys)):
        s.words.append(UInt64(keys[i]))
        s.words.append(UInt64(values[i]))
    var job = new_map_job(s, J_TYPES, start, len(keys), 0)
    var image = subst_type(v, s, job, item)
    s.words.shrink(start)
    return image


# ------------------------------------------------------------------ the theory's units


def scan(v: DagCheckView, mut s: Scratch, theory: UInt64, mut st: Defining) raises CheckFail:
    """Record the units and instance definitions of a theory's segments up to their counts, once per pass.

    Args:
        v: The view.
        s: The scratch.
        theory: A theory.
        st: The pass's state.

    Raises:
        CheckFail: What the view raises; `LIMIT`.
    """
    for i in range(th_count(v, s, theory)):
        var e = th_entry(v, s, theory, i)
        var seg = UInt32(e >> 32)
        var count = Int(e & 0xFFFF_FFFF)
        var at = st.unit_scanned.get(Int(seg)).value() if Int(seg) in st.unit_scanned else 0
        while at < count:
            at += 1
            s.charge(1)
            var d = v.decl_at(seg, UInt32(at))
            for u in range(unit_count(v, d)):
                st.units.append(unit_key(d, unit_part(v, d, u)))
            if v.decl_kind(d) == DECL_INSTANCE_DEFINITION and v.decl_segment(d) != _core_segment(v):
                var key = Int(v.decl_operand(d, 0))
                var known = st.instances.get(key)
                var list = known.value().copy() if known else List[UInt32]()
                list.append(d)
                st.instances[key] = list^
        st.unit_scanned[Int(seg)] = at
        st.instance_scanned[Int(seg)] = at


def _visible(v: DagCheckView, mut s: Scratch, theory: UInt64, d: UInt32) raises CheckFail -> Bool:
    return th_includes(v, s, theory, th_after(v, s, d))


def _freeze(v: DagCheckView, mut s: Scratch, items: List[Ref]) raises CheckFail -> List[UInt64]:
    # Pass-local encoding: [0, view ref], [1, head, payload, arity] then children, [2, scratch preorder id].
    # Shared scratch nodes are emitted once. Spooled payloads remain UNSUPPORTED; this is no wire format.
    var reserved = s.temporary_bytes
    try:
        var seen = Dict[Ref, Int]()
        s.reserve_temporary(16)
        var out = List[UInt64]()
        out.append(UInt64(len(items)))
        var work = List[Ref]()
        for item in items:
            s.charge(1)
            s.reserve_temporary(16)
            work.append(item)
            while len(work) > 0:
                s.charge(1)
                var r = work.pop()
                if not is_scratch(r):
                    s.reserve_temporary(32)
                    out.append(0)
                    out.append(UInt64(r))
                    continue
                var known = seen.get(r)
                if known:
                    s.reserve_temporary(32)
                    out.append(2)
                    out.append(UInt64(known.value()))
                    continue
                if t_spooled(s, r) != 0:
                    raise fail(RefusalKind.UNSUPPORTED, DETAIL_DECL_FORM)
                s.reserve_temporary(112)
                seen[r] = len(seen)
                var n = t_arity(v, s, r)
                out.append(1)
                out.append(UInt64(t_head(v, s, r)))
                out.append(t_payload(v, s, r))
                out.append(UInt64(n))
                var i = n - 1
                while i >= 0:
                    s.charge(1)
                    s.reserve_temporary(16)
                    work.append(t_child(v, s, r, i))
                    i -= 1
        return out^
    finally:
        s.temporary_bytes = reserved


def _thaw(v: DagCheckView, mut s: Scratch, code: List[UInt64]) raises CheckFail -> List[Ref]:
    # The frozen items, rebuilt in this row's scratch (or found in the view).
    var reserved = s.temporary_bytes
    try:
        var shared = List[Ref]()
        var out = List[Ref]()
        if len(code) == 0 or code[0] > UInt64(Int.MAX):
            raise fail(RefusalKind.DECLARATION, DETAIL_DECL_FORM)
        var count = Int(code[0])
        var pos = 1
        var vals = List[Ref]()
        var frames = List[Tuple[UInt32, UInt64, Int, Int, Int]]()
        for _ in range(count):
            s.charge(1)
            s.reserve_temporary(16)
            while True:
                s.charge(1)
                s.reserve_temporary(16)
                if len(code) - pos < 2:
                    raise fail(RefusalKind.DECLARATION, DETAIL_DECL_FORM)
                var tag = code[pos]
                if tag == 0:
                    if code[pos + 1] >= UInt64(v.view.count[T_NODE]()):
                        raise fail(RefusalKind.DECLARATION, DETAIL_DECL_FORM)
                    vals.append(Ref(code[pos + 1]))
                    pos += 2
                elif tag == 2:
                    if code[pos + 1] >= UInt64(len(shared)):
                        raise fail(RefusalKind.DECLARATION, DETAIL_DECL_FORM)
                    var back = shared[Int(code[pos + 1])]
                    if back == NO_REF:
                        raise fail(RefusalKind.DECLARATION, DETAIL_DECL_FORM)
                    vals.append(back)
                    pos += 2
                else:
                    if tag != 1 or len(code) - pos < 4:
                        raise fail(RefusalKind.DECLARATION, DETAIL_DECL_FORM)
                    if code[pos + 1] > UInt64(UInt32.MAX) or code[pos + 3] > UInt64(UInt32.MAX):
                        raise fail(RefusalKind.DECLARATION, DETAIL_DECL_FORM)
                    s.reserve_temporary(16)
                    var id = len(shared)
                    shared.append(NO_REF)
                    var head = UInt32(code[pos + 1])
                    var payload = code[pos + 2]
                    var n = Int(code[pos + 3])
                    pos += 4
                    if n > 0:
                        s.reserve_temporary(80)
                        frames.append((head, payload, n, len(vals), id))
                        continue
                    var at = len(s.refs)
                    var rebuilt = make_node(v, s, head, payload, 0, at)
                    shared[id] = rebuilt
                    vals.append(rebuilt)
                while len(frames) > 0 and len(vals) - frames[len(frames) - 1][3] == frames[len(frames) - 1][2]:
                    s.charge(1)
                    var f = frames.pop()
                    var at = len(s.refs)
                    for i in range(f[3], len(vals)):
                        s.charge(1)
                        s.room(8)
                        s.refs.append(vals[i])
                    vals.shrink(f[3])
                    var rebuilt = make_node(v, s, f[0], f[1], 0, at)
                    shared[f[4]] = rebuilt
                    vals.append(rebuilt)
                if len(frames) == 0:
                    break
            out.append(vals.pop())
        if pos != len(code):
            raise fail(RefusalKind.DECLARATION, DETAIL_DECL_FORM)
        return out^
    finally:
        s.temporary_bytes = reserved


def _cached(v: DagCheckView, mut s: Scratch, unit: Int, st: Defining) raises CheckFail -> Optional[List[Ref]]:
    # A unit's cached end set, rebuilt; None when it is not cached.
    var code = st.ends.get(unit)
    if not code:
        return None
    return _thaw(v, s, code.value())


struct _Check(Movable):
    var theory: UInt64
    """`T`."""
    var own: Int
    """`p*`'s unit, not in `T`."""
    var lhs: Ref
    """`p*`'s left-hand item."""
    var items: List[Ref]
    """`p*`'s body items."""
    var constant: UInt32
    """For an instance definition, its constant; `NONE`."""
    var starts: Dict[Int, Bool]
    """The old starts."""

    def __init__(out self, theory: UInt64, own: Int, lhs: Ref, var items: List[Ref], constant: UInt32):
        self.theory = theory
        self.own = own
        self.lhs = lhs
        self.items = items^
        self.constant = constant
        self.starts = Dict[Int, Bool]()


def _step(v: DagCheckView, mut s: Scratch, sig: UInt32, ck: _Check, mut st: Defining, x: Ref, mut keys: List[Ref],
          mut values: List[Ref]) raises CheckFail -> Int:
    # The unit an item is an instance of in T (or p*), with the matching substitution; _FINAL for an overloaded
    # constant's instance of no instance definition; _INERT for an item of no unit.
    var h = t_head(v, s, x)
    var u = _unit_of_head(v, h)
    if u == -1:
        return _INERT
    if u == -4:
        var c = v.head_decl(h)
        if ck.constant == c and match_item(v, s, ck.lhs, x, keys, values):
            return _NEW
        keys.clear()
        values.clear()
        var found = st.instances.get(Int(c))
        if found:
            for i in found.value():
                if unit_key(i, 0) == ck.own or not _visible(v, s, ck.theory, i):
                    continue
                var lb = unit_lhs_body(v, s, sig, unit_key(i, 0))
                if match_item(v, s, lb[0], x, keys, values):
                    return unit_key(i, 0)
                keys.clear()
                values.clear()
        return _FINAL
    if u == ck.own:
        if ck.lhs == NO_REF or not match_item(v, s, ck.lhs, x, keys, values):
            raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)
        return _NEW
    var lb = unit_lhs_body(v, s, sig, u)
    if not match_item(v, s, lb[0], x, keys, values):
        raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)
    return u


def _composable(v: DagCheckView, mut s: Scratch, sig: UInt32, ck: _Check, mut st: Defining, x: Ref) raises CheckFail:
    # A final item, of an overloaded constant: every left-hand item of its head (the visible instance definitions,
    # and p*) is an instance of it or has no common instance with it (Definition Y-5a).
    var c = v.head_decl(t_head(v, s, x))
    if ck.constant == c and not instance_of(v, s, ck.lhs, x) and unifiable(v, s, x, ck.lhs):
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
    var found = st.instances.get(Int(c))
    if found:
        for i in found.value():
            if unit_key(i, 0) == ck.own or not _visible(v, s, ck.theory, i):
                continue
            var p = unit_lhs_body(v, s, sig, unit_key(i, 0))[0]
            if not instance_of(v, s, p, x) and unifiable(v, s, x, p):
                raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)


def _first(mut seen: Dict[Int, List[Int]], start: Int, item: Ref) -> Bool:
    # Record the pair (start, item); whether it is new. A node is a full 64-bit key: no pair is lost to a collision.
    var key = Int(item)
    var known = seen.get(key)
    var starts = known.value().copy() if known else List[Int]()
    if start in starts:
        return False
    starts.append(start)
    seen[key] = starts^
    return True


def _reduce(v: DagCheckView, mut s: Scratch, sig: UInt32, ck: _Check, mut st: Defining, check: Bool) raises CheckFail -> List[Ref]:
    # Kunčar's reduction from p* and the old starts. With `check`, a pair whose item is an instance of its start's
    # left-hand item is a cycle, and each final item must be composable; p*'s final items are returned.
    var pairs = List[Tuple[Int, Ref]]()
    var seen = Dict[Int, List[Int]]()
    for x in ck.items:
        if _first(seen, _NEW, x):
            pairs.append((_NEW, x))
    for start in ck.starts.keys():
        var start_ends = _cached(v, s, start, st)
        if not start_ends:
            raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)
        for e in start_ends.value():
            s.charge(1)
            if _first(seen, start, e):
                pairs.append((start, e))
    var ends = List[Ref]()
    var have = Dict[Int, Bool]()
    var keys = List[Ref]()
    var values = List[Ref]()
    while len(pairs) > 0:
        if check:
            for pair in pairs:
                s.charge(1)
                var start_lhs = ck.lhs if pair[0] == _NEW else unit_lhs_body(v, s, sig, pair[0])[0]
                if start_lhs == NO_REF:
                    continue
                if t_head(v, s, start_lhs) == t_head(v, s, pair[1]) and instance_of(v, s, pair[1], start_lhs):
                    raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
        var next = List[Tuple[Int, Ref]]()
        for pair in pairs:
            s.charge(1)
            keys.clear()
            values.clear()
            var q = _step(v, s, sig, ck, st, pair[1], keys, values)
            if q == _INERT:
                continue
            if q == _FINAL:
                if check:
                    _composable(v, s, sig, ck, st, pair[1])
                if pair[0] == _NEW and Int(pair[1]) not in have:
                    have[Int(pair[1])] = True
                    ends.append(pair[1])
                continue
            var ys = List[Ref]()
            if q == _NEW:
                ys = ck.items.copy()
            elif q in ck.starts:
                body_items(v, s, sig, unit_lhs_body(v, s, sig, q)[1], ys)
            else:
                # Not a start: no path through q reaches an instance of a start, so its end set, when cached, stands
                # for its body; otherwise its body is expanded here (no nested reduction: no recursion).
                var cached = _cached(v, s, q, st)
                if cached:
                    ys = cached.value().copy()
                else:
                    body_items(v, s, sig, unit_lhs_body(v, s, sig, q)[1], ys)
            for y in ys:
                var z = instantiate_item(v, s, y, keys, values)
                if _first(seen, pair[0], z):
                    next.append((pair[0], z))
        pairs = next^
    return ends^


def ends_of(v: DagCheckView, mut s: Scratch, sig: UInt32, unit: Int, mut st: Defining) raises CheckFail -> List[Ref]:
    """A unit's end set in the theory just after its declaration: the final items of its paths, cached per pass.

    The unit was accepted when declared, so no cycle or composability check is repeated. The units its body's items
    step through are computed first, with an explicit stack; a unit first reached later is expanded inline by the
    reduction, which never computes another end set: no recursion.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        unit: The unit.
        st: The pass's state.

    Returns:
        The end set.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; what the view raises.
    """
    var cached = _cached(v, s, unit, st)
    if cached:
        return cached.value().copy()
    # Units are computed callee first: a unit waits until every unit its items reach has its end set.
    var stack = List[Int]()
    stack.append(unit)
    while len(stack) > 0:
        s.charge(1)
        var u = stack[len(stack) - 1]
        if u in st.ends:
            _ = stack.pop()
            continue
        var d = UInt32(u & 0xFFFF_FFFF)
        var theory = th_after(v, s, d)
        var lb = unit_lhs_body(v, s, sig, u)
        var items = List[Ref]()
        body_items(v, s, sig, lb[1], items)
        var pending = _pending(v, s, sig, theory, u, items, st)
        if pending >= 0:
            if pending in stack:
                raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)
            stack.append(pending)
            continue
        var ck = _Check(theory, u, lb[0], items^, NONE)
        var ends = _reduce(v, s, sig, ck, st, False)
        st.ends[u] = _freeze(v, s, ends)
        _ = stack.pop()
    var done = _cached(v, s, unit, st)
    if not done:
        raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)
    return done.value().copy()


def _pending(v: DagCheckView, mut s: Scratch, sig: UInt32, theory: UInt64, own: Int, items: List[Ref],
             mut st: Defining) raises CheckFail -> Int:
    # A unit the reduction of `own` would step through whose end set is not known yet; -1 when there is none. The
    # reduction walks items through end sets, which are final, so only the units the body's items and the
    # instance definitions their instances match reach are needed: these are found by the same steps.
    var ck = _Check(theory, own, Ref(0), List[Ref](), NONE)
    var keys = List[Ref]()
    var values = List[Ref]()
    for x in items:
        s.charge(1)
        keys.clear()
        values.clear()
        var q = _step(v, s, sig, ck, st, x, keys, values)
        if q >= 0 and q != own and q not in st.ends:
            return q
    return -1


def add_defining(v: DagCheckView, mut s: Scratch, sig: UInt32, theory: UInt64, unit: Int, mut st: Defining) raises CheckFail:
    """Check that `T`'s defining declarations stay well formed with one more unit (Lemma Y-3b), and cache its end set.

    `T` is `theory`, the declaration's parent; its units are well formed by induction. Orthogonality of an instance
    definition is checked by the caller.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        theory: `T`.
        unit: `p*`.
        st: The pass's state.

    Raises:
        CheckFail: `SIDE_CONDITION` for a cycle or a final item that overlaps a left-hand item (composability);
            `UNSUPPORTED` for a body with a `let`, a literal or a foreign head; `LIMIT`; `CAPACITY`.
    """
    scan(v, s, theory, st)
    var d = UInt32(unit & 0xFFFF_FFFF)
    var items = List[Ref]()
    body_items(v, s, sig, unit_body(v, s, sig, unit), items)
    var constant = NONE
    # p*'s left-hand item: an instance definition's is its overloaded constant's, an earlier head. Every other unit
    # declares its head, which the producer registers after the declaration's row, so the view may not hold it yet;
    # no item can be an instance of a head the body predates, so that unit needs none (NO_REF).
    var lhs = NO_REF
    if v.decl_kind(d) == DECL_INSTANCE_DEFINITION:
        constant = v.decl_operand(d, 0)
        lhs = unit_lhs_body(v, s, sig, unit)[0]
    var ck = _Check(theory, unit, lhs, items^, constant)
    if constant != NONE:
        # K2.7's second index: per overloaded constant, the units with an end of it; each unit is indexed once per
        # pass.
        while st.indexed < len(st.units):
            var u = st.units[st.indexed]
            st.indexed += 1
            for e in ends_of(v, s, sig, u, st):
                s.charge(1)
                var c = Int(v.head_decl(t_head(v, s, e)))
                var known = st.holders.get(c)
                var list = known.value().copy() if known else List[Int]()
                if u not in list:
                    list.append(u)
                st.holders[c] = list^
        # Old starts: the units of T with an end whose constant reaches p*'s, closed backward through instance
        # definitions (a superset of Lemma Y-3b's starts, which only adds work).
        var reach = Dict[Int, Bool]()
        reach[Int(constant)] = True
        var work: List[Int] = [Int(constant)]
        while len(work) > 0:
            var y = work.pop()
            var found = st.holders.get(y)
            if not found:
                continue
            for u in found.value():
                s.charge(1)
                if u == unit or u in ck.starts or not _visible(v, s, theory, UInt32(u & 0xFFFF_FFFF)):
                    continue
                ck.starts[u] = True
                var ud = UInt32(u & 0xFFFF_FFFF)
                if v.decl_kind(ud) == DECL_INSTANCE_DEFINITION and Int(v.decl_operand(ud, 0)) not in reach:
                    reach[Int(v.decl_operand(ud, 0))] = True
                    work.append(Int(v.decl_operand(ud, 0)))
    var ends = _reduce(v, s, sig, ck, st, True)
    st.ends[unit] = _freeze(v, s, ends)
