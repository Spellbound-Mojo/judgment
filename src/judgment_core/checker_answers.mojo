"""Sort answers in a theory: the class order with its evidence, membership, entailment and witnessing.

Trusted (KC1.6). Definitions Y-9, Y-10a, Y-12a and LC-13. The class
order of a theory adds to the superclass edges its visible class
relations; `class_below` finds a path breadth-first and records the
relations on it. On these rest:

- `has_sort`, membership by one descent through the type: a type
  variable carries its sort; `κ(τ̄)` has class `b` through the weakest
  arity of `κ` at a class below `b` (Definition Y-9's `dom(κ, b)`, unique
  up to equivalence in a coregular theory, chosen by the creation-order
  scan of the classes page), each argument having that arity's sort;
- `entails`, every class of the second sort above one of the first;
- `witnessed`, the least fixed point of Definition Y-12a over the sorts
  reachable by most general domains (Lemma Y-4a).

Each records, as tag-1 items on `s.set_words`, the instance declarations
and class relations it used (Definition Y-11; Y-10a); a caller discards
them on a negative answer. `member_decls`, `witness_decls` and
`entails_decls` are the per-type answers of Definition LC-13: a published
answer is read, charging its weight and recording its `DSET`'s items;
otherwise the answer is computed, charging the same units, and logged on
`s.answers` with them as its weight when its keys are rows and its items
already form a `DSET` row, so that a verdict can publish it. The
computation is deterministic, so the charges and the recorded set are the
same either way (Definition LC-18, KC1.10). Declarations are listed by
`CheckView.sort_declarations`, charged one unit per declaration listed.
"""
from std.collections import Dict
from .checker_base import (
    Answer, CheckFail, NONE, Ref, SortAnswer, K_TVAR, K_TYPE_CONSTRUCTOR, DEP_DECL, dep_item, is_scratch,
)
from termbank.dag import ANSWER_ENTAILS, ANSWER_MEMBER, ANSWER_WITNESS, DECL_CLASS_RELATION, DECL_INSTANCE
from .checker_view import CheckView
from .checker_scratch import Scratch
from .checker_terms import t_head, t_arity, t_child, t_class
from .checker_sets import dset_count, dset_item, th_count, th_entry
from .checker_sorts import _minimal_classes, atom_class, superclass_count



def in_theory[V: CheckView](v: V, mut s: Scratch, t: UInt64, x: UInt32) raises CheckFail -> Bool:
    """Decide whether a theory holds a declaration: it counts the declaration's segment up to its position.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        t: A theory reference.
        x: A declaration.

    Returns:
        Whether `x` is in `t`.

    Raises:
        CheckFail: `LIMIT`; `STORAGE`.
    """
    var seg = UInt64(v.decl_segment(x))
    var pos = UInt64(v.decl_position(x))
    var n = th_count(v, s, t)
    # Strict segment order (LC-R8); halve the remaining interval at each step.
    # Retain the vector-length charge, independently of the lookup path (KC1.10).
    s.charge(UInt64(n))
    var lo = 0
    var hi = n
    while lo < hi:
        var mid = lo + (hi - lo) // 2
        var e = th_entry(v, s, t, mid)
        if e >> 32 == seg:
            return (e & 0xFFFF_FFFF) >= pos
        if e >> 32 < seg:
            lo = mid + 1
        else:
            hi = mid
    return False


def class_below[V: CheckView](v: V, mut s: Scratch, t: UInt64, c: UInt32, d: UInt32, record: Bool) raises CheckFail -> Bool:
    """Decide `c ≤ d` in a theory: superclass edges and its class relations (Definitions Y-9, Y-10a).

    Breadth-first, superclasses before relations, each in declaration
    order; with `record`, the relations on the path found are appended to
    `s.set_words` as tag-1 items.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        t: The theory.
        c: A class.
        d: Another.
        record: Whether to record the path's relations.

    Returns:
        Whether `c ≤ d`.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    if c == d:
        return True
    # Triples on s.words: class, index of its parent triple, the relation of the edge (NONE for a superclass edge).
    var base = len(s.words)
    var reserved = s.temporary_bytes
    try:
        var visited = Dict[UInt32, Bool]()
        s.reserve_temporary(32)
        s.room(24)
        visited[c] = True
        s.words.append(UInt64(c))
        s.words.append(UInt64.MAX)
        s.words.append(UInt64(NONE))
        var next = base
        var found = -1
        var rels = List[UInt32]()
        while next < len(s.words) and found < 0:
            s.charge(1)
            var x = UInt32(s.words[next])
            var at = next
            next += 3
            var nsup = superclass_count(v, x)
            rels.clear()
            v.sort_declarations(DECL_CLASS_RELATION, x, rels)
            s.charge(UInt64(1 + len(rels)))
            for i in range(nsup + len(rels)):
                var y: UInt32
                var edge = NONE
                if i < nsup:
                    y = v.decl_operand(x, UInt32(2 + i))
                else:
                    edge = rels[i - nsup]
                    if not in_theory(v, s, t, edge):
                        continue
                    y = v.decl_operand(edge, 1)
                # Preserve the logical scan charge and first-discovery predecessor.
                s.charge(UInt64((len(s.words) - base) // 3))
                if y in visited:
                    continue
                s.reserve_temporary(32)
                s.room(24)
                visited[y] = True
                s.words.append(UInt64(y))
                s.words.append(UInt64(at))
                s.words.append(UInt64(edge))
                if y == d:
                    found = len(s.words) - 3
                    break
        if found >= 0 and record:
            var k = found
            while s.words[k + 1] != UInt64.MAX:
                if UInt32(s.words[k + 2]) != NONE:
                    s.room(8)
                    s.set_words.append(dep_item(DEP_DECL, UInt32(s.words[k + 2])))
                k = Int(s.words[k + 1])
        return found >= 0
    finally:
        s.words.shrink(base)
        s.temporary_bytes = reserved


def entails[V: CheckView](v: V, mut s: Scratch, t: UInt64, a: Ref, b: Ref, record: Bool) raises CheckFail -> Bool:
    """Decide that sort `a` entails sort `b` in a theory: every class of `b` lies above some class of `a` (Definition Y-9).

    The sorts are any nodes whose children are class atoms: sort nodes or sorted type variables.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        t: The theory.
        a: A sort.
        b: Another.
        record: Whether to record the relations used (kept only on a positive answer).

    Returns:
        Whether `a` entails `b`.

    Raises:
        CheckFail: `ILL_TYPED` for a malformed atom; `LIMIT`; `STORAGE`.
    """
    var mark = len(s.set_words)
    for i in range(t_arity(v, s, b)):
        var cb = atom_class(v, s, t_child(v, s, b, i))
        var ok = False
        for k in range(t_arity(v, s, a)):
            if class_below(v, s, t, atom_class(v, s, t_child(v, s, a, k)), cb, record):
                ok = True
                break
        if not ok:
            s.set_words.shrink(mark)
            return False
    return True


def _instance_class[V: CheckView](v: V, x: UInt32) raises CheckFail -> UInt32:
    return v.decl_operand(x, 2 + v.decl_operand(x, 1))


def _domain_entails[V: CheckView](v: V, mut s: Scratch, t: UInt64, i: UInt32, j: UInt32) raises CheckFail -> Bool:
    # Instance i's domain entails instance j's componentwise in t.
    for m in range(Int(v.decl_operand(i, 1))):
        if not entails(v, s, t, Ref(v.decl_operand(i, UInt32(2 + m))), Ref(v.decl_operand(j, UInt32(2 + m))), False):
            return False
    return True


def weakest_arity[V: CheckView](v: V, mut s: Scratch, t: UInt64, kappa: UInt32, b: UInt32) raises CheckFail -> UInt32:
    """Find the instance giving `dom(κ, b)` in a theory: the weakest arity of `κ` at a class below `b` (Definition Y-9).

    The creation-order scan of the classes page: the current candidate
    is replaced when it entails the next. In a hereditarily coregular
    theory the result's domain is the weakest, unique up to equivalence.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        t: The theory.
        kappa: A type constructor's declaration.
        b: A class.

    Returns:
        The instance, or `NONE` when `κ` has no arity at a class below `b`.

    Raises:
        CheckFail: `LIMIT`; `STORAGE`.
    """
    var all = List[UInt32]()
    v.sort_declarations(DECL_INSTANCE, kappa, all)
    s.charge(UInt64(1 + len(all)))
    var best = NONE
    for x in all:
        s.charge(1)
        if not in_theory(v, s, t, x) or not class_below(v, s, t, _instance_class(v, x), b, False):
            continue
        if best == NONE or _domain_entails(v, s, t, best, x):
            best = x
    return best


@fieldwise_init
struct _MemberFrame(ImplicitlyCopyable):
    var tau: Ref
    var sort: Ref
    var class_index: Int
    var argument: Int
    var kappa: UInt32
    var instance: UInt32
    var before: UInt64


def has_sort[V: CheckView](v: V, mut s: Scratch, t: UInt64, tau: Ref, sort: Ref) raises CheckFail -> Bool:
    """Decide `τ : S` by an iterative, memoized DAG descent (Definition Y-9).

    A type variable carries its sort; `κ(τ̄)` has each class `b` of `S`
    through `dom(κ, b)` (`weakest_arity`), whose instance and the class
    relations of its path to `b` are recorded, each argument having that
    arity's sort. In a coregular theory no other arity could succeed where
    the weakest fails. Frames follow children in order; the type DAG is
    acyclic and every frame step is charged. Completed `(type, sort)`
    pairs retain their weight, charged again on a hit without repeating
    their evidence. The memo is private to this invocation and theory.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        t: The theory.
        tau: A type.
        sort: A sort node or sorted type variable.

    Returns:
        Whether `τ : S`; the recorded items are kept only when it holds.

    Raises:
        CheckFail: `ILL_TYPED` for a malformed atom; `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    if t_arity(v, s, sort) == 0:
        return True
    var mark = len(s.set_words)
    var reserved = s.temporary_bytes
    var complete = False
    try:
        var memo = Dict[Tuple[Ref, Ref], UInt64]()
        s.reserve_temporary(64)
        var work: List[_MemberFrame] = [_MemberFrame(tau, sort, -1, -1, NONE, NONE, s.charged)]
        while len(work):
            var at = len(work) - 1
            var frame = work[at]
            s.charge(1)
            var n = t_arity(v, s, frame.sort)
            if frame.class_index == -1:
                var weight = memo.get((frame.tau, frame.sort))
                if weight:
                    # The entry step above is already part of this pair's weight.
                    s.charge(weight.value() - 1)
                    _ = work.pop()
                    s.temporary_bytes -= 64
                    continue
                if n == 0:
                    work[at].class_index = 0
                else:
                    var cls = t_class(v, s, frame.tau)
                    if cls == K_TVAR:
                        if not entails(v, s, t, frame.tau, frame.sort, True):
                            return False
                        work[at].class_index = n
                    else:
                        if cls != K_TYPE_CONSTRUCTOR:
                            return False
                        var kappa = v.head_decl(t_head(v, s, frame.tau))
                        if kappa == NONE:
                            return False
                        work[at].kappa = kappa
                        work[at].class_index = 0
                continue
            if frame.class_index == n:
                s.reserve_temporary(64)
                memo[(frame.tau, frame.sort)] = s.charged - frame.before
                _ = work.pop()
                s.temporary_bytes -= 64
                continue
            if frame.argument == -1:
                var b = atom_class(v, s, t_child(v, s, frame.sort, frame.class_index))
                var x = weakest_arity(v, s, t, frame.kappa, b)
                if x == NONE or Int(v.decl_operand(x, 1)) != t_arity(v, s, frame.tau):
                    return False
                s.room(8)
                s.set_words.append(dep_item(DEP_DECL, x))
                _ = class_below(v, s, t, _instance_class(v, x), b, True)
                work[at].instance = x
                work[at].argument = 0
            elif frame.argument < t_arity(v, s, frame.tau):
                var child = t_child(v, s, frame.tau, frame.argument)
                var domain = Ref(v.decl_operand(frame.instance, UInt32(2 + frame.argument)))
                work[at].argument += 1
                s.reserve_temporary(64)
                work.append(_MemberFrame(child, domain, -1, -1, NONE, NONE, s.charged))
            else:
                work[at].class_index += 1
                work[at].argument = -1
        complete = True
        return True
    finally:
        if not complete:
            s.set_words.shrink(mark)
        s.temporary_bytes = reserved


def _normalize[V: CheckView](v: V, mut s: Scratch, t: UInt64, mut classes: List[UInt32]) raises CheckFail:
    # The answer module uses numeric class order; constructors sort the resulting atoms structurally.
    var trivial = len(classes) <= 1
    _minimal_classes(v, s, classes)
    if trivial or len(classes) <= 1:
        return
    var width = len(classes)
    while width > 0:
        s.charge(UInt64(len(classes)))
        width >>= 1
    sort(classes)


def _mgd[V: CheckView](v: V, mut s: Scratch, t: UInt64, kappa: UInt32, sort: List[UInt32],
                       mut comps: List[List[UInt32]]) raises CheckFail -> Bool:
    # mgd(κ, S): the componentwise union of dom(κ, b) over b ∈ S, normalized; False when undefined.
    comps.clear()
    for b in sort:
        var x = weakest_arity(v, s, t, kappa, b)
        if x == NONE:
            return False
        var k = Int(v.decl_operand(x, 1))
        while len(comps) < k:
            comps.append(List[UInt32]())
        for m in range(k):
            var node = Ref(v.decl_operand(x, UInt32(2 + m)))
            for a in range(t_arity(v, s, node)):
                comps[m].append(atom_class(v, s, t_child(v, s, node, a)))
    for m in range(len(comps)):
        _normalize(v, s, t, comps[m])
    return True


struct _WitnessGraph(Movable):
    # Y-12a's reachable sorts and candidate constructor hyperedges.
    var sorts: List[List[UInt32]]
    var heads: Dict[UInt64, Int]
    var next: List[Int]
    var targets: List[Int]
    var constructors: List[Int]
    var components: List[List[Int]]
    var waiting: List[Int]
    var reverse: List[List[Int]]
    var rounds: List[Int]
    var heap: List[Int]

    def __init__(out self):
        self.sorts = List[List[UInt32]]()
        self.heads = Dict[UInt64, Int]()
        self.next = List[Int]()
        self.targets = List[Int]()
        self.constructors = List[Int]()
        self.components = List[List[Int]]()
        self.waiting = List[Int]()
        self.reverse = List[List[Int]]()
        self.rounds = List[Int]()
        self.heap = List[Int]()

    def intern(mut self, mut s: Scratch, classes: List[UInt32]) raises CheckFail -> Int:
        # Exact sequence comparison resolves hash collisions. Lookup charges ignore bucket layout (CG2).
        s.charge(UInt64(1 + len(classes)))
        var key: UInt64 = 14695981039346656037
        for c in classes:
            key = (key ^ UInt64(c)) * 1099511628211
        var i = self.heads.get(key, -1)
        while i >= 0:
            if self.sorts[i] == classes:
                return i
            i = self.next[i]
        s.reserve_temporary(UInt64(len(classes)) * 4 + 128)
        var id = len(self.sorts)
        self.next.append(self.heads.get(key, -1))
        self.heads[key] = id
        self.sorts.append(classes.copy())
        self.reverse.append(List[Int]())
        return id

    def add(mut self, mut s: Scratch, target: Int, constructor: Int, var components: List[Int]) raises CheckFail:
        # Repeated component sorts retain repeated reverse edges and matching counter increments.
        s.charge(UInt64(1 + len(components)))
        s.reserve_temporary(UInt64(len(components)) * 16 + 128)
        var id = len(self.targets)
        self.targets.append(target)
        self.constructors.append(constructor)
        self.waiting.append(len(components))
        self.rounds.append(0)
        for component in components:
            self.reverse[component].append(id)
        self.components.append(components^)
        if self.waiting[id] == 0:
            self._push(s, id, 0)

    def _precedes(self, a: Int, b: Int) -> Bool:
        if self.rounds[a] != self.rounds[b]:
            return self.rounds[a] < self.rounds[b]
        if self.targets[a] != self.targets[b]:
            return self.targets[a] < self.targets[b]
        return self.constructors[a] < self.constructors[b]

    def _push(mut self, mut s: Scratch, candidate: Int, round: Int) raises CheckFail:
        self.rounds[candidate] = round
        self.heap.append(candidate)
        var i = len(self.heap) - 1
        while i > 0:
            s.charge(1)
            var parent = (i - 1) // 2
            if not self._precedes(self.heap[i], self.heap[parent]):
                break
            self.heap.swap_elements(i, parent)
            i = parent

    def _pop(mut self, mut s: Scratch) raises CheckFail -> Int:
        var top = self.heap[0]
        var last = self.heap.pop()
        if len(self.heap) == 0:
            return top
        self.heap[0] = last
        var i = 0
        while 2 * i + 1 < len(self.heap):
            s.charge(1)
            var child = 2 * i + 1
            if child + 1 < len(self.heap) and self._precedes(self.heap[child + 1], self.heap[child]):
                child += 1
            if not self._precedes(self.heap[child], self.heap[i]):
                break
            self.heap.swap_elements(i, child)
            i = child
        return top

    def solve(mut self, mut s: Scratch) raises CheckFail -> List[Int]:
        # Preserve the ascending in-place scan's exact witness choice. A newly ready
        # target after the current sort runs this round; earlier targets run next round.
        s.charge(UInt64(len(self.sorts)))
        s.reserve_temporary(UInt64(len(self.sorts)) * 16)
        var choice = List[Int](length=len(self.sorts), fill=-1)
        while len(self.heap) > 0:
            s.charge(1)
            var candidate = self._pop(s)
            var target = self.targets[candidate]
            if choice[target] >= 0:
                continue
            choice[target] = candidate
            for j in range(len(self.reverse[target])):
                s.charge(1)
                var dependent = self.reverse[target][j]
                self.waiting[dependent] -= 1
                if self.waiting[dependent] == 0:
                    var round = self.rounds[candidate] + Int(self.targets[dependent] <= target)
                    self._push(s, dependent, round)
        return choice^


def witnessed[V: CheckView](v: V, mut s: Scratch, t: UInt64, sort: Ref) raises CheckFail -> Bool:
    """Decide whether a sort is witnessed in a theory, recording its witness's declarations (Definition Y-12a).

    The least fixed point of Lemma Y-4a over the sorts reachable from it
    by most general domains: a sort enters when some type constructor's
    most general domain at it has every component in. The witness is
    rebuilt from the constructor that admitted each sort, its arities and
    their paths' class relations recorded. An indexed dependency graph computes
    each most general domain once. A heap ordered by scan round, sort and
    constructor preserves the original ascending scan's witness selection.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        t: The theory.
        sort: A sort node or sorted type variable.

    Returns:
        Whether some ground type has the sort; the recorded items are kept only then.

    Raises:
        CheckFail: `ILL_TYPED` for a malformed atom; `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    var reserved = s.temporary_bytes
    try:
        var result = _witnessed(v, s, t, sort)
        s.temporary_bytes = reserved
        return result
    except e:
        s.temporary_bytes = reserved
        raise e


def _witnessed[V: CheckView](v: V, mut s: Scratch, t: UInt64, sort: Ref) raises CheckFail -> Bool:
    if t_arity(v, s, sort) == 0:
        return True
    var start = List[UInt32]()
    for i in range(t_arity(v, s, sort)):
        start.append(atom_class(v, s, t_child(v, s, sort, i)))
    _normalize(v, s, t, start)
    # The constructors with an arity in t.
    var all = List[UInt32]()
    v.sort_declarations(DECL_INSTANCE, NONE, all)
    s.charge(UInt64(1 + len(all)))
    var kappas = List[UInt32]()
    var seen_kappas = Dict[UInt32, Bool]()
    for x in all:
        s.charge(1)
        if in_theory(v, s, t, x):
            var kappa = v.decl_operand(x, 0)
            if kappa not in seen_kappas:
                s.reserve_temporary(48)
                seen_kappas[kappa] = True
                kappas.append(kappa)
    # Build every reachable candidate once, in the original discovery order.
    var graph = _WitnessGraph()
    _ = graph.intern(s, start)
    var comps = List[List[UInt32]]()
    var r = 0
    while r < len(graph.sorts):
        for k in range(len(kappas)):
            s.charge(1)
            if _mgd(v, s, t, kappas[k], graph.sorts[r], comps):
                var components = List[Int]()
                for comp in comps:
                    s.charge(1)
                    if len(comp) > 0:
                        components.append(graph.intern(s, comp))
                graph.add(s, r, k, components^)
        r += 1
    var choice = graph.solve(s)
    if choice[0] < 0:
        return False
    # The witness's declarations: each admitted sort's arities and their paths, depth first, each sort once.
    var done = List[Bool]()
    for _ in range(len(graph.sorts)):
        done.append(False)
    var work: List[Int] = [0]
    while len(work) > 0:
        var i = work.pop()
        if done[i]:
            continue
        done[i] = True
        var candidate = choice[i]
        var kappa = kappas[graph.constructors[candidate]]
        for b in graph.sorts[i]:
            var x = weakest_arity(v, s, t, kappa, b)
            s.set_words.append(dep_item(DEP_DECL, x))
            _ = class_below(v, s, t, _instance_class(v, x), b, True)
        for component in graph.components[candidate]:
            s.charge(1)
            work.append(component)
    return True


def _read[V: CheckView](v: V, mut s: Scratch, answer: SortAnswer) raises CheckFail -> Bool:
    # A published answer: its weight charged, its items recorded when it holds.
    s.charge(answer.weight)
    if answer.holds:
        var n = dset_count(v, s, UInt64(answer.value))
        for i in range(n):
            s.set_words.append(dset_item(v, s, UInt64(answer.value), i))
    return answer.holds


def _canonical(mut s: Scratch, mark: Int):
    # The recorded items `s.set_words[mark:]` sorted and without repeats, as a published answer's DSET gives them: the
    # caller's later work on them is then the same whichever way the answer was obtained (Definition LC-18).
    var n = len(s.set_words) - mark
    if n < 2:
        return
    s.wbuf.clear()
    for i in range(mark, len(s.set_words)):
        s.wbuf.append(s.set_words[i])
    sort(s.wbuf)
    s.set_words.shrink(mark)
    for i in range(len(s.wbuf)):
        if i == 0 or s.wbuf[i - 1] != s.wbuf[i]:
            s.set_words.append(s.wbuf[i])


def _log[V: CheckView](v: V, mut s: Scratch, kind: UInt8, a: UInt64, b: Ref, c: Ref, holds: Bool, mark: Int,
                       weight: UInt64) raises CheckFail:
    # A computed answer joins the answer log when its keys are rows and its items (none when it fails) form a DSET row.
    if is_scratch(a) or is_scratch(b) or is_scratch(c):
        return
    s.wbuf.clear()
    if holds:
        for i in range(mark, len(s.set_words)):
            s.wbuf.append(s.set_words[i])
    var value = v.lookup_dset(s.wbuf, s.below_dset)
    if value == NONE:
        # A producer interns it (`Constructor`), so that the check of the row it produces logs the answer.
        s.answer_sets.append(s.wbuf.copy())
        return
    s.answers.append(Answer(kind, UInt32(a), UInt32(b), UInt32(c), value, UInt8(1 if holds else 0), weight))


def member_decls[V: CheckView](v: V, mut s: Scratch, theory: UInt32, tau: Ref, sort: Ref) raises CheckFail -> Bool:
    """Decide `τ : S` in a theory, the per-type `MEMBER` answer (Definitions Y-9, LC-13).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        theory: The theory.
        tau: A type.
        sort: A sort node.

    Returns:
        Whether it holds; the declarations used are recorded on `s.set_words` then.

    Raises:
        CheckFail: As `has_sort`.
    """
    if t_arity(v, s, sort) == 0:
        return True
    if not is_scratch(tau) and not is_scratch(sort):
        var found = v.member(theory, UInt32(tau), UInt32(sort))
        if found:
            return _read(v, s, found.value())
    var before = s.charged
    var mark = len(s.set_words)
    var holds = has_sort(v, s, UInt64(theory), tau, sort)
    _canonical(s, mark)
    _log(v, s, ANSWER_MEMBER, UInt64(theory), tau, sort, holds, mark, s.charged - before)
    return holds


def witness_decls[V: CheckView](v: V, mut s: Scratch, theory: UInt64, sort: Ref) raises CheckFail -> Bool:
    """Decide whether a sort is witnessed in a theory, the per-type `WITNESS` answer (Definitions Y-12a, LC-13).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        theory: The theory, possibly a scratch vector.
        sort: A sort node.

    Returns:
        Whether it is; the witness's declarations are recorded on `s.set_words` then.

    Raises:
        CheckFail: As `witnessed`.
    """
    if not is_scratch(theory) and not is_scratch(sort):
        var found = v.witness(UInt32(theory), UInt32(sort))
        if found:
            return _read(v, s, found.value())
    var before = s.charged
    var mark = len(s.set_words)
    var holds = witnessed(v, s, theory, sort)
    _canonical(s, mark)
    _log(v, s, ANSWER_WITNESS, theory, sort, Ref(NONE), holds, mark, s.charged - before)
    return holds


def entails_decls[V: CheckView](v: V, mut s: Scratch, theory: UInt64, a: Ref, b: Ref) raises CheckFail -> Bool:
    """Decide sort entailment in a theory, the per-type `ENTAILS` answer (Definitions Y-9, Y-10a, LC-13).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        theory: The theory, possibly a scratch vector.
        a: A sort node.
        b: Another.

    Returns:
        Whether `a` entails `b`; the class relations used are recorded on `s.set_words` then.

    Raises:
        CheckFail: As `entails`.
    """
    if a == b:
        return True
    if not is_scratch(theory) and not is_scratch(a) and not is_scratch(b):
        var found = v.entails(UInt32(theory), UInt32(a), UInt32(b))
        if found:
            return _read(v, s, found.value())
    var before = s.charged
    var mark = len(s.set_words)
    var holds = entails(v, s, theory, a, b, True)
    _canonical(s, mark)
    _log(v, s, ANSWER_ENTAILS, theory, a, b, holds, mark, s.charged - before)
    return holds
