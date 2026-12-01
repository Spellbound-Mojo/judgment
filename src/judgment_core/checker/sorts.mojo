"""The theory pass's checks of instances and class relations (K2.8; Definitions Y-9, Y-10, Y-10a; Lemma Y-4c).

Trusted (KC1.6, KC1.11). The class order of a theory `T` (Definitions
Y-9, Y-10a): `c ≤ d` when `d` is reached from `c` by superclass edges
(fixed by the class declarations) and by the class-relation declarations
visible in `T`.

An instance `κ :: (S̄) c` (layout `D*T;DD`, Definition Y-10) and a class
relation `c ≤ d` (layout `DDD`, Definition Y-10a) are checked as K2.8
states: their type constructor and classes visible in the parent, one
normalized sort node per argument (`check_sort_atoms`), a witness visible
in the parent stating exactly `of_class_c(TYPE[κ(α1^S1, …, αk^Sk)])`, or
`of_class_c(TYPE[α]) → of_class_d(TYPE[α])` for one type variable `α` of
the empty sort; no second arity for the same `κ` and `c`; and an acyclic
class graph (`d ≤ c` does not hold in the parent).

Then hereditary coregularity: Lemma Y-4c's items, each decided in its
support `S(p, q) = H(i) ∪ H(j) ∪ ⋃ H(e)` (the classes page, "Restrictions
on rechecks"). An item is new only where its support is: a declaration's
check covers the items whose supports are inside the theory just after
it, so

- a new instance checks the items of its pairs, in the theory after it;
- a new relation checks the items with it on a path; a pair whose
  domains are comparable in `H(i) ∪ H(j)` passes at every support, as
  entailment persists under extension;
- a theory row that no single declaration's after-theory includes (a
  merge, Lemma Y-4f) checks acyclicity and every item not inside one of
  its own declarations' after-theories (`check_merge`).

Instances and relations are read from termbank's class summary
(`CheckView.sort_declarations`), one probe per lookup, in commit order.
"""
from std.collections import Dict
from std.sys import get_defined_string

from termbank.dag import (
    DECL_AXIOM, DECL_CLASS, DECL_CLASS_RELATION, DECL_INSTANCE, DECL_PROVEN, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION,
)

from ..checker_base import (
    CheckFail, DETAIL_DECL_FORM, DETAIL_VISIBLE, K_TVAR, NONE, Ref, RefusalKind, fail, is_scratch,
)
from ..checker_answers import in_theory
from ..checker_engine import make_spine, of_class_spine
from ..checker_facts import th_after, th_count, th_entry, th_includes, th_join
from ..checker_scratch import Scratch
from ..checker_sorts import atom_class, check_sort_atoms
from ..checker_terms import t_arity, t_child, t_class, t_head, t_payload
from .dag_view import DagCheckView

comptime _MAX_DEPTH = 4096
"""Path length bound: the class graph is acyclic, so this is only a guard."""


@fieldwise_init
struct _Edge(ImplicitlyCopyable, Movable):
    # A hypothetical class relation `sub ≤ sup` for the producer's advisory queries; `NONE` for none.
    var sub: UInt32
    var sup: UInt32


comptime _NO_EDGE = _Edge(NONE, NONE)
"""No hypothetical edge."""


@fieldwise_init
struct _Path(ImplicitlyCopyable, Movable):
    # A walk state from a class (`_path_set`): its target; its key as a run of `flat`; the relations of the first path
    # that reached it as a run of `rflat`; whether the relation a check must use is on that path.
    var target: UInt32
    var start: Int
    var count: Int
    var rstart: Int
    var rcount: Int
    var uses: Bool


def _op(v: DagCheckView, d: UInt32, i: Int) raises CheckFail -> UInt32:
    if i < 0 or i >= Int(v.decl_operand_count(d)):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(i))
    return v.decl_operand(d, UInt32(i))


def _instances(v: DagCheckView, mut s: Scratch, kappa: UInt32) raises CheckFail -> List[UInt32]:
    # κ's instances in commit order (all instances for NONE): one probe of termbank's class summary, charged one unit
    # and one per declaration.
    var out = List[UInt32]()
    v.sort_declarations(DECL_INSTANCE, kappa, out)
    s.charge(UInt64(1 + len(out)))
    return out^


def _relations(v: DagCheckView, mut s: Scratch, c: UInt32) raises CheckFail -> List[UInt32]:
    # The class relations from subclass c in commit order (all relations for NONE), charged as `_instances`.
    var out = List[UInt32]()
    v.sort_declarations(DECL_CLASS_RELATION, c, out)
    s.charge(UInt64(1 + len(out)))
    return out^


def _kappas(v: DagCheckView, mut s: Scratch) raises CheckFail -> List[UInt32]:
    # The type constructors with an instance, ascending.
    var out = List[UInt32]()
    for x in _instances(v, s, NONE):
        s.charge(UInt64(1 + len(out)))
        var k = _op(v, x, 0)
        if k not in out:
            out.append(k)
    sort(out)
    return out^


def _visible(v: DagCheckView, mut s: Scratch, parent: UInt64, x: UInt32, operand: Int) raises CheckFail:
    if not th_includes(v, s, parent, th_after(v, s, x)):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, UInt32(operand))


def _below(v: DagCheckView, mut s: Scratch, t: UInt64, c: UInt32, d: UInt32) raises CheckFail -> Bool:
    # c ≤ d in t: superclass edges and the relation declarations visible in t (Definitions Y-9, Y-10a).
    if c == d:
        return True
    var base = len(s.words)
    var reserved = s.temporary_bytes
    try:
        var visited = Dict[UInt32, Bool]()
        s.reserve_temporary(32)
        s.room(8)
        visited[c] = True
        s.words.append(UInt64(c))
        var next = base
        var found = False
        while next < len(s.words) and not found:
            s.charge(1)
            var x = UInt32(s.words[next])
            next += 1
            var nsup = Int(_op(v, x, 1))
            for i in range(nsup + 1):
                var targets = List[UInt32]()
                if i < nsup:
                    targets.append(_op(v, x, 2 + i))
                else:
                    for e in _relations(v, s, x):
                        if in_theory(v, s, t, e):
                            targets.append(_op(v, e, 1))
                for y in targets:
                    if y == d:
                        found = True
                    if y not in visited:
                        s.reserve_temporary(32)
                        s.room(8)
                        visited[y] = True
                        s.words.append(UInt64(y))
        return found
    finally:
        s.words.shrink(base)
        s.temporary_bytes = reserved


struct ClassCache(Movable):
    """One theory pass's class-order reads, kept for the pass: its view is one snapshot, so neither changes.

    `rels` holds each class's relation declarations as `sort_declarations`
    lists them (key `NONE` for all), read once. `below` holds the answers
    of `_below`, keyed `theory → (c, d)`, with the units the walk charged:
    a repeated question charges them again, so every decision and every
    charge is as without the cache. A row theory's answers are kept for
    the pass. A scratch theory's are kept only within one check
    (`begin_check`): truncation after a check reuses its reference, and a
    check's own scratch theories outlive every question it asks of them.
    """

    var rels: Dict[Int, List[UInt32]]
    """Each class's relation declarations as `sort_declarations` lists them (key `NONE` for all)."""
    var below: Dict[UInt64, Dict[UInt64, UInt64]]
    """`_below`'s answers for row theories, `theory → (c, d)`, with the units the walk charged."""
    var below_scratch: Dict[UInt64, Dict[UInt64, UInt64]]
    """`_below`'s answers for scratch theories, kept only within one check (`begin_check`)."""

    def __init__(out self):
        """An empty cache, for one theory pass over one view."""
        self.rels = Dict[Int, List[UInt32]]()
        self.below = Dict[UInt64, Dict[UInt64, UInt64]]()
        self.below_scratch = Dict[UInt64, Dict[UInt64, UInt64]]()

    def begin_check(mut self):
        """Forget the answers in scratch theories: a new check's scratch may reuse their references."""
        self.below_scratch = Dict[UInt64, Dict[UInt64, UInt64]]()


def _relations_c(v: DagCheckView, mut s: Scratch, c: UInt32, mut cache: ClassCache) raises CheckFail -> List[UInt32]:
    # `_relations`, read once per pass and charged as it charges on every call.
    var hit = cache.rels.get(Int(c))
    if hit:
        var out = hit.value().copy()
        s.charge(UInt64(1 + len(out)))
        return out^
    var out = _relations(v, s, c)
    cache.rels[Int(c)] = out.copy()
    return out^


def _below_c(v: DagCheckView, mut s: Scratch, t: UInt64, c: UInt32, d: UInt32, mut cache: ClassCache) raises CheckFail -> Bool:
    # `_below`, with the pass's relation lists and the cache's memo (a scratch theory's only within the check, after
    # `begin_check`): the same walk, the same order, the same charges; a remembered answer charges the units its walk
    # charged.
    if c == d:
        return True
    var key = (UInt64(c) << 32) | UInt64(d)
    var scratch = is_scratch(t)
    var at = cache.below_scratch.get(t) if scratch else cache.below.get(t)
    if at:
        var hit = at.value().get(key)
        if hit:
            s.charge(hit.value() >> 1)
            return hit.value() & 1 == 1
    var before = s.charged
    var base = len(s.words)
    var seen = Dict[Int, Bool]()
    s.words.append(UInt64(c))
    seen[Int(c)] = True
    var next = base
    var found = False
    while next < len(s.words) and not found:
        s.charge(1)
        var x = UInt32(s.words[next])
        next += 1
        var nsup = Int(_op(v, x, 1))
        for i in range(nsup + 1):
            var targets = List[UInt32]()
            if i < nsup:
                targets.append(_op(v, x, 2 + i))
            else:
                for e in _relations_c(v, s, x, cache):
                    if in_theory(v, s, t, e):
                        targets.append(_op(v, e, 1))
            for y in targets:
                if y == d:
                    found = True
                if Int(y) not in seen:
                    seen[Int(y)] = True
                    s.words.append(UInt64(y))
    s.words.shrink(base)
    var value = ((s.charged - before) << 1) | (UInt64(1) if found else UInt64(0))
    if scratch:
        var row = cache.below_scratch.pop(t, Dict[UInt64, UInt64]())
        row[key] = value
        cache.below_scratch[t] = row^
    else:
        var row = cache.below.pop(t, Dict[UInt64, UInt64]())
        row[key] = value
        cache.below[t] = row^
    return found


def _sort_entails(v: DagCheckView, mut s: Scratch, t: UInt64, a: Ref, b: Ref) raises CheckFail -> Bool:
    # Sort a entails sort b in t: every class of b lies above some class of a (Definition Y-9).
    for i in range(t_arity(v, s, b)):
        var cb = atom_class(v, s, t_child(v, s, b, i))
        var ok = False
        for k in range(t_arity(v, s, a)):
            if _below(v, s, t, atom_class(v, s, t_child(v, s, a, k)), cb):
                ok = True
                break
        if not ok:
            return False
    return True


def _dom_entails(v: DagCheckView, mut s: Scratch, t: UInt64, i: UInt32, j: UInt32) raises CheckFail -> Bool:
    # Instance i's domain entails instance j's componentwise in t: j's domain is weaker.
    var k = Int(_op(v, i, 1))
    for m in range(k):
        if not _sort_entails(v, s, t, Ref(_op(v, i, 2 + m)), Ref(_op(v, j, 2 + m))):
            return False
    return True


def _class_of(v: DagCheckView, i: UInt32) raises CheckFail -> UInt32:
    return _op(v, i, 2 + Int(_op(v, i, 1)))


struct _PathSet(Copyable, Movable):
    # The recorded walk states from one class, in first-reached order (`_path_set`).
    var flat: List[UInt64]
    var rflat: List[UInt32]
    var out: List[_Path]

    def __init__(out self):
        self.flat = List[UInt64]()
        self.rflat = List[UInt32]()
        self.out = List[_Path]()


def _sort_key(x: UInt64) -> UInt64:
    # The order of a key's entries: a support vector's, by segment.
    return x >> 32


def _key_join(mut s: Scratch, a: List[UInt64], a0: Int, an: Int, b: List[UInt64], b0: Int, bn: Int) raises CheckFail -> List[UInt64]:
    # The join of two keys, both sorted by segment: the support vectors' entrywise maximum (Lemma T-8).
    s.charge(UInt64(1 + an + bn))
    var out = List[UInt64](capacity=an + bn)
    var i = 0
    var j = 0
    while i < an or j < bn:
        if j >= bn:
            out.append(a[a0 + i])
            i += 1
        elif i >= an:
            out.append(b[b0 + j])
            j += 1
        else:
            var x = a[a0 + i]
            var y = b[b0 + j]
            var kx = _sort_key(x)
            var ky = _sort_key(y)
            if kx < ky:
                out.append(x)
                i += 1
            elif ky < kx:
                out.append(y)
                j += 1
            else:
                out.append(max(x, y))
                i += 1
                j += 1
    return out^


def _key_add_slice(v: DagCheckView, mut s: Scratch, key: List[UInt64], k0: Int, kn: Int, e: UInt32) raises CheckFail -> List[UInt64]:
    # The key one relation further: joined with H(e)'s vector, without copying the parent key.
    var other = List[UInt64]()
    var h = th_after(v, s, e)
    var n = th_count(v, s, h)
    s.charge(UInt64(n))
    for i in range(n):
        other.append(th_entry(v, s, h, i))
    return _key_join(s, key, k0, kn, other, 0, len(other))


def _key_le(mut s: Scratch, a: List[UInt64], a0: Int, an: Int, b: List[UInt64], b0: Int, bn: Int) raises CheckFail -> Bool:
    # a ⊆ b: every entry of a is matched in b by one of its segment with a count at least as large.
    s.charge(UInt64(1 + an + bn))
    var j = 0
    for i in range(an):
        var x = a[a0 + i]
        var kx = _sort_key(x)
        while j < bn and _sort_key(b[b0 + j]) < kx:
            j += 1
        if j >= bn or _sort_key(b[b0 + j]) != kx or b[b0 + j] < x:
            return False
    return True


def _with_slice(mut s: Scratch, rels: List[UInt32], r0: Int, rn: Int, e: UInt32) raises CheckFail -> List[UInt32]:
    # A path's relations with e appended; charged per element copied.
    s.charge(UInt64(rn + 1))
    var out = List[UInt32](capacity=rn + 1)
    for i in range(rn):
        out.append(rels[r0 + i])
    out.append(e)
    return out^


def _dominated_slice(mut s: Scratch, ps: _PathSet, by_class: Dict[Int, List[Int]], c: UInt32,
                     key: List[UInt64], k0: Int, kn: Int, uses: Bool) raises CheckFail -> Bool:
    # Whether a recorded state at c with the same `uses` has a key included in this one's.
    var at = by_class.get(Int(c))
    if not at:
        return False
    for k in at.value():
        var p = ps.out[k]
        s.charge(1)
        if p.uses == uses and _key_le(s, ps.flat, p.start, p.count, key, k0, kn):
            return True
    return False


struct _WalkFrame(Movable):
    var c: UInt32
    var path_idx: Int
    var own_key: List[UInt64]
    var own_rels: List[UInt32]
    var uses: Bool
    var depth: Int
    var entered: Bool
    var sup_idx: Int
    var nsup: Int
    var rel_loaded: Bool
    var rel_list: List[UInt32]
    var rel_idx: Int

    def __init__(
        out self,
        c: UInt32,
        path_idx: Int,
        var own_key: List[UInt64],
        var own_rels: List[UInt32],
        uses: Bool,
        depth: Int,
    ):
        self.c = c
        self.path_idx = path_idx
        self.own_key = own_key^
        self.own_rels = own_rels^
        self.uses = uses
        self.depth = depth
        self.entered = False
        self.sup_idx = 0
        self.nsup = 0
        self.rel_loaded = False
        self.rel_list = List[UInt32]()
        self.rel_idx = 0


def _walk(v: DagCheckView, mut s: Scratch, t: UInt64, c: UInt32, key: List[UInt64], rels: List[UInt32], uses: Bool,
          mut ps: _PathSet, mut by_class: Dict[Int, List[Int]], depth: Int, must_use: UInt32) raises CheckFail:
    # Depth first, in operand order then commit order, over states (class, key, uses); a state dominated by a recorded
    # one at its class is not recorded or expanded (`_path_set`). Explicit stack (G2); superclass edges share their
    # parent's recorded `ps.flat`/`ps.rflat` slice without copying.
    var stack = List[_WalkFrame]()
    stack.append(_WalkFrame(c, -1, key.copy(), rels.copy(), uses, depth))
    while len(stack) > 0:
        var top_idx = len(stack) - 1
        if not stack[top_idx].entered:
            s.charge(1)
            if stack[top_idx].depth > _MAX_DEPTH:
                raise fail(RefusalKind.LIMIT, DETAIL_DECL_FORM)
            var fc = stack[top_idx].c
            var fuses = stack[top_idx].uses
            var src_idx = stack[top_idx].path_idx
            var k = len(ps.out)
            if src_idx >= 0:
                var src = ps.out[src_idx]
                if _dominated_slice(s, ps, by_class, fc, ps.flat, src.start, src.count, fuses):
                    _ = stack.pop()
                    continue
                s.charge(UInt64(src.count + src.rcount))
                ps.out.append(_Path(fc, src.start, src.count, src.rstart, src.rcount, fuses))
            else:
                if _dominated_slice(s, ps, by_class, fc, stack[top_idx].own_key, 0, len(stack[top_idx].own_key), fuses):
                    _ = stack.pop()
                    continue
                var kn = len(stack[top_idx].own_key)
                var rn = len(stack[top_idx].own_rels)
                s.charge(UInt64(kn + rn))
                ps.out.append(_Path(fc, len(ps.flat), kn, len(ps.rflat), rn, fuses))
                ps.flat.extend(stack[top_idx].own_key[:])
                ps.rflat.extend(stack[top_idx].own_rels[:])
                stack[top_idx].own_key.clear()
                stack[top_idx].own_rels.clear()
            stack[top_idx].path_idx = k
            var at = by_class.pop(Int(fc), List[Int]())
            at.append(k)
            by_class[Int(fc)] = at^
            stack[top_idx].nsup = Int(_op(v, fc, 1))
            stack[top_idx].entered = True
        if stack[top_idx].sup_idx < stack[top_idx].nsup:
            var i = stack[top_idx].sup_idx
            stack[top_idx].sup_idx = i + 1
            var next_c = _op(v, stack[top_idx].c, 2 + i)
            var parent_path = stack[top_idx].path_idx
            var next_uses = stack[top_idx].uses
            var next_depth = stack[top_idx].depth + 1
            stack.append(_WalkFrame(next_c, parent_path, List[UInt64](), List[UInt32](), next_uses, next_depth))
            continue
        if not stack[top_idx].rel_loaded:
            stack[top_idx].rel_list = _relations(v, s, stack[top_idx].c)
            stack[top_idx].rel_loaded = True
        var pushed = False
        while stack[top_idx].rel_idx < len(stack[top_idx].rel_list):
            var e = stack[top_idx].rel_list[stack[top_idx].rel_idx]
            stack[top_idx].rel_idx += 1
            if in_theory(v, s, t, e):
                var p = ps.out[stack[top_idx].path_idx]
                var next_c = _op(v, e, 1)
                var next_key = _key_add_slice(v, s, ps.flat, p.start, p.count, e)
                var next_rels = _with_slice(s, ps.rflat, p.rstart, p.rcount, e)
                var next_uses = stack[top_idx].uses or e == must_use
                var next_depth = stack[top_idx].depth + 1
                stack.append(_WalkFrame(next_c, -1, next_key^, next_rels^, next_uses, next_depth))
                pushed = True
                break
        if not pushed:
            _ = stack.pop()


def _path_set(v: DagCheckView, mut s: Scratch, t: UInt64, c: UInt32, must_use: UInt32) raises CheckFail -> _PathSet:
    """The upward paths from `c` in `t` that Lemma Y-4c's items need, as walk states.

    **An item's outcome depends only on its target and its support.** The
    item of paths `p`, `q` to a target is decided in
    `S(p, q) = H(i) ∪ H(j) ∪ ⋃ H(e)` over the relation declarations `e` on
    them, a join of version vectors (entrywise maximum, Lemma T-8), so
    neither the order of the relations nor the superclass edges taken
    enter it. `must_use` asks whether a given relation is on `p` or `q`,
    and `skip_inside` asks whether `S(p, q)` lies inside `H(i)`, `H(j)` or
    `H(e)` for an `e` on them.

    **Holding is monotone in the support.** If an item holds in `S`, it
    holds in every `S' ⊇ S`. Comparability is decided by `≤`, which only
    gains edges, and the weaker instance it may use stays visible, below the
    target and entailed. So the item of a larger support needs no check
    once the item of a smaller one, at the same target, has held. A
    `skip_inside` item was checked at the declaration whose after-theory
    holds its support (Lemma Y-4f; the classes page), so it held there, and
    the same argument covers the items it dominates.

    So the walk's states are `(class, key, uses)`. `uses` is whether
    `must_use` is on the path, and the key is the join `⋃ H(e)` of the
    path's relations. A state whose key includes that of a recorded state
    at its class, with the same `uses`, is neither recorded nor expanded.
    Every state above it is included in one above the recorded state,
    because adding a relation adds the same `H(e)` to both and sets `uses`
    alike. So each target keeps a recorded state included in every one it
    would have reached.

    **Pruning holds across `skip_inside`.** A recorded state's item holds
    whether `_check_pair` checks it or skips it: a skipped item's support
    lies in `H(x)` for `x` among `i`, `j`, its relations or a merge's
    sides, and was checked there. So a pruned state's item holds by
    monotonicity, whether or not it would itself have been skipped; losing
    its skip costs time only. Nothing valid is refused: a recorded state
    is a pair of real paths, whose item Lemma Y-4c needs whatever else
    holds. `skip_inside` reads the recorded state's own relations
    (`rflat`). The classes page, Lemma Y-4g, has the argument.

    **The states are distinct vectors.** A hierarchy of `n` stacked
    diamonds, of superclass edges or of relations in one chain of
    declarations, gives at most one state per class and relation, not
    `2^n`. When the relations come from `k` segments, as in a merge of
    independently built branches, a key's entry for a segment is one of
    the values the `H(e)` give it, and no key is recorded twice at a
    class: at most `∏ₛ (1 + nₛ)` states, for `nₛ` such values in segment
    `s`, so `(n + 1)²` for two branches of `n` relations each.
    """
    var ps = _PathSet()
    var by_class = Dict[Int, List[Int]]()
    _walk(v, s, t, c, List[UInt64](), List[UInt32](), False, ps, by_class, 0, must_use)
    return ps^


struct _PathCache(Movable):
    # One check's path sets by class: its walks are all in one ambient theory, with one `must_use`.
    # Only the trusted checks use it; the advisory queries walk ancestors of their own (`_anc`).
    var sets: List[_PathSet]
    var index: Dict[Int, Int]
    var must_use: UInt32

    def __init__(out self, must_use: UInt32):
        self.sets = List[_PathSet]()
        self.index = Dict[Int, Int]()
        self.must_use = must_use


def _cached(v: DagCheckView, mut s: Scratch, ambient: UInt64, c: UInt32, mut cache: _PathCache) raises CheckFail -> Int:
    # The index of c's path set in the cache, walked on first use.
    var at = cache.index.get(Int(c))
    if at:
        return at.value()
    var k = len(cache.sets)
    cache.sets.append(_path_set(v, s, ambient, c, cache.must_use))
    cache.index[Int(c)] = k
    return k


struct _PairMemo(Movable):
    # One `_check_pair`'s memos. Its supports are `base ∪ ⋃ H(e)` with base fixed, so a support is named by the join
    # of its two paths' keys (`unions`, compared exactly), never by a scratch theory reference, which truncation
    # reuses.
    # Per union: `below` holds decided `c ≤ d` (key c << 32 | d), `done` the targets whose item is decided.
    # `rel_*` keep each class's relation declarations, which no support affects (only `in_theory` filters them).
    var unions: List[List[UInt64]]
    var union_heads: Dict[UInt64, Int]
    var union_next: List[Int]
    var below: List[Dict[UInt64, Bool]]
    var done: List[Dict[Int, Bool]]
    var rel_index: Dict[Int, Int]
    var rel_lists: List[List[UInt32]]
    var kinst: List[UInt32]
    var have_kinst: Bool

    def __init__(out self):
        self.unions = List[List[UInt64]]()
        self.union_heads = Dict[UInt64, Int]()
        self.union_next = List[Int]()
        self.below = List[Dict[UInt64, Bool]]()
        self.done = List[Dict[Int, Bool]]()
        self.rel_index = Dict[Int, Int]()
        self.rel_lists = List[List[UInt32]]()
        self.kinst = List[UInt32]()
        self.have_kinst = False


def _union_index(mut s: Scratch, mut memo: _PairMemo, r: List[UInt64]) raises CheckFail -> Int:
    # Fingerprints select buckets only; exact vectors establish identity (CG7).
    # Charge the key, independently of table layout or collisions (KC1.10).
    s.charge(UInt64(1 + len(r)))
    var h = UInt64(0xCBF2_9CE4_8422_2325)
    for word in r:
        h = (h ^ word) * 0x100_0000_01B3
    comptime if get_defined_string["TEST_VARIANT", ""]() == "weak_hash":
        h = 0
    var k = memo.union_heads.get(h, -1)
    while k >= 0:
        if len(memo.unions[k]) == len(r):
            var same = True
            for m in range(len(r)):
                if memo.unions[k][m] != r[m]:
                    same = False
                    break
            if same:
                return k
        k = memo.union_next[k]
    s.reserve_temporary(256 + UInt64(len(r)) * 8)
    k = len(memo.unions)
    memo.union_next.append(memo.union_heads.get(h, -1))
    memo.union_heads[h] = k
    memo.unions.append(r.copy())
    memo.below.append(Dict[UInt64, Bool]())
    memo.done.append(Dict[Int, Bool]())
    return k


def _rels_m(v: DagCheckView, mut s: Scratch, mut memo: _PairMemo, c: UInt32) raises CheckFail -> Int:
    # The index of c's relation declarations in the memo, read (and charged as `_relations`) on first use.
    var at = memo.rel_index.get(Int(c))
    if at:
        return at.value()
    memo.rel_lists.append(_relations(v, s, c))
    memo.rel_index[Int(c)] = len(memo.rel_lists) - 1
    return len(memo.rel_lists) - 1


def _below_m(v: DagCheckView, mut s: Scratch, t: UInt64, c: UInt32, d: UInt32, mut memo: _PairMemo, u: Int) raises CheckFail -> Bool:
    # `_below` in the support of union u, memoized per (u, c, d): the same walk, its answer kept.
    if c == d:
        return True
    var key = (UInt64(c) << 32) | UInt64(d)
    s.charge(1)
    var hit = memo.below[u].get(key)
    if hit:
        return hit.value()
    var base = len(s.words)
    var reserved = s.temporary_bytes
    try:
        var visited = Dict[UInt32, Bool]()
        s.reserve_temporary(32)
        s.room(8)
        visited[c] = True
        s.words.append(UInt64(c))
        var next = base
        var found = False
        while next < len(s.words) and not found:
            s.charge(1)
            var x = UInt32(s.words[next])
            next += 1
            var targets = List[UInt32]()
            for i in range(Int(_op(v, x, 1))):
                targets.append(_op(v, x, 2 + i))
            var ix = _rels_m(v, s, memo, x)
            s.charge(UInt64(len(memo.rel_lists[ix])))
            for k in range(len(memo.rel_lists[ix])):
                var e = memo.rel_lists[ix][k]
                if in_theory(v, s, t, e):
                    targets.append(_op(v, e, 1))
            for y in targets:
                if y == d:
                    found = True
                if y not in visited:
                    s.reserve_temporary(32)
                    s.room(8)
                    visited[y] = True
                    s.words.append(UInt64(y))
        memo.below[u][key] = found
        return found
    finally:
        s.words.shrink(base)
        s.temporary_bytes = reserved


def _dom_entails_m(v: DagCheckView, mut s: Scratch, t: UInt64, i: UInt32, j: UInt32, mut memo: _PairMemo, u: Int) raises CheckFail -> Bool:
    # `_dom_entails` with `_below_m`.
    var k = Int(_op(v, i, 1))
    for m in range(k):
        var a = Ref(_op(v, i, 2 + m))
        var b = Ref(_op(v, j, 2 + m))
        for x in range(t_arity(v, s, b)):
            var cb = atom_class(v, s, t_child(v, s, b, x))
            var ok = False
            for y in range(t_arity(v, s, a)):
                if _below_m(v, s, t, atom_class(v, s, t_child(v, s, a, y)), cb, memo, u):
                    ok = True
                    break
            if not ok:
                return False
    return True


def _item_holds_m(v: DagCheckView, mut s: Scratch, support: UInt64, i: UInt32, j: UInt32, target: UInt32, kappa: Int,
                  mut memo: _PairMemo, u: Int) raises CheckFail -> Bool:
    # Comparable in the support, or an instance of κ there for a class below the target, weaker than both; the
    # entailments and class tests are memoized per pair.
    if _dom_entails_m(v, s, support, i, j, memo, u) or _dom_entails_m(v, s, support, j, i, memo, u):
        return True
    if not memo.have_kinst:
        memo.kinst = _instances(v, s, UInt32(kappa))
        memo.have_kinst = True
    s.charge(UInt64(len(memo.kinst)))
    for k in range(len(memo.kinst)):
        var x = memo.kinst[k]
        s.charge(1)
        if (in_theory(v, s, support, x) and _below_m(v, s, support, _class_of(v, x), target, memo, u)
                and _dom_entails_m(v, s, support, i, x, memo, u) and _dom_entails_m(v, s, support, j, x, memo, u)):
            return True
    return False


struct _TargetPaths(Movable):
    # Stable linked buckets: prepending in reverse input order retains q's traversal order.
    var heads: Dict[UInt32, Int]
    var next: List[Int]

    def __init__(out self, mut s: Scratch, paths: List[_Path]) raises CheckFail:
        s.charge(UInt64(len(paths)))
        s.reserve_temporary(UInt64(len(paths)) * 8)
        self.heads = Dict[UInt32, Int]()
        self.next = List[Int](length=len(paths), fill=-1)
        for i in range(len(paths) - 1, -1, -1):
            s.charge(1)
            var target = paths[i].target
            var previous = self.heads.get(target, -1)
            if previous < 0:
                s.reserve_temporary(32)
            self.next[i] = previous
            self.heads[target] = i


def _check_pair(v: DagCheckView, mut s: Scratch, ambient: UInt64, i: UInt32, j: UInt32, hi: UInt64, hj: UInt64, must_use: UInt32, skip_inside: Bool, operand: Int, mut cache: _PathCache, sides: List[UInt64] = List[UInt64]()) raises CheckFail:
    """Lemma Y-4c's items for instances `i`, `j` of one constructor, their paths taken in `ambient`.

    `hi`, `hj` are `H(i)`, `H(j)`. With `must_use` a relation, only items
    with it on a path; with `skip_inside`, items whose support lies in the
    after-theory of one of its declarations, or in one of `sides`, are
    skipped. Each was checked there: `sides` are a merge's joined
    theories, each hereditarily coregular (Lemma Y-4g).
    Paths are the recorded states of `_path_set`, from `cache`, whose walks
    are all in `ambient`: an item depends only on its target and support,
    and holding is monotone in the support, so this decides what every pair
    of paths would.
    """
    var mark = s.mark()
    var base = th_join(v, s, hi, hj)
    # Comparable in the least support: comparable in every support (entailment persists under extension).
    if _dom_entails(v, s, base, i, j) or _dom_entails(v, s, base, j, i):
        s.truncate(mark)
        return
    var ki = _cached(v, s, ambient, _class_of(v, i), cache)
    var kj = _cached(v, s, ambient, _class_of(v, j), cache)
    ref flat_i = cache.sets[ki].flat
    ref flat_j = cache.sets[kj].flat
    ref rels_i = cache.sets[ki].rflat
    ref rels_j = cache.sets[kj].rflat
    var kappa = Int(_op(v, i, 0))
    var reserved = s.temporary_bytes
    try:
        var memo = _PairMemo()
        var targets = _TargetPaths(s, cache.sets[kj].out)
        for p in cache.sets[ki].out:
            s.charge(1)
            var at = targets.heads.get(p.target, -1)
            while at >= 0:
                s.charge(1)
                var q = cache.sets[kj].out[at]
                at = targets.next[at]
                if must_use != NONE and not p.uses and not q.uses:
                    continue
                # The item is (target, the joined key): decided once, whichever recorded states reach it.
                var r = _key_join(s, flat_i, p.start, p.count, flat_j, q.start, q.count)
                var u = _union_index(s, memo, r)
                s.charge(1)
                if memo.done[u].get(Int(p.target)):
                    continue
                var item = s.mark()
                var support = base
                for k in range(p.rcount):
                    support = th_join(v, s, support, th_after(v, s, rels_i[p.rstart + k]))
                for k in range(q.rcount):
                    support = th_join(v, s, support, th_after(v, s, rels_j[q.rstart + k]))
                var skip = False
                if skip_inside:
                    if th_includes(v, s, hi, support) or th_includes(v, s, hj, support):
                        skip = True
                    for k in range(p.rcount):
                        if not skip and th_includes(v, s, th_after(v, s, rels_i[p.rstart + k]), support):
                            skip = True
                    for k in range(q.rcount):
                        if not skip and th_includes(v, s, th_after(v, s, rels_j[q.rstart + k]), support):
                            skip = True
                    for h in sides:
                        if not skip and th_includes(v, s, h, support):
                            skip = True
                if not skip and not _item_holds_m(v, s, support, i, j, p.target, kappa, memo, u):
                    raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM, UInt32(operand))
                memo.done[u][Int(p.target)] = True
                var live = s.temporary_bytes
                s.truncate(item)
                s.temporary_bytes = live
        s.truncate(mark)
    finally:
        s.temporary_bytes = reserved


def _of_class(v: DagCheckView, mut s: Scratch, plain: UInt32, c: UInt32, tau: Ref, operand: Int) raises CheckFail -> Ref:
    # of_class_c(TYPE[τ]), canonical for the signature (Definition Y-8).
    var core = v.core()
    var pred_h = v.part_head(c, 1)
    if pred_h == NONE or core.type_ == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(operand))
    return of_class_spine(v, s, plain, pred_h, tau)


def _is_sort_node(v: DagCheckView, mut s: Scratch, parent: UInt64, n: Ref, operand: Int) raises CheckFail:
    # A sort node: `tvar` with the empty name over normalized atoms of classes visible in the parent.
    var core = v.core()
    s.lit.clear()
    var empty = v.lookup_bytes(s.lit, s.below_pool)
    if t_head(v, s, n) != core.tvar or empty == NONE or t_payload(v, s, n) != UInt64(empty):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(operand))
    check_sort_atoms(v, s, n)
    for i in range(t_arity(v, s, n)):
        _visible(v, s, parent, atom_class(v, s, t_child(v, s, n, i)), operand)


def check_instance(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32, trusted: Bool = False) raises CheckFail:
    """Check an instance declaration (K2.8, `D*T;DD`; Definition Y-10; Lemma Y-4c).

    Args:
        v: A producer's view.
        s: The scratch.
        plain: The signature theory.
        d: The instance.
        trusted: Part of a library's class layer imported whole, in its commit order (ST9.8): the form, visibility,
            witness statement and one arity per `(κ, c)` are checked, and Lemma Y-4c's items are taken from the
            library's publication check.

    Raises:
        CheckFail: `MISMATCH` for a malformed declaration or witness statement; `SCOPE` for an invisible operand;
            `SIDE_CONDITION` for a second arity of `κ` at `c`, or a coregularity item that fails.
    """
    var parent = UInt64(v.decl_parent(d))
    var kappa = _op(v, d, 0)
    # κ is a type constructor declared on its own (`SN`, its arity operand 1) or by a type definition, sorted or not
    # (`SSS*T;RD`, part 0, its arity the parameter count, operand 3), in any segment, a profile's included.
    var arity: Int
    var head: UInt32
    var kind = v.decl_kind(kappa)
    if kind == DECL_TYPE_CONSTRUCTOR:
        arity = Int(_op(v, kappa, 1))
        head = v.decl_head(kappa)
    elif kind == DECL_TYPE_DEFINITION:
        arity = Int(_op(v, kappa, 3))
        head = v.part_head(kappa, 0)
    else:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
    _visible(v, s, parent, kappa, 0)
    var k = Int(_op(v, d, 1))
    if Int(v.decl_operand_count(d)) != 4 + k or k != arity:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
    for m in range(k):
        _is_sort_node(v, s, parent, Ref(_op(v, d, 2 + m)), 2 + m)
    var c = _op(v, d, 2 + k)
    if v.decl_kind(c) != DECL_CLASS:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(2 + k))
    _visible(v, s, parent, c, 2 + k)
    # The witness: of_class_c(TYPE[κ(α1^S1, …, αk^Sk)]) with distinct αi.
    var stmt = _witness_statement(v, s, d, 3 + k)
    if t_arity(v, s, stmt) != 2:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(3 + k))
    var tau = t_child(v, s, stmt, 0)
    if head == NONE or t_head(v, s, tau) != head or t_arity(v, s, tau) != k:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(3 + k))
    for m in range(k):
        var alpha = t_child(v, s, tau, m)
        var sort = Ref(_op(v, d, 2 + m))
        if t_class(v, s, alpha) != K_TVAR or t_arity(v, s, alpha) != t_arity(v, s, sort):
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(3 + k))
        for a in range(t_arity(v, s, sort)):
            if t_child(v, s, alpha, a) != t_child(v, s, sort, a):
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(3 + k))
        for n in range(m):
            if t_child(v, s, tau, n) == alpha:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(3 + k))
    if _of_class(v, s, plain, c, tau, 3 + k) != stmt:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(3 + k))
    # One arity per (κ, c); then the new pairs' items, in the theory just after d, which indexes d itself.
    var after = th_after(v, s, d)
    var hd = after
    var listed = _instances(v, s, kappa)
    for x in listed:
        if x == d or not in_theory(v, s, parent, x):
            continue
        if _class_of(v, x) == c:
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM, UInt32(2 + k))
    if trusted:
        return
    var cache = _PathCache(NONE)
    for x in listed:
        if x == d or not in_theory(v, s, parent, x):
            continue
        _check_pair(v, s, after, x, d, th_after(v, s, x), hd, NONE, False, 0, cache)


def _witness_statement(v: DagCheckView, mut s: Scratch, d: UInt32, operand: Int) raises CheckFail -> Ref:
    # A theorem or axiom visible in the parent; its statement.
    var w = _op(v, d, operand)
    var kind = v.decl_kind(w)
    if kind != DECL_PROVEN and kind != DECL_AXIOM:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(operand))
    _visible(v, s, UInt64(v.decl_parent(d)), w, operand)
    return Ref(_op(v, w, 1))


def check_class_relation(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32, mut classes: ClassCache,
                         trusted: Bool = False) raises CheckFail:
    """Check a later class relation (K2.8, `DDD`; Definition Y-10a; Lemma Y-4c).

    Args:
        v: A producer's view.
        s: The scratch.
        plain: The signature theory.
        d: The relation.
        classes: The theory pass's class-order cache.
        trusted: Part of a library's class layer imported whole, in its commit order (ST9.8): the form, visibility
            and witness statement are checked, and acyclicity and Lemma Y-4c's items are taken from the library's
            publication check.

    Raises:
        CheckFail: `MISMATCH` for a malformed declaration or witness statement; `SCOPE` for an invisible operand;
            `SIDE_CONDITION` for a cycle or a coregularity item that fails.
    """
    classes.begin_check()
    var parent = UInt64(v.decl_parent(d))
    if v.decl_operand_count(d) != 3:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var c = _op(v, d, 0)
    var e = _op(v, d, 1)
    for i in range(2):
        var x = _op(v, d, i)
        if v.decl_kind(x) != DECL_CLASS:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(i))
        _visible(v, s, parent, x, i)
    # The witness: of_class_c(TYPE[α]) → of_class_d(TYPE[α]), α of the empty sort.
    var stmt = _witness_statement(v, s, d, 2)
    var core = v.core()
    if t_head(v, s, stmt) != core.imp or t_arity(v, s, stmt) != 2 or t_arity(v, s, t_child(v, s, stmt, 0)) != 2:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 2)
    var alpha = t_child(v, s, t_child(v, s, stmt, 0), 0)
    if t_class(v, s, alpha) != K_TVAR or t_arity(v, s, alpha) != 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 2)
    if (_of_class(v, s, plain, c, alpha, 2) != t_child(v, s, stmt, 0)
            or _of_class(v, s, plain, e, alpha, 2) != t_child(v, s, stmt, 1)):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 2)
    if trusted:
        return
    # Acyclic: d ≤ c does not already hold (c = d is a cycle too). The theory just after d indexes d itself; the
    # parent's order does not see it.
    var after = th_after(v, s, d)
    if _below_c(v, s, parent, e, c, classes):
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM, 1)
    # The items with the new edge on a path: only pairs one of whose classes reaches c can have one (Lemma Y-4e).
    var cache = _PathCache(d)
    for key in _kappas(v, s):
        var all = _instances(v, s, key)
        var visible = List[UInt32]()
        for x in all:
            if in_theory(v, s, parent, x):
                visible.append(x)
        for a in range(len(visible)):
            var reach_a = _below_c(v, s, after, _class_of(v, visible[a]), c, classes)
            for b in range(a):
                if reach_a or _below_c(v, s, after, _class_of(v, visible[b]), c, classes):
                    var i = visible[b]
                    var j = visible[a]
                    _check_pair(v, s, after, i, j, th_after(v, s, i), th_after(v, s, j), d, False, 0, cache)


# ------------------------------------------------------------- advisory queries for the producer
#
# Lemma Y-4c's items decided as the theory pass decides them, for a declaration not yet made: a candidate instance
# (its domain as classes, so nothing is interned) or a candidate relation (a hypothetical edge in the class order). They
# read the view and write nothing; the theory pass, deciding each item in its own support, still decides.


struct _Arity(Copyable, Movable):
    # An instance's class and its domain, each argument sort as its classes.
    var cls: UInt32
    var dom: List[List[UInt32]]

    def __init__(out self, cls: UInt32, var dom: List[List[UInt32]]):
        self.cls = cls
        self.dom = dom^


def _arity_of(v: DagCheckView, mut s: Scratch, x: UInt32) raises CheckFail -> _Arity:
    var k = Int(_op(v, x, 1))
    var dom = List[List[UInt32]]()
    for m in range(k):
        var sort = Ref(_op(v, x, 2 + m))
        var classes = List[UInt32]()
        for a in range(t_arity(v, s, sort)):
            classes.append(atom_class(v, s, t_child(v, s, sort, a)))
        dom.append(classes^)
    return _Arity(_class_of(v, x), dom^)


def _anc(v: DagCheckView, mut s: Scratch, t: UInt64, c: UInt32, extra: _Edge,
         mut cache: Dict[UInt32, List[UInt32]]) raises CheckFail -> List[UInt32]:
    # c and every class above it in t (with `extra`), by superclass edges and visible relations; one walk per class
    # and query, a unit per class and per edge followed (a set lookup), and its length again for each copy out of
    # the cache (KC1.10).
    var hit = cache.get(c)
    if hit:
        s.charge(UInt64(len(hit.value())))
        return hit.value().copy()
    var out: List[UInt32] = [c]
    var seen = Dict[UInt32, Bool]()
    seen[c] = True
    var next = 0
    while next < len(out):
        s.charge(1)
        var x = out[next]
        next += 1
        var targets = List[UInt32]()
        for i in range(Int(_op(v, x, 1))):
            targets.append(_op(v, x, 2 + i))
        for e in _relations(v, s, x):
            if in_theory(v, s, t, e):
                targets.append(_op(v, e, 1))
        if x == extra.sub:
            targets.append(extra.sup)
        for y in targets:
            s.charge(1)
            if y not in seen:
                seen[y] = True
                out.append(y)
    s.charge(UInt64(len(out)))
    cache[c] = out.copy()
    return out^


def _classes_entail(v: DagCheckView, mut s: Scratch, t: UInt64, a: List[List[UInt32]], b: List[List[UInt32]],
                    extra: _Edge, mut cache: Dict[UInt32, List[UInt32]]) raises CheckFail -> Bool:
    # `_dom_entails` over classes: every class of b's m-th sort lies above some class of a's.
    if len(a) != len(b):
        return False
    for m in range(len(a)):
        for cb in b[m]:
            var ok = False
            for ca in a[m]:
                var up = _anc(v, s, t, ca, extra, cache)
                s.charge(UInt64(len(up)))
                if cb in up:
                    ok = True
                    break
            if not ok:
                return False
    return True


def _pair_holds(v: DagCheckView, mut s: Scratch, t: UInt64, i: _Arity, j: _Arity, pool: List[_Arity],
                extra: _Edge, must_use_extra: Bool, mut cache: Dict[UInt32, List[UInt32]]) raises CheckFail -> Bool:
    # `_check_pair` and `_item_holds_m` for two arities of one κ, every item decided in t (with `extra`). In t the
    # support is fixed, so an item depends only on its target: each common target is decided once, not once per
    # pair of paths to it (their number grows with the hierarchy's diamonds). The domains comparable, or at each
    # common target an arity of the pool in a class below it whose domain both entail. With `must_use_extra`, only
    # the targets some path reaches through the hypothetical edge `c ≤ d`: an arity at or below c, the target at or
    # above d.
    if (_classes_entail(v, s, t, i.dom, j.dom, extra, cache)
            or _classes_entail(v, s, t, j.dom, i.dom, extra, cache)):
        return True
    var up_i = _anc(v, s, t, i.cls, extra, cache)
    var up_j = _anc(v, s, t, j.cls, extra, cache)
    var above_d = List[UInt32]()
    if must_use_extra:
        s.charge(UInt64(len(up_i) + len(up_j)))
        if extra.sub not in up_i and extra.sub not in up_j:
            return True
        above_d = _anc(v, s, t, extra.sup, extra, cache)
    for target in up_i:
        s.charge(UInt64(len(up_j)))
        if target not in up_j:
            continue
        if must_use_extra:
            s.charge(UInt64(len(above_d)))
            if target not in above_d:
                continue
        var holds = False
        for x in pool:
            var up_x = _anc(v, s, t, x.cls, extra, cache)
            s.charge(UInt64(1 + len(up_x)))
            if (target in up_x and _classes_entail(v, s, t, i.dom, x.dom, extra, cache)
                    and _classes_entail(v, s, t, j.dom, x.dom, extra, cache)):
                holds = True
                break
        if not holds:
            return False
    return True


def instance_items_hold(v: DagCheckView, mut s: Scratch, t: UInt64, kappa: UInt32, cls: UInt32,
                        dom: List[List[UInt32]], weakest: List[UInt32]) raises CheckFail -> Bool:
    """Advisory: whether `κ :: (dom) cls`, declared in theory `t` now, would pass Lemma Y-4c's items.

    As `check_instance` decides them: the candidate's pairs with each
    instance of `κ` in `t`, in the theory just after it, which is `t` and
    the candidate, so every item's support holds nothing beyond them. A
    visible instance in `cls` is skipped: that is the one-arity-per-`(κ,
    c)` refusal, not an item. Arities `κ :: (∅, …, ∅) u` for `u` in
    `weakest`, declared before the candidate, join the visible instances.
    Nothing is written; the theory pass decides.

    Args:
        v: The view.
        s: The scratch, charged.
        t: The current theory.
        kappa: The type constructor's declaration.
        cls: The candidate's class.
        dom: The candidate's domain, each argument sort as its classes.
        weakest: Classes of arities with every sort empty, declared before the candidate.

    Returns:
        Whether every item holds.

    Raises:
        CheckFail: `LIMIT`; `STORAGE`; `MISMATCH` for a malformed instance.
    """
    var pool = List[_Arity]()
    for x in _instances(v, s, kappa):
        if in_theory(v, s, t, x):
            pool.append(_arity_of(v, s, x))
    for u in weakest:
        s.charge(1)
        var empty = List[List[UInt32]]()
        for _ in range(len(dom)):
            empty.append(List[UInt32]())
        pool.append(_Arity(u, empty^))
    var candidate = _Arity(cls, dom.copy())
    pool.append(candidate.copy())
    var cache = Dict[UInt32, List[UInt32]]()
    for j in range(len(pool) - 1):
        if pool[j].cls == cls:
            continue
        if not _pair_holds(v, s, t, candidate, pool[j], pool, _NO_EDGE, False, cache):
            return False
    return True


def relation_items_hold(v: DagCheckView, mut s: Scratch, t: UInt64, c: UInt32, d: UInt32) raises CheckFail -> Bool:
    """Advisory: whether a class relation `c ≤ d`, declared in theory `t` now, would pass (K2.8, Definition Y-10a).

    As `check_class_relation` decides it: no cycle (`d ≤ c` does not
    hold in `t`), and for every pair of instances of one `κ` in `t`, one
    of whose classes reaches `c`, every item with the new edge on a path,
    decided in `t` with the edge. Nothing is written; the theory pass
    decides.

    Args:
        v: The view.
        s: The scratch, charged.
        t: The current theory.
        c: The subclass.
        d: The superclass.

    Returns:
        Whether the relation would be acyclic and every item would hold.

    Raises:
        CheckFail: `LIMIT`; `STORAGE`; `MISMATCH` for a malformed instance.
    """
    if c == d or _below(v, s, t, d, c):
        return False
    var edge = _Edge(c, d)
    var cache = Dict[UInt32, List[UInt32]]()
    for key in _kappas(v, s):
        var pool = List[_Arity]()
        for x in _instances(v, s, key):
            if in_theory(v, s, t, x):
                pool.append(_arity_of(v, s, x))
        var reach = List[Bool]()
        for a in range(len(pool)):
            var up = _anc(v, s, t, pool[a].cls, edge, cache)
            s.charge(UInt64(len(up)))
            reach.append(c in up)
        for a in range(len(pool)):
            for b in range(a):
                if reach[a] or reach[b]:
                    if not _pair_holds(v, s, t, pool[b], pool[a], pool, edge, True, cache):
                        return False
    return True


def check_merge(v: DagCheckView, mut s: Scratch, t: UInt32, mut classes: ClassCache) raises CheckFail:
    """Check acyclicity and coregularity of a theory row that joins checked theories (Lemma Y-4f; Corollary Y-4d).

    A theory included in the after-theory of one of its declarations
    needs nothing: that theory was checked, and acyclicity and hereditary
    coregularity hold in every theory it includes. Otherwise every
    relation must keep the graph acyclic in `t`, and every item of Lemma
    Y-4c is checked whose support lies neither inside one of its
    declarations' after-theories nor inside one of the joined theories
    (the after-theory of each entry's last declaration). The walk is keyed
    by support, so a merge of `k` independently built branches keeps
    polynomially many states per class (Lemma Y-4g).

    Args:
        v: A producer's view.
        s: The scratch.
        t: The theory row.
        classes: The theory pass's class-order cache.

    Raises:
        CheckFail: `SIDE_CONDITION` for a cycle or a failing item; `LIMIT`.
    """
    classes.begin_check()
    var theory = UInt64(t)
    # The joined theories: each entry's prefix, as the after-theory of its last declaration.
    var sides = List[UInt64]()
    for i in range(th_count(v, s, theory)):
        var e = th_entry(v, s, theory, i)
        var count = UInt32(e & 0xFFFF_FFFF)
        if count == 0:
            continue
        var last = v.decl_at(UInt32(e >> 32), count)
        var side = th_after(v, s, last)
        if th_includes(v, s, side, theory):
            return
        sides.append(side)
    for r in _relations(v, s, NONE):
        if in_theory(v, s, theory, r) and _below_c(v, s, theory, _op(v, r, 1), _op(v, r, 0), classes):
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
    var cache = _PathCache(NONE)
    for key in _kappas(v, s):
        var all = _instances(v, s, key)
        var visible = List[UInt32]()
        for x in all:
            if in_theory(v, s, theory, x):
                visible.append(x)
        for a in range(len(visible)):
            for b in range(a):
                var i = visible[b]
                var j = visible[a]
                # One arity per (κ, c) in the join too.
                if _class_of(v, i) == _class_of(v, j):
                    raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
                _check_pair(v, s, theory, i, j, th_after(v, s, i), th_after(v, s, j), NONE, True, 0, cache, sides)
