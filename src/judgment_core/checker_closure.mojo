"""Closures of a sequent: in given orders, and the canonical closure `K` (Definitions Q-2 and Q-3d).

`closure_in_order` builds `cl_{π,σ}(s) = F_π(c_π(A₁) → ⋯ → c_π(A_n) → c_π(φ))`
for given orders of the locals and the hypotheses (Lemma Q-2b(5)).

`canonical_closure` computes `K(s)` by the search of Definition Q-3d:

- the *statement graph*: the nodes of `φ`, of each hypothesis and of every
  local's type, with their descendants, and the local atoms of `V`; edges to
  each child labelled by its position, `⊛` for the term arguments of an ACU
  spine with two or more of them, and `θ` from a local atom to its type;
- *labels* that read the marks (bit 0 for `φ`, bit 1 for a hypothesis) and
  the content of a node, but no local's name, depth or row, no type
  variable's name and no hash; the initial colouring is their dense rank;
- *colour refinement* to a stable colouring, and *individualization* of one
  member of a cell;
- the *search*: the target cell is the least non-singleton cell of local
  atoms, else of hypotheses, else, with more than `PERMUTED` type variables,
  of type variables; members are visited in T1.6 order; *twins*, locals of
  one type whose transposition maps the sequent to itself, are searched once;
  a member is skipped when an automorphism recorded between leaves with one
  candidate, fixing every vertex the node individualized, maps a searched
  member onto it;
- a *leaf*'s candidate is `I5(cl_{π,σ}(s))`, or with more than `PERMUTED`
  type variables `I5(N(θ_ν(cl_{π,σ}(s))))` (`_wide_candidate`); `K(s)` is the
  least candidate, `λ* = (π*, σ*)` the first leaf with it and `θ*` its
  renaming's order.

Every step is charged (G3): an exhausted allowance refuses with `LIMIT`.
Malformed input is refused: a local outside `V` (`SCOPE`). The callers refuse
the other malformed sequents (`checker_rules`).
"""
from std.collections import Dict
from .checker_base import CheckFail, NONE, Ref, RefusalKind, fail, DETAIL_LOCALS, DETAIL_SCRATCH, DETAIL_BUDGET, K_CONSTANT, K_LOCAL, K_TVAR, PAYLOAD_IMMEDIATE, PAYLOAD_POOLED
from .checker_view import CheckView
from .checker_scratch import Scratch
from .checker_terms import t_head, t_arity, t_child, t_payload, make_node, make_leaf, read_payload_bytes, compare_refs, sort_refs
from .checker_engine import abstract, make_spine, instance_info, type_arity, substitute, subst_term_types
from .checker_keys import PERMUTED, key_variable, statement_key

comptime STAR: UInt64 = 1 << 32
"""The edge label `⊛` of an ACU spine's term arguments."""
comptime THETA: UInt64 = (1 << 32) + 1
"""The edge label `θ` from a local atom to its type."""
comptime KIND_LOCAL: UInt8 = 0
"""A vertex that is a local atom of `V`."""
comptime KIND_TVAR: UInt8 = 1
"""A vertex that is a type variable."""
comptime KIND_OTHER: UInt8 = 2
"""Any other vertex."""
comptime MAX_MAP_WORDS = 1 << 24
"""The recorded automorphisms' pairs a search keeps, as vertex words; beyond them it is refused `CAPACITY`."""
comptime MAX_DEPTH = 1 << 12
"""The search's depth bound: each level of its explicit stack individualizes one vertex; deeper, it is refused
`LIMIT`."""
comptime VISITED: UInt8 = 0
"""A member of a target cell that was searched."""
comptime TWIN: UInt8 = 1
"""A member skipped as a twin of an earlier member."""
comptime ORBIT: UInt8 = 2
"""A member skipped as the image of a searched member under a recorded automorphism."""


# ------------------------------------------------------------------------------------------- closures in given orders


def closed_form[V: CheckView](v: V, mut s: Scratch, sig: UInt32, part: Ref, w: Int) raises CheckFail -> Ref:
    """Give `c_π(P) = N(abs_π P)` for `π` the locals at the odd words of `s.words[w:]` (Lemma Q-2b(1)).

    It abstracts `ℓ₁`, then `ℓ₂`, ..., then `ℓ_k`, so that `ℓᵢ` ends at `#(k − i)`.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        part: A canonical term.
        w: The first word of the `(depth, local)` pairs of `π`.

    Returns:
        The canonical closed form.

    Raises:
        CheckFail: What the engine raises.
    """
    var t = part
    var k = (len(s.words) - w) // 2
    for i in range(k):
        t = abstract(v, s, sig, t, s.words[w + 2 * i + 1])
    return t


def quantify[V: CheckView](v: V, mut s: Scratch, sig: UInt32, body: Ref, w: Int) raises CheckFail -> Ref:
    """Give `F_π(Y) = forall[τ₁](λ:τ₁. ⋯ forall[τ_k](λ:τ_k. Y) ⋯)` for `π` the locals at `s.words[w:]` (Lemma Q-2b(2)).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        body: A canonical term with `k` loose bound variables at most.
        w: The first word of the `(depth, local)` pairs of `π`.

    Returns:
        The canonical quantified term.

    Raises:
        CheckFail: What the engine raises.
    """
    var core = v.core()
    var acc = body
    var k = (len(s.words) - w) // 2
    for i in range(k - 1, -1, -1):
        var tau = Ref(v.local_type(UInt32(s.words[w + 2 * i + 1])))
        var at = len(s.refs)
        s.refs.append(tau)
        s.refs.append(acc)
        var lam = make_node(v, s, core.lam, 0, 0, at)
        at = len(s.refs)
        s.refs.append(tau)
        s.refs.append(lam)
        acc = make_spine(v, s, sig, core.forall_, at)
    return acc


def closure_in_order[V: CheckView](
    v: V, mut s: Scratch, sig: UInt32, locals: List[UInt32], hyps: List[Ref], conclusion: Ref
) raises CheckFail -> Ref:
    """Build `cl_{π,σ}(s)` with `π` the order of `locals` and `σ` that of `hyps` (Definition Q-2, Lemma Q-2b(5)).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        locals: The locals of `V`, in the order `π`.
        hyps: The hypotheses, canonical, in the order `σ`.
        conclusion: The conclusion, canonical.

    Returns:
        The canonical closure.

    Raises:
        CheckFail: What the engine raises.
    """
    var core = v.core()
    var w = len(s.words)
    for l in locals:
        s.words.append(0)
        s.words.append(UInt64(l))
    var acc = closed_form(v, s, sig, conclusion, w)
    for i in range(len(hyps) - 1, -1, -1):
        var a = closed_form(v, s, sig, hyps[i], w)
        var at = len(s.refs)
        s.refs.append(a)
        s.refs.append(acc)
        acc = make_spine(v, s, sig, core.imp, at)
    acc = quantify(v, s, sig, acc, w)
    s.words.shrink(w)
    return acc


# ------------------------------------------------------------------------------------------------ the search state


struct CanonicalClosure(Movable):
    """The canonical closure of a sequent, its leaf `λ*` and renaming `θ*`, and the search that found them.

    With `trace` set, the search records its nodes, twin classes and
    automorphisms for the reference vectors (section 11); the leaves and
    automorphisms are recorded in every case, since pruning reads them.
    """

    var trace: Bool
    """Whether search nodes and twin classes are recorded."""
    var locals: List[UInt32]
    """The locals of `V`."""
    var hyps: List[Ref]
    """The hypotheses."""
    var conclusion: Ref
    """The conclusion."""
    var verts: List[Ref]
    """The graph's vertices: nodes and local atoms."""
    var index: Dict[UInt64, Int]
    """Each vertex's position in `verts`."""
    var mark: List[UInt8]
    """Each vertex's mark: bit 0 for the conclusion, bit 1 for a hypothesis."""
    var kind: List[UInt8]
    """Each vertex's kind: `KIND_LOCAL`, `KIND_TVAR` or `KIND_OTHER`."""
    var lab_start: List[Int]
    """Each vertex's label words start in `lab`; one more entry ends the last."""
    var lab: List[UInt64]
    """The labels, as word sequences whose lexicographic order is the labels' order."""
    var out_start: List[Int]
    """Each vertex's out-edges start in `out_label` and `out_to`; one more entry ends the last."""
    var out_label: List[UInt64]
    """Out-edge labels: a position, `STAR` or `THETA`."""
    var out_to: List[Int]
    """Out-edge targets."""
    var in_start: List[Int]
    """Each vertex's in-edges start in `in_from` and `in_label`."""
    var in_from: List[Int]
    """In-edge sources."""
    var in_label: List[UInt64]
    """In-edge labels."""
    var local_v: List[Int]
    """The vertex of each local of `V`, in the order of `locals`."""
    var local_at: Dict[Int, Int]
    """Each local vertex's position in `locals`."""
    var map_words: Int
    """The words the recorded automorphisms hold."""
    var hyp_v: List[Int]
    """The vertex of each hypothesis, in the order of `hyps`."""
    var tvar_v: List[Int]
    """The type-variable vertices."""
    var wide: Bool
    """Whether type variables are searched: more than `PERMUTED` of them."""
    var initial: List[Int]
    """The initial colouring."""
    var root: List[Int]
    """The root's stable colouring."""
    var twin_memo: Dict[UInt64, Bool]
    """Twin tests made, keyed by the two vertices."""
    var twin_classes: List[List[Int]]
    """Twin classes of two or more members met in the search (traced)."""
    var search_path: List[List[Int]]
    """Each search node's individualized vertices (traced)."""
    var search_members: List[List[Int]]
    """Each search node's target cell, in T1.6 order (traced)."""
    var search_states: List[List[UInt8]]
    """Each member's state: `VISITED`, `TWIN` or `ORBIT` (traced)."""
    var searches: Int
    """Search nodes with a target cell."""
    var leaf_path: List[List[Int]]
    """Each leaf's individualized vertices."""
    var leaf_pi: List[List[Int]]
    """Each leaf's locals, by colour."""
    var leaf_sigma: List[List[Int]]
    """Each leaf's hypotheses, by colour."""
    var leaf_nu: List[List[Int]]
    """Each leaf's type variables by colour when they are searched, else empty."""
    var leaf_order: List[List[Ref]]
    """Each leaf's type variables in the order its renaming sends them to `?0, ?1, ...`."""
    var leaf_cand: List[Ref]
    """Each leaf's candidate."""
    var cands: List[Ref]
    """The distinct candidates, in order of first appearance."""
    var cand_index: Dict[UInt64, Int]
    """Each candidate's position in `cands`."""
    var cand_leaves: List[List[Int]]
    """The leaves with each candidate."""
    var auto_from: List[Int]
    """Each automorphism's earlier leaf."""
    var auto_to: List[Int]
    """Each automorphism's later leaf."""
    var auto_pairs: List[List[Int]]
    """Each automorphism's map, as `(x, y)` vertex pairs with `x ≠ y`, flattened."""
    var key: Ref
    """`K(s)`."""
    var best: Int
    """The leaf `λ*`."""

    def __init__(out self, var locals: List[UInt32], var hyps: List[Ref], conclusion: Ref, trace: Bool):
        """An empty search of a sequent.

        Args:
            locals: The locals of `V`.
            hyps: The hypotheses, distinct and canonical.
            conclusion: The conclusion, canonical.
            trace: Whether to record search nodes and twin classes.
        """
        self.trace = trace
        self.locals = locals^
        self.hyps = hyps^
        self.conclusion = conclusion
        self.verts = List[Ref]()
        self.index = Dict[UInt64, Int]()
        self.mark = List[UInt8]()
        self.kind = List[UInt8]()
        self.lab_start = List[Int]()
        self.lab = List[UInt64]()
        self.out_start = List[Int]()
        self.out_label = List[UInt64]()
        self.out_to = List[Int]()
        self.in_start = List[Int]()
        self.in_from = List[Int]()
        self.in_label = List[UInt64]()
        self.local_v = List[Int]()
        self.local_at = Dict[Int, Int]()
        self.map_words = 0
        self.hyp_v = List[Int]()
        self.tvar_v = List[Int]()
        self.wide = False
        self.initial = List[Int]()
        self.root = List[Int]()
        self.twin_memo = Dict[UInt64, Bool]()
        self.twin_classes = List[List[Int]]()
        self.search_path = List[List[Int]]()
        self.search_members = List[List[Int]]()
        self.search_states = List[List[UInt8]]()
        self.searches = 0
        self.leaf_path = List[List[Int]]()
        self.leaf_pi = List[List[Int]]()
        self.leaf_sigma = List[List[Int]]()
        self.leaf_nu = List[List[Int]]()
        self.leaf_order = List[List[Ref]]()
        self.leaf_cand = List[Ref]()
        self.cands = List[Ref]()
        self.cand_index = Dict[UInt64, Int]()
        self.cand_leaves = List[List[Int]]()
        self.auto_from = List[Int]()
        self.auto_to = List[Int]()
        self.auto_pairs = List[List[Int]]()
        self.key = Ref(NONE)
        self.best = -1

    def vertex_count(self) -> Int:
        """Count the graph's vertices.

        Returns:
            The count.
        """
        return len(self.verts)

    def leaf_count(self) -> Int:
        """Count the leaves visited.

        Returns:
            The count.
        """
        return len(self.leaf_cand)

    def best_locals(self) -> List[UInt32]:
        """Give `π*`: the locals of `V` in the order of `λ*`.

        Returns:
            The locals.
        """
        var out = List[UInt32]()
        for x in self.leaf_pi[self.best]:
            var at = self.local_at.get(x)
            if at:
                out.append(self.locals[at.value()])
        return out^

    def best_hyps(self) -> List[Ref]:
        """Give `σ*`: the hypotheses in the order of `λ*`.

        Returns:
            The hypotheses.
        """
        var out = List[Ref]()
        for x in self.leaf_sigma[self.best]:
            out.append(self.verts[x])
        return out^

    def best_order(self) -> List[Ref]:
        """Give `θ*`'s order: the type variables `λ*`'s renaming sends to `?0, ?1, ...`.

        Returns:
            The type variables.
        """
        return self.leaf_order[self.best].copy()


# ---------------------------------------------------------------------------------------------- the statement graph


def _vertex(mut st: CanonicalClosure, r: Ref, mut stack: List[Ref]) -> Int:
    # The vertex of a node, added (and pushed for a visit) when new.
    var found = st.index.get(r)
    if found:
        return found.value()
    var i = len(st.verts)
    st.verts.append(r)
    st.index[r] = i
    stack.append(r)
    return i


def _vid(st: CanonicalClosure, r: Ref) raises CheckFail -> Int:
    # The vertex of a node of the graph.
    var found = st.index.get(r)
    if not found:
        raise fail(RefusalKind.INTERNAL, DETAIL_LOCALS)
    return found.value()


def _append_bytes(mut st: CanonicalClosure, bytes: List[UInt8]):
    # A byte string as words, each byte plus one, then 0: lexicographic with a proper prefix first.
    for b in bytes:
        st.lab.append(UInt64(b) + 1)
    st.lab.append(0)


def _build_graph[V: CheckView](v: V, mut s: Scratch, sig: UInt32, mut st: CanonicalClosure) raises CheckFail:
    # Vertices, edges, marks and labels (Definition Q-3d(1), (2)).
    var core = v.core()
    var atoms = List[Ref]()
    var members = Dict[UInt64, Int]()
    for l in st.locals:
        s.charge(1)
        members[UInt64(l)] = 1
        atoms.append(make_leaf(v, s, core.local, UInt64(l)))
    var stack = List[Ref]()
    _ = _vertex(st, st.conclusion, stack)
    for h in st.hyps:
        _ = _vertex(st, h, stack)
    for a in atoms:
        _ = _vertex(st, a, stack)
    # Out-edges, vertex by vertex in order of discovery; children are discovered as they are met.
    var done = 0
    var names = List[UInt8]()
    while done < len(st.verts):
        s.charge(1)
        var x = st.verts[done]
        st.out_start.append(len(st.out_label))
        var h = t_head(v, s, x)
        var cls = v.head_class(h)
        var arity = t_arity(v, s, x)
        if cls == K_LOCAL:
            var l = UInt32(t_payload(v, s, x))
            if UInt64(l) not in members:
                raise fail(RefusalKind.SCOPE, DETAIL_LOCALS)
            var ty = _vertex(st, Ref(v.local_type(l)), stack)
            st.out_label.append(THETA)
            st.out_to.append(ty)
        else:
            var spine_from = arity
            if cls == K_CONSTANT:
                var ntype = type_arity(v, s, h)
                if arity - ntype >= 2:
                    var at = len(s.refs)
                    for i in range(ntype):
                        s.refs.append(t_child(v, s, x, i))
                    var instance = make_node(v, s, h, 0, 0, at)
                    if instance_info(v, s, sig, instance).acu != NONE:
                        spine_from = ntype
            for i in range(arity):
                s.charge(1)
                var c = _vertex(st, t_child(v, s, x, i), stack)
                st.out_label.append(STAR if i >= spine_from else UInt64(i))
                st.out_to.append(c)
        done += 1
    st.out_start.append(len(st.out_label))
    var n = len(st.verts)
    # In-edges.
    var counts = List[Int](length=n + 1, fill=0)
    for e in range(len(st.out_to)):
        counts[st.out_to[e] + 1] += 1
    for i in range(n):
        counts[i + 1] += counts[i]
    st.in_start = counts.copy()
    st.in_from = List[Int](length=len(st.out_to), fill=0)
    st.in_label = List[UInt64](length=len(st.out_to), fill=0)
    var fill = counts^
    for x in range(n):
        for e in range(st.out_start[x], st.out_start[x + 1]):
            var y = st.out_to[e]
            st.in_from[fill[y]] = x
            st.in_label[fill[y]] = st.out_label[e]
            fill[y] += 1
    s.charge(UInt64(n + len(st.out_to)))
    # Marks, roles and labels.
    st.mark = List[UInt8](length=n, fill=0)
    st.mark[_vid(st, st.conclusion)] |= 1
    for h in st.hyps:
        var hv = _vid(st, h)
        st.mark[hv] |= 2
        st.hyp_v.append(hv)
    for i in range(len(atoms)):
        var x = _vid(st, atoms[i])
        st.local_v.append(x)
        st.local_at[x] = i
    st.kind = List[UInt8](length=n, fill=KIND_OTHER)
    for i in st.local_v:
        st.kind[i] = KIND_LOCAL
    for x in range(n):
        s.charge(1)
        var r = st.verts[x]
        st.lab_start.append(len(st.lab))
        st.lab.append(UInt64(st.mark[x]))
        if st.kind[x] == KIND_LOCAL:
            st.lab.append(UInt64(KIND_LOCAL))
            continue
        var h = t_head(v, s, r)
        var arity = t_arity(v, s, r)
        if v.head_class(h) == K_TVAR:
            st.kind[x] = KIND_TVAR
            st.tvar_v.append(x)
            st.lab.append(UInt64(KIND_TVAR))
            st.lab.append(UInt64(arity))
            continue
        st.lab.append(UInt64(KIND_OTHER))
        st.lab.append(v.head_key(h))
        names.clear()
        v.pool_read(v.head_name(h), names)
        _append_bytes(st, names)
        var payload = v.head_payload(h)
        if payload == PAYLOAD_IMMEDIATE:
            st.lab.append(0)
            st.lab.append(t_payload(v, s, r))
        elif payload == PAYLOAD_POOLED:
            st.lab.append(1)
            read_payload_bytes(v, s, r)
            _append_bytes(st, s.lit)
        else:
            st.lab.append(2)
        st.lab.append(UInt64(arity))
        s.charge(UInt64(len(st.lab) - st.lab_start[x]))
    st.lab_start.append(len(st.lab))
    st.wide = len(st.tvar_v) > PERMUTED


# ---------------------------------------------------------------------------------------------------- refinement


def _compare_words(words: List[UInt64], a0: Int, a1: Int, b0: Int, b1: Int) -> Int:
    # Lexicographic order of two word ranges, a proper prefix first.
    var n = min(a1 - a0, b1 - b0)
    for i in range(n):
        var x = words[a0 + i]
        var y = words[b0 + i]
        if x != y:
            return -1 if x < y else 1
    var la = a1 - a0
    var lb = b1 - b0
    return -1 if la < lb else (1 if la > lb else 0)


def _dense_rank(mut s: Scratch, words: List[UInt64], starts: List[Int]) raises CheckFail -> List[Int]:
    # The dense rank of each key `words[starts[i]:starts[i + 1]]`: the number of distinct keys below it. A merge
    # sort of the indices, one unit per comparison.
    var n = len(starts) - 1
    var order = List[Int](capacity=n)
    for i in range(n):
        order.append(i)
    var tmp = List[Int](length=n, fill=0)
    var width = 1
    while width < n:
        var lo = 0
        while lo < n:
            var mid = min(lo + width, n)
            var hi = min(lo + 2 * width, n)
            var i = lo
            var j = mid
            var k = lo
            while i < mid and j < hi:
                s.charge(1)
                var a = order[i]
                var b = order[j]
                if _compare_words(words, starts[b], starts[b + 1], starts[a], starts[a + 1]) < 0:
                    tmp[k] = b
                    j += 1
                else:
                    tmp[k] = a
                    i += 1
                k += 1
            while i < mid:
                tmp[k] = order[i]
                i += 1
                k += 1
            while j < hi:
                tmp[k] = order[j]
                j += 1
                k += 1
            lo = hi
        for i in range(n):
            order[i] = tmp[i]
        width *= 2
    var rank = List[Int](length=n, fill=0)
    var r = 0
    for i in range(n):
        if i > 0:
            s.charge(1)
            var a = order[i - 1]
            var b = order[i]
            if _compare_words(words, starts[a], starts[a + 1], starts[b], starts[b + 1]) != 0:
                r += 1
        rank[order[i]] = r
    return rank^


def _colours(colour: List[Int]) -> Int:
    # The number of colours of a dense colouring.
    var top = -1
    for c in colour:
        top = max(top, c)
    return top + 1


def _sort_words(mut s: Scratch, mut words: List[UInt64], start: Int) raises CheckFail:
    # Q-3d uses multisets: merge the suffix without removing duplicate colours.
    # Width doubles each pass; charge comparisons and both writes before each pass (G2/G3).
    var n = len(words) - start
    s.charge(UInt64(n))
    var ordered = True
    for i in range(start + 1, len(words)):
        if words[i] < words[i - 1]:
            ordered = False
            break
    if ordered:
        return
    s.sort_buffer.clear()
    s.room(UInt64(n) * 8)
    try:
        var width = 1
        while width < n:
            s.charge(UInt64(n) * 3)
            s.sort_buffer.clear()
            var lo = start
            while lo < len(words):
                var mid = min(lo + width, len(words))
                var hi = min(mid + width, len(words))
                var i = lo
                var j = mid
                for _ in range(lo, hi):
                    if j == hi or (i < mid and words[i] <= words[j]):
                        s.sort_buffer.append(words[i])
                        i += 1
                    else:
                        s.sort_buffer.append(words[j])
                        j += 1
                lo = hi
            for i in range(n):
                words[start + i] = s.sort_buffer[i]
            width *= 2
    finally:
        s.sort_buffer.clear()


def _refine(mut s: Scratch, st: CanonicalClosure, var colour: List[Int]) raises CheckFail -> List[Int]:
    # Rounds until a round makes no new colour (Definition Q-3d(3)). A vertex's signature is its colour, its
    # out-edges other than `⊛` as (label, colour) in order, the multiset of its `⊛` targets' colours, and the
    # multiset of its in-edges' (colour, label); each list ends in 0 and each element starts with 1.
    var n = len(st.verts)
    var count = _colours(colour)
    var words = List[UInt64]()
    var tmp = List[UInt64]()
    var starts = List[Int](capacity=n + 1)
    while True:
        words.clear()
        starts.clear()
        for x in range(n):
            starts.append(len(words))
            words.append(UInt64(colour[x]))
            for e in range(st.out_start[x], st.out_start[x + 1]):
                if st.out_label[e] != STAR:
                    words.append(1)
                    words.append(st.out_label[e])
                    words.append(UInt64(colour[st.out_to[e]]))
            words.append(0)
            tmp.clear()
            for e in range(st.out_start[x], st.out_start[x + 1]):
                if st.out_label[e] == STAR:
                    tmp.append(UInt64(colour[st.out_to[e]]))
            _sort_words(s, tmp, 0)
            for c in tmp:
                words.append(1)
                words.append(c)
            words.append(0)
            tmp.clear()
            for e in range(st.in_start[x], st.in_start[x + 1]):
                # (colour, label) packed: colours stay below 2³⁰ and labels below 2³⁴.
                tmp.append((UInt64(colour[st.in_from[e]]) << 34) | st.in_label[e])
            _sort_words(s, tmp, 0)
            for packed in tmp:
                words.append(1)
                words.append(packed >> 34)
                words.append(packed & ((1 << 34) - 1))
            words.append(0)
            s.charge(UInt64(len(words) - starts[x]))
        starts.append(len(words))
        var new = _dense_rank(s, words, starts)
        var new_count = _colours(new)
        if new_count == count:
            return new^
        colour = new^
        count = new_count


def _individualize(mut s: Scratch, st: CanonicalClosure, colour: List[Int], x: Int) raises CheckFail -> List[Int]:
    # The dense rank of (c(v), 1 for the other members of x's cell, else 0), refined (Definition Q-3d(3)).
    var cx = colour[x]
    var out = List[Int](capacity=len(colour))
    for i in range(len(colour)):
        var c = colour[i]
        if c > cx or (c == cx and i != x):
            out.append(c + 1)
        else:
            out.append(c)
    s.charge(UInt64(len(colour)))
    return _refine(s, st, out^)


# --------------------------------------------------------------------------------------------------------- the search


def _by_colour(mut s: Scratch, colour: List[Int], group: List[Int]) raises CheckFail -> List[Int]:
    # The members of a group in colour order; they have distinct colours. A charged sort of (colour, vertex) words.
    var keys = List[UInt64](capacity=len(group))
    for x in group:
        s.charge(1)
        keys.append((UInt64(colour[x]) << 32) | UInt64(x))
    _sort_words(s, keys, 0)
    var out = List[Int](capacity=len(group))
    for k in keys:
        out.append(Int(k & 0xFFFF_FFFF))
    return out^


def _least_cell(mut s: Scratch, colour: List[Int], group: List[Int]) raises CheckFail -> List[Int]:
    # The members of the group's non-singleton cell with the least colour, or none: one counting pass, one unit per
    # member and pass.
    var count = Dict[Int, Int]()
    for x in group:
        s.charge(1)
        var c = colour[x]
        count[c] = count.get(c).or_else(0) + 1
    var best = -1
    for x in group:
        s.charge(1)
        var c = colour[x]
        if count.get(c).or_else(0) > 1 and (best < 0 or c < best):
            best = c
    var out = List[Int]()
    if best >= 0:
        for x in group:
            s.charge(1)
            if colour[x] == best:
                out.append(x)
    return out^


def _t16_order[V: CheckView](v: V, mut s: Scratch, st: CanonicalClosure, members: List[Int]) raises CheckFail -> List[Int]:
    # The members in T1.6 order of their nodes.
    var at = len(s.refs)
    for x in members:
        s.refs.append(st.verts[x])
    sort_refs(v, s, at)
    var out = List[Int](capacity=len(members))
    for i in range(len(members)):
        out.append(_vid(st, s.refs[at + i]))
    s.refs.shrink(at)
    return out^


def _local_of(st: CanonicalClosure, x: Int) -> UInt32:
    # The local of a local vertex.
    var at = st.local_at.get(x)
    return st.locals[at.value()] if at else NONE


def _twins[V: CheckView](v: V, mut s: Scratch, sig: UInt32, mut st: CanonicalClosure, a: Int, b: Int) raises CheckFail -> Bool:
    # One type, and the transposition (a b) maps the sequent to itself (Definition Q-3d(4)).
    var key = (UInt64(min(a, b)) << 32) | UInt64(max(a, b))
    var found = st.twin_memo.get(key)
    if found:
        return found.value()
    var la = _local_of(st, a)
    var lb = _local_of(st, b)
    var result = v.local_type(la) == v.local_type(lb)
    if result:
        var ms = len(s.words)
        s.words.append(UInt64(la))
        s.words.append(st.verts[b])
        s.words.append(UInt64(lb))
        s.words.append(st.verts[a])
        result = substitute(v, s, sig, st.conclusion, ms, 0, 2) == st.conclusion
        if result:
            for h in st.hyps:
                var image = substitute(v, s, sig, h, ms, 0, 2)
                # The graph already indexes full Refs and marks its hypotheses.
                s.charge(1)
                var vertex = st.index.get(image)
                if not vertex or (st.mark[vertex.value()] & 2) == 0:
                    result = False
                    break
        s.words.shrink(ms)
    st.twin_memo[key] = result
    return result


def _find(mut s: Scratch, mut parent: Dict[Int, Int], x: Int) raises CheckFail -> Int:
    # The root of x, compressing the path to it; one unit per step.
    var root = x
    while True:
        s.charge(1)
        var p = parent.get(root)
        if not p or p.value() == root:
            break
        root = p.value()
    var y = x
    while y != root:
        s.charge(1)
        var p = parent.get(y).or_else(root)
        parent[y] = root
        y = p
    return root


struct _Orbit(Movable):
    # One fixed path's append-only automorphism prefix (Q-3d(5)).
    var parent: Dict[Int, Int]
    var size: Dict[Int, Int]
    var visited: Dict[Int, Bool]
    var on_path: Dict[Int, Bool]
    var initialized: Bool
    var processed: Int
    var bytes: UInt64

    def __init__(out self):
        self.parent = Dict[Int, Int]()
        self.size = Dict[Int, Int]()
        self.visited = Dict[Int, Bool]()
        self.on_path = Dict[Int, Bool]()
        self.initialized = False
        self.processed = 0
        self.bytes = 0


def _orbit_root(mut s: Scratch, mut orbit: _Orbit, x: Int) raises CheckFail -> Int:
    s.charge(1)
    if x not in orbit.parent:
        s.reserve_temporary(96)
        orbit.bytes += 96
        orbit.parent[x] = x
        orbit.size[x] = 1
        orbit.visited[x] = False
    return _find(s, orbit.parent, x)


def _orbit_union(mut s: Scratch, mut orbit: _Orbit, a: Int, b: Int) raises CheckFail:
    var ra = _orbit_root(s, orbit, a)
    var rb = _orbit_root(s, orbit, b)
    if ra == rb:
        return
    var na = orbit.size.get(ra, 1)
    var nb = orbit.size.get(rb, 1)
    if na > nb:
        swap(ra, rb)
    orbit.parent[ra] = rb
    orbit.size[rb] = na + nb
    orbit.visited[rb] = orbit.visited.get(ra, False) or orbit.visited.get(rb, False)


def _in_orbit(mut s: Scratch, st: CanonicalClosure, mut orbit: _Orbit, path: List[Int], y: Int) raises CheckFail -> Bool:
    # The path never changes within a frame. Inspect each new automorphism once,
    # including ineligible maps; only unions fixing the entire path may accumulate.
    if not orbit.initialized:
        for p in path:
            s.charge(1)
            s.reserve_temporary(32)
            orbit.bytes += 32
            orbit.on_path[p] = True
        orbit.initialized = True
    while orbit.processed < len(st.auto_pairs):
        s.charge(1)
        ref pairs = st.auto_pairs[orbit.processed]
        var fixes = True
        for i in range(0, len(pairs), 2):
            s.charge(1)
            if pairs[i] in orbit.on_path:
                fixes = False
                break
        if fixes:
            for i in range(0, len(pairs), 2):
                s.charge(1)
                _orbit_union(s, orbit, pairs[i], pairs[i + 1])
        orbit.processed += 1
    var root = _orbit_root(s, orbit, y)
    return orbit.visited.get(root, False)


def _wide_candidate[V: CheckView](
    v: V, mut s: Scratch, sig: UInt32, st: CanonicalClosure, raw: Ref, nu: List[Int], mut order: List[Ref]
) raises CheckFail -> Ref:
    var reserved = s.temporary_bytes
    try:
        # The candidate with more than `PERMUTED` type variables: `I5(N(θ_ν(raw)))`, `θ_ν` renaming them onto
        # `?0, ?1, ...` in colour order ν, and `order` the original variables in the order of the key's `?0, ?1, ...`.
        var ms = len(s.words)
        s.reserve_temporary(UInt64(len(nu)) * 40)
        var original = Dict[Ref, Ref]()
        for i in range(len(nu)):
            s.charge(1)
            var a = st.verts[nu[i]]
            var q = key_variable(v, s, a, i)
            original[q] = a
            s.words.append(a)
            s.words.append(q)
        var renamed = subst_term_types(v, s, sig, raw, ms, len(nu))
        s.words.shrink(ms)
        var key = statement_key(v, s, sig, renamed)
        order.clear()
        for j in range(key.count):
            s.charge(1)
            var q = s.words[key.order_start + j]
            var found = original.get(q)
            if not found:
                raise fail(RefusalKind.SCOPE, DETAIL_LOCALS)
            order.append(found.value())
        s.words.shrink(key.order_start)
        return key.node
    finally:
        s.temporary_bytes = reserved


def _leaf[V: CheckView](v: V, mut s: Scratch, sig: UInt32, mut st: CanonicalClosure, colour: List[Int], path: List[Int]) raises CheckFail:
    # A leaf: its closure, candidate and order, and the automorphisms to it from earlier leaves with that candidate.
    var pi = _by_colour(s, colour, st.local_v)
    var sigma = _by_colour(s, colour, st.hyp_v)
    var locals = List[UInt32]()
    for x in pi:
        locals.append(_local_of(st, x))
    var hyps = List[Ref]()
    for x in sigma:
        hyps.append(st.verts[x])
    var raw = closure_in_order(v, s, sig, locals, hyps, st.conclusion)
    var nu = List[Int]()
    var order = List[Ref]()
    var cand: Ref
    if st.wide:
        nu = _by_colour(s, colour, st.tvar_v)
        cand = _wide_candidate(v, s, sig, st, raw, nu, order)
    else:
        var key = statement_key(v, s, sig, raw)
        for j in range(key.count):
            order.append(s.words[key.order_start + j])
        s.words.shrink(key.order_start)
        cand = key.node
    var j = len(st.leaf_cand)
    var found = st.cand_index.get(cand)
    if found:
        var c = found.value()
        for a in st.cand_leaves[c]:
            # One unit per pair compared; the stored maps are bounded (MAX_MAP_WORDS).
            s.charge(UInt64(1 + len(pi) + len(sigma) + len(order)))
            var pairs = List[Int]()
            for i in range(len(pi)):
                if st.leaf_pi[a][i] != pi[i]:
                    pairs.append(st.leaf_pi[a][i])
                    pairs.append(pi[i])
            for i in range(len(sigma)):
                if st.leaf_sigma[a][i] != sigma[i]:
                    pairs.append(st.leaf_sigma[a][i])
                    pairs.append(sigma[i])
            if st.wide:
                # θ₂⁻¹∘θ₁: θ₁ sends the earlier leaf's order[i] to ?i, θ₂⁻¹ sends ?i to this leaf's order[i].
                for i in range(len(order)):
                    var x = st.leaf_order[a][i]
                    if x != order[i]:
                        pairs.append(_vid(st, x))
                        pairs.append(_vid(st, order[i]))
            st.map_words += len(pairs) + 2
            if st.map_words > MAX_MAP_WORDS:
                raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
            st.auto_from.append(a)
            st.auto_to.append(j)
            st.auto_pairs.append(pairs^)
        st.cand_leaves[c].append(j)
    else:
        st.cand_index[cand] = len(st.cands)
        st.cands.append(cand)
        st.cand_leaves.append([j])
    st.leaf_path.append(path.copy())
    st.leaf_pi.append(pi^)
    st.leaf_sigma.append(sigma^)
    st.leaf_nu.append(nu^)
    st.leaf_order.append(order^)
    st.leaf_cand.append(cand)


struct _Node(Movable):
    # A search node on the explicit stack: its colouring and path, the target cell's members in T1.6 order with their
    # twin representatives, the children visited so far, the next member to consider, and its trace entry.
    var colour: List[Int]
    var path: List[Int]
    var members: List[Int]
    var rep: List[Int]
    var visited: List[Int]
    var orbit: _Orbit
    var next: Int
    var entry: Int

    def __init__(out self, var colour: List[Int], var path: List[Int], var members: List[Int], var rep: List[Int],
                 entry: Int):
        self.colour = colour^
        self.path = path^
        self.members = members^
        self.rep = rep^
        self.visited = List[Int]()
        self.orbit = _Orbit()
        self.next = 0
        self.entry = entry


def _enter[V: CheckView](v: V, mut s: Scratch, sig: UInt32, mut st: CanonicalClosure, var colour: List[Int],
                         var path: List[Int]) raises CheckFail -> Optional[_Node]:
    # Enter one search node (Definition Q-3d(4) to (6)): a leaf is recorded and gives None; otherwise the node, its
    # cell split into twin classes, to be expanded child by child.
    s.charge(1)
    var cell = _least_cell(s, colour, st.local_v)
    var locals = len(cell) > 0
    if not locals:
        cell = _least_cell(s, colour, st.hyp_v)
    if len(cell) == 0 and st.wide:
        cell = _least_cell(s, colour, st.tvar_v)
    if len(cell) == 0:
        _leaf(v, s, sig, st, colour, path)
        return None
    var members = _t16_order(v, s, st, cell)
    # Twin classes, in T1.6 order; a class's representative is its first member.
    var rep = List[Int](capacity=len(members))
    if locals:
        var firsts = List[Int]()
        for x in members:
            var r = x
            for f in firsts:
                s.charge(1)
                if _twins(v, s, sig, st, f, x):
                    r = f
                    break
            if r == x:
                firsts.append(x)
            rep.append(r)
        if st.trace:
            for f in firsts:
                var cls = List[Int]()
                for i in range(len(members)):
                    if rep[i] == f:
                        cls.append(members[i])
                if len(cls) > 1:
                    var seen = False
                    for c in st.twin_classes:
                        if c == cls:
                            seen = True
                    if not seen:
                        st.twin_classes.append(cls^)
    else:
        for x in members:
            rep.append(x)
    var entry = st.searches
    st.searches += 1
    if st.trace:
        st.search_path.append(path.copy())
        st.search_members.append(members.copy())
        st.search_states.append(List[UInt8]())
    return _Node(colour^, path^, members^, rep^, entry)


def _search[V: CheckView](v: V, mut s: Scratch, sig: UInt32, mut st: CanonicalClosure, var colour: List[Int]) raises CheckFail:
    # The search tree in depth-first order on an explicit stack, so no input nests native calls (G4, G9): a node's
    # children are taken in T1.6 order, each one's subtree completed before the next is considered, since the orbit
    # test reads the automorphisms the earlier subtrees recorded. The depth is the vertices individualized, at most
    # k + n (+ m); past MAX_DEPTH the search is refused LIMIT.
    var reserved = s.temporary_bytes
    try:
        var stack = List[_Node]()
        var root = _enter(v, s, sig, st, colour^, List[Int]())
        if root:
            stack.append(root.take())
        while len(stack) > 0:
            var top = len(stack) - 1
            var i = stack[top].next
            if i >= len(stack[top].members):
                s.temporary_bytes -= stack[top].orbit.bytes
                _ = stack.pop()
                continue
            stack[top].next = i + 1
            var entry = stack[top].entry
            var y = stack[top].members[i]
            if stack[top].rep[i] != y:
                if st.trace:
                    st.search_states[entry].append(TWIN)
                continue
            if len(stack[top].visited) > 0 and _in_orbit(s, st, stack[top].orbit, stack[top].path, y):
                if st.trace:
                    st.search_states[entry].append(ORBIT)
                continue
            if st.trace:
                st.search_states[entry].append(VISITED)
            var orbit_root = _orbit_root(s, stack[top].orbit, y)
            stack[top].orbit.visited[orbit_root] = True
            stack[top].visited.append(y)
            if len(stack) >= MAX_DEPTH:
                raise fail(RefusalKind.LIMIT, DETAIL_BUDGET)
            var child = _individualize(s, st, stack[top].colour, y)
            var path = stack[top].path.copy()
            s.charge(UInt64(1 + len(path)))
            path.append(y)
            var node = _enter(v, s, sig, st, child^, path^)
            if node:
                stack.append(node.take())
    finally:
        s.temporary_bytes = reserved


def canonical_closure[V: CheckView](
    v: V, mut s: Scratch, sig: UInt32, var locals: List[UInt32], var hyps: List[Ref], conclusion: Ref, trace: Bool = False
) raises CheckFail -> CanonicalClosure:
    """Compute `K(s)`, `λ*` and `θ*` for a sequent (Definition Q-3d, Proposition Q-3c).

    The caller has checked that the locals lie on one chain at distinct
    depths and that the hypotheses' closed forms are distinct. Every step is
    charged.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        locals: The locals of `V`, in any order.
        hyps: The hypotheses, distinct and canonical, in any order.
        conclusion: The conclusion, canonical.
        trace: Whether to record the search nodes and twin classes.

    Returns:
        The search, with `key`, `best` and the leaves.

    Raises:
        CheckFail: `SCOPE` for a local outside `V`; `LIMIT`; what the engine raises.
    """
    var st = CanonicalClosure(locals^, hyps^, conclusion, trace)
    _build_graph(v, s, sig, st)
    st.initial = _dense_rank(s, st.lab, st.lab_start)
    st.root = _refine(s, st, st.initial.copy())
    _search(v, s, sig, st, st.root.copy())
    var best = 0
    for j in range(1, len(st.leaf_cand)):
        var c = st.leaf_cand[j]
        if c != st.leaf_cand[best] and compare_refs(v, s, c, st.leaf_cand[best]) < 0:
            best = j
    st.best = best
    st.key = st.leaf_cand[best]
    return st^
