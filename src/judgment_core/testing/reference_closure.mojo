"""An independent computation of the canonical closure `K(s)` of a sequent (Definition Q-3d; ground rule G16).

The closure of the sequents page (docs/content/theory/sequents.md,
Definitions Q-2 and Q-3d, Lemmas Q-2b to Q-2g, Theorems Q-3a and Q-3e) is
computed here afresh, over a term store of this module's own: nodes
`(head, payload, children)` hash-consed by content, with the structural hash
of T1.5 and the structural order of T1.6 (docs/content/spec/termbank.md).
Nothing is shared with the checker or the construction engine. The store
normalizes what renaming and abstraction can disturb: each ACU spine's term
arguments are flattened and sorted by T1.6, duplicates kept (C1.1 step 3);
it has no β-redexes, units or literals to remove, since renaming locals or
type variables and abstracting locals create none (Lemma Q-2c).

`ClosureTerms` holds the store: heads registered in order (their ids are
T1.6's head indices), `LOCAL` rows with their depth, name and type, and
nodes. A local atom's structural hash folds `combine` from 0 over the
`local` head's key, its depth, `fnv1a64` of its name and its type's hash;
T1.6 step 3 reads its depth as payload hash and its name as payload bytes,
and step 5 compares `LOCAL` rows. Under the `weak_hash` build every hash is
0, because `termbank.combine` is.

`canonical_closure` runs the search of Definition Q-3d: the statement graph and its
exact labels, colour refinement and individualization, target cells of
locals, then hypotheses, then (more than six type variables) type
variables, members in T1.6 order, twins of one type, and automorphism
pruning with a map recorded from every earlier leaf with an equal
candidate. A leaf's candidate is `I5(cl_{π,σ}(s))`, or with more than six
type variables `I5(N(θ_ν(cl_{π,σ}(s))))` with `θ_ν` renaming them onto
`?0, ?1, ...` in the leaf's colour order. `K(s)` is the least candidate.

Bounded work (G2, G3): every interning, comparison and refinement round
charges one step, and the search stops with `LIMIT` past `limit` steps.
Each traversal follows a finite DAG with a memo; the search visits at most
`k!·n!` leaves (times `m!` above six type variables).
"""

from std.collections import Dict
from termbank import combine, fnv1a64
from termbank.dag import DagView, HeadId, LocalId, NodeId, PoolId, T_HEAD

comptime KIND_NONE: UInt8 = 0
"""A head without payload."""
comptime KIND_IMMEDIATE: UInt8 = 1
"""A head with an immediate payload."""
comptime KIND_POOLED: UInt8 = 2
"""A head with a pooled payload: bytes."""
comptime _STAR: UInt64 = UInt64(1) << 32
comptime _THETA: UInt64 = (UInt64(1) << 32) + 1


def _sign_u(a: UInt64, b: UInt64) -> Int:
    if a < b:
        return -1
    if a > b:
        return 1
    return 0


def _sign_i(a: Int, b: Int) -> Int:
    if a < b:
        return -1
    if a > b:
        return 1
    return 0


def _bytes_cmp(a: List[UInt8], b: List[UInt8]) -> Int:
    # Unsigned bytes, the first difference decides, a proper prefix first.
    var n = min(len(a), len(b))
    for i in range(n):
        if a[i] != b[i]:
            return -1 if a[i] < b[i] else 1
    return _sign_i(len(a), len(b))


def _key_cmp(a: List[UInt64], b: List[UInt64]) -> Int:
    var n = min(len(a), len(b))
    for i in range(n):
        if a[i] != b[i]:
            return -1 if a[i] < b[i] else 1
    return _sign_i(len(a), len(b))


def _push_bytes(mut key: List[UInt64], b: List[UInt8]):
    # Bytes inside a key: each byte plus one, then 0, so a proper prefix sorts first.
    for x in b:
        key.append(UInt64(x) + 1)
    key.append(0)


def _dense_rank(keys: List[List[UInt64]]) -> List[Int]:
    """The dense rank of each key: the number of distinct keys below it."""
    var n = len(keys)
    var idx = List[Int]()
    for i in range(n):
        idx.append(i)
    # Merge sort of the indices by key.
    var width = 1
    var tmp = List[Int]()
    for i in range(n):
        tmp.append(i)
    while width < n:
        var lo = 0
        while lo < n:
            var mid = min(lo + width, n)
            var hi = min(lo + 2 * width, n)
            var i = lo
            var j = mid
            var k = lo
            while i < mid and j < hi:
                if _key_cmp(keys[idx[j]], keys[idx[i]]) < 0:
                    tmp[k] = idx[j]
                    j += 1
                else:
                    tmp[k] = idx[i]
                    i += 1
                k += 1
            while i < mid:
                tmp[k] = idx[i]
                i += 1
                k += 1
            while j < hi:
                tmp[k] = idx[j]
                j += 1
                k += 1
            lo = hi
        for q in range(n):
            idx[q] = tmp[q]
        width *= 2
    var out = List[Int]()
    for _ in range(n):
        out.append(0)
    var rank = -1
    for q in range(n):
        if q == 0 or _key_cmp(keys[idx[q]], keys[idx[q - 1]]) != 0:
            rank += 1
        out[idx[q]] = rank
    return out^


def _distinct(c: List[Int]) -> Int:
    var top = -1
    for x in c:
        if x > top:
            top = x
    return top + 1


struct ClosureTerms(Movable):
    """A hash-consed term store with T1.5 hashes, the T1.6 order and ACU normalization."""

    var h_name: List[List[UInt8]]
    """Each head's name."""
    var h_key: List[UInt64]
    """Each head's key, `fnv1a64` of its name."""
    var h_kind: List[UInt8]
    """Each head's payload kind."""
    var h_binder: List[Int]
    """Variables each head binds over its last child."""
    var h_ntype: List[Int]
    """Each head's count of type arguments, which come first."""
    var h_acu: List[Bool]
    """Whether each head's term arguments form an ACU spine when there are two or more."""
    var bvar: Int
    """The bound-variable head, or -1."""
    var local: Int
    """The local head, or -1."""
    var tvar: Int
    """The type-variable head, or -1."""
    var lam: Int
    """The λ head, or -1."""
    var forall_: Int
    """The head of `forall`, or -1."""
    var imp: Int
    """The head of `imp`, or -1."""
    var n_head: List[Int]
    """Each node's head."""
    var n_imm: List[UInt64]
    """Each node's immediate payload: its `LOCAL` row for a local atom, the value for an immediate head, else 0."""
    var n_bytes: List[List[UInt8]]
    """Each node's pooled payload bytes (empty under other kinds)."""
    var n_start: List[Int]
    """Where each node's children start in `kids`."""
    var n_count: List[Int]
    """Each node's count of children."""
    var kids: List[Int]
    """The children of all nodes, each node's a run of `n_count` from `n_start`."""
    var n_hash: List[UInt64]
    """Each node's T1.5 hash."""
    var n_local: List[Bool]
    """Whether each node mentions a local atom."""
    var n_bvar: List[Bool]
    """Whether each node mentions a bound variable."""
    var index: Dict[String, Int]
    """Each node by its key (head, payload, bytes, children): the hash-consing index."""
    var l_depth: List[UInt64]
    """Each `LOCAL` row's binding depth."""
    var l_name: List[List[UInt8]]
    """Each `LOCAL` row's name."""
    var l_type: List[Int]
    """Each `LOCAL` row's type node."""
    var norms: Dict[Int, Int]
    """Each normalized node's canonical form (`normalize`), canonical forms mapping to themselves."""
    var steps: Int
    """Steps charged so far."""
    var limit: Int
    """The step allowance: past it, work raises `LIMIT`."""

    def __init__(out self, limit: Int = 1 << 30):
        """An empty store.

        Args:
            limit: The step allowance.
        """
        self.h_name = List[List[UInt8]]()
        self.h_key = List[UInt64]()
        self.h_kind = List[UInt8]()
        self.h_binder = List[Int]()
        self.h_ntype = List[Int]()
        self.h_acu = List[Bool]()
        self.bvar = -1
        self.local = -1
        self.tvar = -1
        self.lam = -1
        self.forall_ = -1
        self.imp = -1
        self.n_head = List[Int]()
        self.n_imm = List[UInt64]()
        self.n_bytes = List[List[UInt8]]()
        self.n_start = List[Int]()
        self.n_count = List[Int]()
        self.kids = List[Int]()
        self.n_hash = List[UInt64]()
        self.n_local = List[Bool]()
        self.n_bvar = List[Bool]()
        self.index = Dict[String, Int]()
        self.l_depth = List[UInt64]()
        self.l_name = List[List[UInt8]]()
        self.l_type = List[Int]()
        self.norms = Dict[Int, Int]()
        self.steps = 0
        self.limit = limit

    def tick(mut self) raises:
        """Charge one step.

        Raises:
            `LIMIT` past the allowance.
        """
        self.steps += 1
        if self.steps > self.limit:
            raise Error("LIMIT: the reference closure's step allowance is exhausted")

    # ------------------------------------------------------------------ heads, locals, nodes

    def add_head(mut self, name: List[UInt8], kind: UInt8, binder: Int, ntype: Int, acu: Bool) -> Int:
        """Register the next head.

        Args:
            name: Its name.
            kind: Its payload kind.
            binder: Variables it binds over its last child.
            ntype: Its count of type arguments.
            acu: Whether its term arguments form an ACU spine.

        Returns:
            Its id, its registration index.
        """
        self.h_name.append(name.copy())
        self.h_key.append(fnv1a64(Span(name)))
        self.h_kind.append(kind)
        self.h_binder.append(binder)
        self.h_ntype.append(ntype)
        self.h_acu.append(acu)
        return len(self.h_name) - 1

    def add_local(mut self, depth: UInt64, name: List[UInt8], type_: Int) -> Int:
        """Add a `LOCAL` row.

        Args:
            depth: Its binding depth.
            name: Its name.
            type_: Its type node.

        Returns:
            Its row index, the payload of its atom.
        """
        self.l_depth.append(depth)
        self.l_name.append(name.copy())
        self.l_type.append(type_)
        return len(self.l_depth) - 1

    def atom(mut self, row: Int) raises -> Int:
        """The local atom of a `LOCAL` row.

        Args:
            row: The row.

        Returns:
            Its node.

        Raises:
            `LIMIT` past the step allowance.
        """
        return self.node(self.local, UInt64(row), List[UInt8](), List[Int]())

    def node(mut self, head: Int, value: UInt64, data: List[UInt8], ks: List[Int]) raises -> Int:
        """The node with this content, interned as given (no normalization).

        Args:
            head: Its head.
            value: Its immediate payload (0 under other kinds; the row of a local atom).
            data: Its pooled bytes (empty under other kinds).
            ks: Its children.

        Returns:
            The node.

        Raises:
            `LIMIT` past the step allowance.
        """
        self.tick()
        var key = String(head, "|", value, "|")
        for b in data:
            key += String(Int(b), ",")
        key += "|"
        for k in ks:
            key += String(k, ",")
        var found = self.index.get(key)
        if found:
            return found.value()
        var n = len(self.n_head)
        self.n_head.append(head)
        self.n_imm.append(value)
        self.n_bytes.append(data.copy())
        self.n_start.append(len(self.kids))
        self.n_count.append(len(ks))
        var has_local = head == self.local
        var has_bvar = head == self.bvar
        for k in ks:
            self.kids.append(k)
            has_local = has_local or self.n_local[k]
            has_bvar = has_bvar or self.n_bvar[k]
        self.n_local.append(has_local)
        self.n_bvar.append(has_bvar)
        var h: UInt64 = 0
        if head == self.local:
            var row = Int(value)
            h = combine(h, self.h_key[head])
            h = combine(h, self.l_depth[row])
            h = combine(h, fnv1a64(Span(self.l_name[row])))
            h = combine(h, self.n_hash[self.l_type[row]])
        else:
            h = combine(h, self.h_key[head])
            h = combine(h, self.payload_hash(n))
            h = combine(h, UInt64(len(ks)))
            for k in ks:
                h = combine(h, self.n_hash[k])
        self.n_hash.append(h)
        self.index[key] = n
        return n

    def kid(self, n: Int, i: Int) -> Int:
        """A node's child.

        Args:
            n: The node.
            i: The position.

        Returns:
            The child.
        """
        return self.kids[self.n_start[n] + i]

    def kid_list(self, n: Int) -> List[Int]:
        """A node's children.

        Args:
            n: The node.

        Returns:
            Its children in order.
        """
        var out = List[Int]()
        for i in range(self.n_count[n]):
            out.append(self.kids[self.n_start[n] + i])
        return out^

    def payload_hash(self, n: Int) -> UInt64:
        """T1.6's payload hash: a local's depth, an immediate payload, `fnv1a64` of pooled bytes, or 0.

        Args:
            n: The node.

        Returns:
            Its payload hash.
        """
        var head = self.n_head[n]
        if head == self.local:
            return self.l_depth[Int(self.n_imm[n])]
        if self.h_kind[head] == KIND_IMMEDIATE:
            return self.n_imm[n]
        if self.h_kind[head] == KIND_POOLED:
            return fnv1a64(Span(self.n_bytes[n]))
        return 0

    def pooled(self, n: Int) -> List[UInt8]:
        """T1.6's payload bytes: a local's name, pooled bytes, or none.

        Args:
            n: The node.

        Returns:
            Its payload bytes.
        """
        var head = self.n_head[n]
        if head == self.local:
            return self.l_name[Int(self.n_imm[n])].copy()
        if self.h_kind[head] == KIND_POOLED:
            return self.n_bytes[n].copy()
        return List[UInt8]()

    def is_local(self, n: Int) -> Bool:
        """Whether a node is a local atom.

        Args:
            n: The node.

        Returns:
            Whether it is.
        """
        return self.n_head[n] == self.local

    def is_tvar(self, n: Int) -> Bool:
        """Whether a node is a type variable.

        Args:
            n: The node.

        Returns:
            Whether it is.
        """
        return self.n_head[n] == self.tvar

    def local_row(self, n: Int) -> Int:
        """The `LOCAL` row of a local atom.

        Args:
            n: The atom.

        Returns:
            Its row.
        """
        return Int(self.n_imm[n])

    def is_spine(self, n: Int) -> Bool:
        """Whether a node is an ACU spine: an ACU head with two or more term arguments.

        Args:
            n: The node.

        Returns:
            Whether it is.
        """
        var head = self.n_head[n]
        return self.h_acu[head] and self.n_count[n] - self.h_ntype[head] >= 2

    # ------------------------------------------------------------------ T1.6

    def compare(mut self, a: Int, b: Int) raises -> Int:
        """The structural order (T1.6): -1, 0 or 1.

        Args:
            a: A node.
            b: A node.

        Returns:
            Their order.

        Raises:
            `LIMIT` past the step allowance.
        """
        if a == b:
            return 0
        self.tick()
        var c = _sign_u(self.n_hash[a], self.n_hash[b])
        if c != 0:
            return c
        var ha = self.n_head[a]
        var hb = self.n_head[b]
        c = _sign_u(self.h_key[ha], self.h_key[hb])
        if c != 0:
            return c
        c = _bytes_cmp(self.h_name[ha], self.h_name[hb])
        if c != 0:
            return c
        c = _sign_u(self.payload_hash(a), self.payload_hash(b))
        if c != 0:
            return c
        c = _bytes_cmp(self.pooled(a), self.pooled(b))
        if c != 0:
            return c
        c = _sign_i(self.n_count[a], self.n_count[b])
        if c != 0:
            return c
        for i in range(self.n_count[a]):
            c = self.compare(self.kid(a, i), self.kid(b, i))
            if c != 0:
                return c
        if ha != hb:
            return _sign_i(ha, hb)
        if ha == self.local and self.n_imm[a] != self.n_imm[b]:
            return _sign_u(self.n_imm[a], self.n_imm[b])
        raise Error("INTERNAL: two nodes of the reference closure's store with equal content")

    def sort(mut self, mut xs: List[Int]) raises:
        """Sort nodes by T1.6, stable (insertion).

        Args:
            xs: The nodes.

        Raises:
            `LIMIT` past the step allowance.
        """
        for i in range(1, len(xs)):
            var j = i
            while j > 0 and self.compare(xs[j], xs[j - 1]) < 0:
                var t = xs[j]
                xs[j] = xs[j - 1]
                xs[j - 1] = t
                j -= 1

    # ------------------------------------------------------------------ canonical forms

    def spine(mut self, head: Int, ks: List[Int]) raises -> Int:
        """A node over these children, an ACU spine flattened and sorted (C1.1 step 3).

        Args:
            head: The head.
            ks: The children, canonical.

        Returns:
            The canonical node.

        Raises:
            `LIMIT` past the step allowance.
        """
        var nt = self.h_ntype[head]
        if not self.h_acu[head] or len(ks) - nt < 2:
            return self.node(head, 0, List[UInt8](), ks)
        var out = List[Int]()
        for i in range(nt):
            out.append(ks[i])
        var terms = List[Int]()
        for i in range(nt, len(ks)):
            var t = ks[i]
            var same = self.n_head[t] == head and self.is_spine(t)
            if same:
                for q in range(nt):
                    if self.kid(t, q) != ks[q]:
                        same = False
            if same:
                for q in range(nt, self.n_count[t]):
                    terms.append(self.kid(t, q))
            else:
                terms.append(t)
        self.sort(terms)
        for t in terms:
            out.append(t)
        return self.node(head, 0, List[UInt8](), out)

    def normalize(mut self, n: Int) raises -> Int:
        """N(n) for the terms of this store: every ACU spine re-flattened and re-sorted, bottom-up.

        Args:
            n: The node.

        Returns:
            Its canonical form.

        Raises:
            `LIMIT` past the step allowance.
        """
        var got = self.norms.get(n)
        if got:
            return got.value()
        var ks = List[Int]()
        for i in range(self.n_count[n]):
            ks.append(self.normalize(self.kid(n, i)))
        var head = self.n_head[n]
        var r: Int
        if self.h_acu[head]:
            r = self.spine(head, ks)
        else:
            r = self.node(head, self.n_imm[n], self.n_bytes[n].copy(), ks)
        self.norms[n] = r
        self.norms[r] = r
        return r

    def replace(mut self, n: Int, atoms: Dict[Int, Int], mut memo: Dict[Int, Int]) raises -> Int:
        """`n` with each atom in `atoms` replaced, without normalizing.

        Args:
            n: The node.
            atoms: Atom nodes to their replacements.
            memo: The traversal's memo.

        Returns:
            The rebuilt node.

        Raises:
            `LIMIT` past the step allowance.
        """
        var got = memo.get(n)
        if got:
            return got.value()
        var hit = atoms.get(n)
        var r: Int
        if hit:
            r = hit.value()
        elif self.n_count[n] == 0:
            r = n
        else:
            var ks = List[Int]()
            for i in range(self.n_count[n]):
                ks.append(self.replace(self.kid(n, i), atoms, memo))
            r = self.node(self.n_head[n], self.n_imm[n], self.n_bytes[n].copy(), ks)
        memo[n] = r
        return r

    def rename(mut self, n: Int, atoms: Dict[Int, Int]) raises -> Int:
        """N(n[ρ]) or N(θ(n)) for a map of local atoms or type variables.

        Args:
            n: The node.
            atoms: Atom nodes to their replacements.

        Returns:
            The canonical renamed node.

        Raises:
            `LIMIT` past the step allowance.
        """
        var memo = Dict[Int, Int]()
        return self.normalize(self.replace(n, atoms, memo))

    def abstract(mut self, n: Int, order: List[Int], d: Int, mut memo: Dict[String, Int]) raises -> Int:
        """Abstraction abs^d_π n: the i-th local of π (from 1) by #(d + k − i), a loose #j ≥ d by #(j + k).

        Args:
            n: The node.
            order: π, local atoms.
            d: The binder depth.
            memo: The traversal's memo.

        Returns:
            The abstracted node, not normalized.

        Raises:
            `LIMIT` past the step allowance.
        """
        if not self.n_local[n] and not self.n_bvar[n]:
            return n
        var key = String(n, ":", d)
        var got = memo.get(key)
        if got:
            return got.value()
        var k = len(order)
        var head = self.n_head[n]
        var r: Int
        if head == self.local:
            var i = -1
            for q in range(k):
                if order[q] == n:
                    i = q + 1
            if i < 0:
                raise Error("SCOPE: a local outside V")
            r = self.node(self.bvar, UInt64(d + k - i), List[UInt8](), List[Int]())
        elif head == self.bvar:
            var j = Int(self.n_imm[n])
            r = self.node(self.bvar, UInt64(j + k), List[UInt8](), List[Int]()) if j >= d else n
        else:
            var ks = List[Int]()
            var last = self.n_count[n] - 1
            for i in range(self.n_count[n]):
                ks.append(self.abstract(self.kid(n, i), order, d + (self.h_binder[head] if i == last else 0), memo))
            r = self.node(head, self.n_imm[n], self.n_bytes[n].copy(), ks)
        memo[key] = r
        return r

    def tvars(mut self, n: Int) -> List[Int]:
        """Type variables in order of first occurrence, left to right (Definition S-3); a local's type after it.

        Args:
            n: The node.

        Returns:
            The type-variable nodes.
        """
        var out = List[Int]()
        var seen = Dict[Int, Bool]()
        var stack: List[Int] = [n]
        while len(stack) > 0:
            var x = stack.pop()
            if x in seen:
                continue
            seen[x] = True
            if self.n_head[x] == self.tvar:
                out.append(x)
                continue
            var ks = List[Int]()
            if self.n_head[x] == self.local:
                ks.append(self.l_type[Int(self.n_imm[x])])
            for i in range(self.n_count[x]):
                ks.append(self.kid(x, i))
            for i in range(len(ks) - 1, -1, -1):
                stack.append(ks[i])
        return out^

    def question(mut self, i: Int, like: Int) raises -> Int:
        """The type variable `?i` of the sort of `like`.

        Args:
            i: Its index.
            like: A type variable whose class atoms it takes.

        Returns:
            The node.

        Raises:
            `LIMIT` past the step allowance.
        """
        var name = String("?", i)
        var data = List[UInt8]()
        for b in name.as_bytes():
            data.append(b)
        return self.node(self.tvar, 0, data, self.kid_list(like))

    def statement_key(mut self, t: Int, mut order: List[Int]) raises -> Int:
        """I5(t) (Definition I-5), with `order` set to the type variables in the order of `?0, ?1, ...`.

        For one to six type variables, the least renaming in T1.6, the first
        permutation in lexicographic order of first-occurrence indices when
        several give it; for more, the first-occurrence renaming.

        Args:
            t: A closed statement.
            order: Set to the renaming's order.

        Returns:
            Its key.

        Raises:
            `LIMIT` past the step allowance.
        """
        var alphas = self.tvars(t)
        var m = len(alphas)
        order = List[Int]()
        if m == 0:
            return t
        var perm = List[Int]()
        for i in range(m):
            perm.append(i)
        var best = -1
        while True:
            var atoms = Dict[Int, Int]()
            for i in range(m):
                var a = alphas[perm[i]]
                atoms[a] = self.question(i, a)
            var cand = self.rename(t, atoms)
            if best < 0 or self.compare(cand, best) < 0:
                best = cand
                order = List[Int]()
                for i in range(m):
                    order.append(alphas[perm[i]])
            if m > 6 or not _next_permutation(perm):
                break
        return best

    def closure(mut self, phi: Int, pi: List[Int], sigma: List[Int]) raises -> Int:
        """The closure cl_{π,σ}(s): `F_π(abs_π(A₁ → ⋯ → A_n → φ))`, normalized.

        Args:
            phi: The conclusion.
            pi: The locals in order.
            sigma: The hypotheses in order.

        Returns:
            The closure.

        Raises:
            `LIMIT` past the step allowance.
        """
        var body = phi
        for i in range(len(sigma) - 1, -1, -1):
            body = self.node(self.imp, 0, List[UInt8](), [sigma[i], body])
        var memo = Dict[String, Int]()
        body = self.abstract(body, pi, 0, memo)
        for i in range(len(pi) - 1, -1, -1):
            var ty = self.l_type[self.local_row(pi[i])]
            var lam = self.node(self.lam, 0, List[UInt8](), [ty, body])
            body = self.node(self.forall_, 0, List[UInt8](), [ty, lam])
        return self.normalize(body)

    def binding_order(mut self, locals: List[Int]) raises -> List[Int]:
        """The locals by binding depth, shallowest first; two at one depth refuse with `SCOPE` (Proposition Q-3c).

        Args:
            locals: Local atoms.

        Returns:
            π_b.

        Raises:
            `LIMIT` past the step allowance.
        """
        var out = locals.copy()
        for i in range(1, len(out)):
            var j = i
            while j > 0 and self.l_depth[self.local_row(out[j])] < self.l_depth[self.local_row(out[j - 1])]:
                self.tick()
                var t = out[j]
                out[j] = out[j - 1]
                out[j - 1] = t
                j -= 1
        for i in range(1, len(out)):
            if self.l_depth[self.local_row(out[i])] == self.l_depth[self.local_row(out[i - 1])]:
                raise Error("SCOPE: two locals of V at one depth")
        return out^

    def row_closure(mut self, locals: List[Int], hyps: List[Int], phi: Int) raises -> Int:
        """The row closure cl_r(s): binding order, hypotheses by the T1.6 order of their closed forms (7.1).

        Args:
            locals: V.
            hyps: Γ.
            phi: φ.

        Returns:
            The row closure.

        Raises:
            `SCOPE` for two locals at one depth, `MISMATCH` for two hypotheses with one closed form.
        """
        var pi = self.binding_order(locals)
        var forms = List[Int]()
        var memo = Dict[String, Int]()
        for h in hyps:
            forms.append(self.normalize(self.abstract(h, pi, 0, memo)))
        var idx = List[Int]()
        for i in range(len(hyps)):
            idx.append(i)
        for i in range(1, len(idx)):
            var j = i
            while j > 0 and self.compare(forms[idx[j]], forms[idx[j - 1]]) < 0:
                var t = idx[j]
                idx[j] = idx[j - 1]
                idx[j - 1] = t
                j -= 1
        for i in range(1, len(idx)):
            if forms[idx[i]] == forms[idx[i - 1]]:
                raise Error("MISMATCH: two hypotheses with one closed form")
        var sigma = List[Int]()
        for i in idx:
            sigma.append(hyps[i])
        return self.closure(phi, pi, sigma)


def _next_permutation(mut p: List[Int]) -> Bool:
    # The next permutation in lexicographic order; False after the last.
    var n = len(p)
    var i = n - 2
    while i >= 0 and p[i] >= p[i + 1]:
        i -= 1
    if i < 0:
        return False
    var j = n - 1
    while p[j] <= p[i]:
        j -= 1
    var t = p[i]
    p[i] = p[j]
    p[j] = t
    var lo = i + 1
    var hi = n - 1
    while lo < hi:
        t = p[lo]
        p[lo] = p[hi]
        p[hi] = t
        lo += 1
        hi -= 1
    return True


struct ClosureResult(Movable):
    """What the search found: `K`, λ*, θ*, and every visited leaf."""

    var key: Int
    """K(s), a node of the store."""
    var best: Int
    """λ*: the index of the first visited leaf whose candidate is K."""
    var pi: List[Int]
    """π*."""
    var sigma: List[Int]
    """σ*."""
    var theta: List[Int]
    """θ*: the statement's type variables in the order of `?0, ?1, ...` in K."""
    var leaf_pi: List[List[Int]]
    """Each visited leaf's π, in visiting order."""
    var leaf_sigma: List[List[Int]]
    """Each visited leaf's σ."""
    var leaf_nu: List[List[Int]]
    """Each visited leaf's ν: its type variables in colour order, empty for six or fewer."""
    var leaf_candidate: List[Int]
    """Each visited leaf's candidate."""
    var autos: Int
    """The number of recorded automorphisms."""
    var nodes: Int
    """The number of search nodes that were not leaves."""

    def __init__(out self):
        """An empty result."""
        self.key = -1
        self.best = -1
        self.pi = List[Int]()
        self.sigma = List[Int]()
        self.theta = List[Int]()
        self.leaf_pi = List[List[Int]]()
        self.leaf_sigma = List[List[Int]]()
        self.leaf_nu = List[List[Int]]()
        self.leaf_candidate = List[Int]()
        self.autos = 0
        self.nodes = 0


struct _Search(Movable):
    # The statement graph (Definition Q-3d, item 1) of one sequent and the search's state.
    var verts: List[Int]
    var vindex: Dict[Int, Int]
    var out_label: List[List[UInt64]]
    var out_to: List[List[Int]]
    var in_from: List[List[Int]]
    var in_label: List[List[UInt64]]
    var labels: List[List[UInt64]]
    var locals: List[Int]
    var hyps: List[Int]
    var wide: List[Int]
    var phi: Int
    var twin_memo: Dict[String, Bool]
    var auto_from: List[List[Int]]
    var auto_to: List[List[Int]]
    var first_with: Dict[Int, List[Int]]
    var leaf_order: List[List[Int]]

    def __init__(out self):
        self.verts = List[Int]()
        self.vindex = Dict[Int, Int]()
        self.out_label = List[List[UInt64]]()
        self.out_to = List[List[Int]]()
        self.in_from = List[List[Int]]()
        self.in_label = List[List[UInt64]]()
        self.labels = List[List[UInt64]]()
        self.locals = List[Int]()
        self.hyps = List[Int]()
        self.wide = List[Int]()
        self.phi = -1
        self.twin_memo = Dict[String, Bool]()
        self.auto_from = List[List[Int]]()
        self.auto_to = List[List[Int]]()
        self.first_with = Dict[Int, List[Int]]()
        self.leaf_order = List[List[Int]]()


def _build_graph(mut t: ClosureTerms, mut g: _Search, locals: List[Int], hyps: List[Int], phi: Int) raises:
    # Vertices: the parts' nodes and descendants, V's atoms and their types' nodes; edges, marks, labels.
    var roots = List[Int]()
    roots.append(phi)
    for h in hyps:
        roots.append(h)
    for l in locals:
        roots.append(l)
    var seen = Dict[Int, Bool]()
    var stack = List[Int]()
    for i in range(len(roots) - 1, -1, -1):
        stack.append(roots[i])
    var found = List[Int]()
    while len(stack) > 0:
        var v = stack.pop()
        if v in seen:
            continue
        seen[v] = True
        t.tick()
        found.append(v)
        if t.is_local(v):
            stack.append(t.l_type[t.local_row(v)])
        else:
            for i in range(t.n_count[v]):
                stack.append(t.kid(v, i))
    # Vertices by node id.
    for i in range(1, len(found)):
        var j = i
        while j > 0 and found[j] < found[j - 1]:
            var x = found[j]
            found[j] = found[j - 1]
            found[j - 1] = x
            j -= 1
    for i in range(len(found)):
        g.verts.append(found[i])
        g.vindex[found[i]] = i
        g.in_from.append(List[Int]())
        g.in_label.append(List[UInt64]())
    for i in range(len(g.verts)):
        var v = g.verts[i]
        var labels = List[UInt64]()
        var to = List[Int]()
        if t.is_local(v):
            labels.append(_THETA)
            to.append(g.vindex[t.l_type[t.local_row(v)]])
        else:
            var nt = t.h_ntype[t.n_head[v]]
            var spine = t.is_spine(v)
            for q in range(t.n_count[v]):
                labels.append(_STAR if spine and q >= nt else UInt64(q))
                to.append(g.vindex[t.kid(v, q)])
        for q in range(len(to)):
            g.in_from[to[q]].append(i)
            g.in_label[to[q]].append(labels[q])
        g.out_label.append(labels^)
        g.out_to.append(to^)
    for l in locals:
        g.locals.append(g.vindex[l])
    for h in hyps:
        g.hyps.append(g.vindex[h])
    g.phi = g.vindex[phi]
    var tv = List[Int]()
    for i in range(len(g.verts)):
        if t.is_tvar(g.verts[i]):
            tv.append(i)
    if len(tv) > 6:
        g.wide = tv^
    for i in range(len(g.verts)):
        var v = g.verts[i]
        var mark: UInt64 = 0
        if i == g.phi:
            mark |= 1
        for h in g.hyps:
            if h == i:
                mark |= 2
        var key = List[UInt64]()
        key.append(mark)
        var is_v_local = False
        for l in g.locals:
            if l == i:
                is_v_local = True
        if is_v_local:
            key.append(0)
        elif t.is_tvar(v):
            key.append(1)
            key.append(UInt64(t.n_count[v]))
        else:
            var head = t.n_head[v]
            key.append(2)
            key.append(t.h_key[head])
            _push_bytes(key, t.h_name[head])
            if t.h_kind[head] == KIND_IMMEDIATE:
                key.append(0)
                key.append(t.n_imm[v])
            elif t.h_kind[head] == KIND_POOLED:
                key.append(1)
                _push_bytes(key, t.n_bytes[v])
            else:
                key.append(2)
            key.append(UInt64(t.n_count[v]))
        g.labels.append(key^)


def _refine(mut t: ClosureTerms, g: _Search, var colour: List[Int]) raises -> List[Int]:
    # Rounds of Definition Q-3d, item 3, until a round makes no new colour.
    while True:
        t.tick()
        var keys = List[List[UInt64]]()
        for i in range(len(g.verts)):
            var key = List[UInt64]()
            key.append(UInt64(colour[i]))
            # D: non-⊛ out-edges in position order, θ last (a local's only edge).
            for q in range(len(g.out_to[i])):
                if g.out_label[i][q] != _STAR:
                    key.append(1)
                    key.append(g.out_label[i][q])
                    key.append(UInt64(colour[g.out_to[i][q]]))
            key.append(0)
            # M: the multiset of ⊛ children's colours.
            var m = List[UInt64]()
            for q in range(len(g.out_to[i])):
                if g.out_label[i][q] == _STAR:
                    m.append(UInt64(colour[g.out_to[i][q]]))
            _sort_u(m)
            for x in m:
                key.append(1)
                key.append(x)
            key.append(0)
            # U: the multiset of (parent's colour, label) over in-edges.
            var u = List[List[UInt64]]()
            for q in range(len(g.in_from[i])):
                u.append([UInt64(colour[g.in_from[i][q]]), g.in_label[i][q]])
            _sort_pairs(u)
            for p in u:
                key.append(1)
                key.append(p[0])
                key.append(p[1])
            key.append(0)
            keys.append(key^)
        var new = _dense_rank(keys)
        if _distinct(new) == _distinct(colour):
            return new^
        colour = new^


def _sort_u(mut xs: List[UInt64]):
    for i in range(1, len(xs)):
        var j = i
        while j > 0 and xs[j] < xs[j - 1]:
            var t = xs[j]
            xs[j] = xs[j - 1]
            xs[j - 1] = t
            j -= 1


def _sort_pairs(mut xs: List[List[UInt64]]):
    for i in range(1, len(xs)):
        var j = i
        while j > 0 and _key_cmp(xs[j], xs[j - 1]) < 0:
            var t = xs[j].copy()
            xs[j] = xs[j - 1].copy()
            xs[j - 1] = t^
            j -= 1


def _individualize(mut t: ClosureTerms, g: _Search, colour: List[Int], x: Int) raises -> List[Int]:
    var keys = List[List[UInt64]]()
    var cell = colour[x]
    for i in range(len(g.verts)):
        var b: UInt64 = 1 if colour[i] == cell and i != x else 0
        keys.append([UInt64(colour[i]), b])
    return _refine(t, g, _dense_rank(keys))


def _by_colour(group: List[Int], colour: List[Int]) -> List[Int]:
    var out = group.copy()
    for i in range(1, len(out)):
        var j = i
        while j > 0 and colour[out[j]] < colour[out[j - 1]]:
            var x = out[j]
            out[j] = out[j - 1]
            out[j - 1] = x
            j -= 1
    return out^


def _twins(mut t: ClosureTerms, mut g: _Search, hyps: List[Int], phi: Int, a: Int, b: Int) raises -> Bool:
    # τ_a = τ_b and the transposition (a b) maps the sequent to itself.
    var key = String(min(a, b), ":", max(a, b))
    var got = g.twin_memo.get(key)
    if got:
        return got.value()
    var va = g.verts[a]
    var vb = g.verts[b]
    var same = t.l_type[t.local_row(va)] == t.l_type[t.local_row(vb)]
    if same:
        var atoms = Dict[Int, Int]()
        atoms[va] = vb
        atoms[vb] = va
        if t.rename(phi, atoms) != phi:
            same = False
        else:
            for h in hyps:
                var img = t.rename(h, atoms)
                var hit = False
                for h2 in hyps:
                    if h2 == img:
                        hit = True
                if not hit:
                    same = False
    g.twin_memo[key] = same
    return same


def _find(parent: Dict[Int, Int], x: Int) raises -> Int:
    var y = x
    while True:
        var p = parent.get(y)
        if not p or p.value() == y:
            return y
        y = p.value()


def _in_orbit(g: _Search, path: List[Int], visited: List[Int], y: Int) raises -> Bool:
    # y lies in the orbit of a visited member under the recorded maps that fix every vertex of the path.
    var parent = Dict[Int, Int]()
    for a in range(len(g.auto_from)):
        var fixes = True
        for p in path:
            for q in range(len(g.auto_from[a])):
                if g.auto_from[a][q] == p and g.auto_to[a][q] != p:
                    fixes = False
        if not fixes:
            continue
        for q in range(len(g.auto_from[a])):
            var ra = _find(parent, g.auto_from[a][q])
            var rb = _find(parent, g.auto_to[a][q])
            if ra != rb:
                parent[ra] = rb
    var ry = _find(parent, y)
    for v in visited:
        if _find(parent, v) == ry:
            return True
    return False


def _search(mut t: ClosureTerms, mut g: _Search, mut r: ClosureResult, hyps: List[Int], phi: Int, prune: Bool,
            colour: List[Int], path: List[Int]) raises:
    t.tick()
    # The target cell: locals, then hypotheses, then (m > 6) type variables.
    var members = List[Int]()
    var is_locals = False
    var groups = List[List[Int]]()
    groups.append(g.locals.copy())
    groups.append(g.hyps.copy())
    groups.append(g.wide.copy())
    for gi in range(3):
        var best_colour = -1
        for v in groups[gi]:
            var n = 0
            for w in groups[gi]:
                if colour[w] == colour[v]:
                    n += 1
            if n > 1 and (best_colour < 0 or colour[v] < best_colour):
                best_colour = colour[v]
        if best_colour >= 0:
            for v in groups[gi]:
                if colour[v] == best_colour:
                    members.append(v)
            is_locals = gi == 0
            break
    if len(members) == 0:
        _leaf(t, g, r, colour, path, prune)
        return
    r.nodes += 1
    # Members in T1.6 order of their nodes.
    for i in range(1, len(members)):
        var j = i
        while j > 0 and t.compare(g.verts[members[j]], g.verts[members[j - 1]]) < 0:
            var x = members[j]
            members[j] = members[j - 1]
            members[j - 1] = x
            j -= 1
    var rep = List[Int]()
    for i in range(len(members)):
        rep.append(members[i])
        if is_locals:
            for q in range(i):
                if rep[q] == members[q] and _twins(t, g, hyps, phi, members[q], members[i]):
                    rep[i] = members[q]
                    break
    var visited = List[Int]()
    for i in range(len(members)):
        var y = members[i]
        if rep[i] != y:
            continue
        if prune and len(visited) > 0 and _in_orbit(g, path, visited, y):
            continue
        visited.append(y)
        var next_path = path.copy()
        next_path.append(y)
        _search(t, g, r, hyps, phi, prune, _individualize(t, g, colour, y), next_path)


def _leaf(mut t: ClosureTerms, mut g: _Search, mut r: ClosureResult, colour: List[Int], path: List[Int],
          prune: Bool) raises:
    var pi_v = _by_colour(g.locals, colour)
    var sigma_v = _by_colour(g.hyps, colour)
    var nu_v = _by_colour(g.wide, colour)
    var pi = List[Int]()
    for v in pi_v:
        pi.append(g.verts[v])
    var sigma = List[Int]()
    for v in sigma_v:
        sigma.append(g.verts[v])
    var nu = List[Int]()
    for v in nu_v:
        nu.append(g.verts[v])
    var raw = t.closure(g.verts[g.phi], pi, sigma)
    var order = List[Int]()
    var cand: Int
    if len(nu) > 0:
        var atoms = Dict[Int, Int]()
        var back = Dict[Int, Int]()
        for i in range(len(nu)):
            var q = t.question(i, nu[i])
            atoms[nu[i]] = q
            back[q] = nu[i]
        var q_order = List[Int]()
        cand = t.statement_key(t.rename(raw, atoms), q_order)
        for q in q_order:
            order.append(back[q])
    else:
        cand = t.statement_key(raw, order)
    var j = len(r.leaf_candidate)
    r.leaf_pi.append(pi.copy())
    r.leaf_sigma.append(sigma.copy())
    r.leaf_nu.append(nu.copy())
    r.leaf_candidate.append(cand)
    g.leaf_order.append(order.copy())
    var earlier = g.first_with.get(cand)
    if prune and earlier:
        for a in earlier.value():
            var from_ = List[Int]()
            var to = List[Int]()
            for q in range(len(pi_v)):
                from_.append(g.vindex[r.leaf_pi[a][q]])
                to.append(pi_v[q])
            for q in range(len(sigma_v)):
                from_.append(g.vindex[r.leaf_sigma[a][q]])
                to.append(sigma_v[q])
            if len(nu) > 0:
                # θ₂⁻¹∘θ₁: the earlier leaf's i-th renamed variable to this leaf's.
                for q in range(len(order)):
                    from_.append(g.vindex[g.leaf_order[a][q]])
                    to.append(g.vindex[order[q]])
            g.auto_from.append(from_^)
            g.auto_to.append(to^)
            r.autos += 1
    if earlier:
        var xs = earlier.value().copy()
        xs.append(j)
        g.first_with[cand] = xs^
    else:
        g.first_with[cand] = [j]


def canonical_closure(mut t: ClosureTerms, locals: List[Int], hyps: List[Int], phi: Int,
                      prune: Bool = True) raises -> ClosureResult:
    """K(s) by the search of Definition Q-3d.

    Args:
        t: The store holding the sequent.
        locals: V, local atoms in any order.
        hyps: Γ, distinct canonical nodes.
        phi: φ, canonical.
        prune: Whether to prune by recorded automorphisms (twins are always pruned).

    Returns:
        K, λ*, θ* and the visited leaves.

    Raises:
        `SCOPE` for two locals of V at one depth or a local outside V, `MISMATCH`
        for two hypotheses with one closed form, `LIMIT` past the allowance.
    """
    var pi_b = t.binding_order(locals)
    var memo = Dict[String, Int]()
    var forms = List[Int]()
    for h in hyps:
        var f = t.normalize(t.abstract(h, pi_b, 0, memo))
        for x in forms:
            if x == f:
                raise Error("MISMATCH: two hypotheses with one closed form")
        forms.append(f)
    _ = t.abstract(phi, pi_b, 0, memo)
    var g = _Search()
    _build_graph(t, g, locals, hyps, phi)
    var initial = _dense_rank(g.labels)
    var root = _refine(t, g, initial^)
    var r = ClosureResult()
    _search(t, g, r, hyps, phi, prune, root, List[Int]())
    var best = 0
    for i in range(1, len(r.leaf_candidate)):
        if t.compare(r.leaf_candidate[i], r.leaf_candidate[best]) < 0:
            best = i
    r.best = best
    r.key = r.leaf_candidate[best]
    r.pi = r.leaf_pi[best].copy()
    r.sigma = r.leaf_sigma[best].copy()
    r.theta = g.leaf_order[best].copy()
    return r^


struct ViewTerms(Movable):
    """A `ClosureTerms` store that mirrors a view: its heads in order, and its nodes and locals on demand."""

    var t: ClosureTerms
    """The store."""
    var view: DagView
    """The view read."""
    var nodes: Dict[UInt32, Int]
    """View nodes loaded, to store nodes."""
    var rows: Dict[UInt32, Int]
    """View `LOCAL` rows loaded, to store rows."""
    var mirrored: Bool
    """Whether the view's heads are in the store yet."""

    def __init__(out self, view: DagView, limit: Int = 1 << 30):
        """A store over `view`; its heads are mirrored at the first use, and nodes load on demand.

        The checks that use it run on banks without ACU operators (the
        reference checker's scope), so no head is marked ACU.

        Args:
            view: The view.
            limit: The step allowance.
        """
        self.t = ClosureTerms(limit)
        self.view = view.copy()
        self.nodes = Dict[UInt32, Int]()
        self.rows = Dict[UInt32, Int]()
        self.mirrored = False

    def ready(mut self) raises:
        """Mirror the view's heads in order, once; each charges a step.

        Raises:
            `LIMIT` past the step allowance; the view's error for a row it cannot read.
        """
        if self.mirrored:
            return
        var core = self.view.core()
        for h in range(Int(self.view.count[T_HEAD]())):
            self.t.tick()
            var row = self.view.head(HeadId(UInt32(h)))
            _ = self.t.add_head(_pool_bytes(self.view, row.name), row.payload_kind, Int(row.binder), 0, False)
        self.t.bvar = Int(core.bvar)
        self.t.local = Int(core.local)
        self.t.tvar = Int(core.tvar)
        self.t.lam = Int(core.lam)
        self.t.forall_ = Int(core.forall_)
        self.t.imp = Int(core.imp)
        self.mirrored = True

    def local(mut self, l: LocalId) raises -> Int:
        """The local atom of a view local, its row mirrored with its depth, name and type.

        Args:
            l: The local.

        Returns:
            Its atom in the store.

        Raises:
            `LIMIT` past the step allowance; the view's error for a row it cannot read.
        """
        self.ready()
        var got = self.rows.get(l.index)
        if got:
            return self.t.atom(got.value())
        var lr = self.view.local(l)
        var ty = self.load(lr.type)
        var row = self.t.add_local(UInt64(self.view.local_depth(l)), _pool_bytes(self.view, lr.name), ty)
        self.rows[l.index] = row
        return self.t.atom(row)

    def raw(mut self, head: Int, payload: UInt64, ks: List[Int]) raises -> Int:
        """A node given as the view stores one: a local's payload a `LocalId`, a pooled one a `PoolId`.

        Args:
            head: A head of the view.
            payload: The payload as the view stores it.
            ks: The children, store nodes.

        Returns:
            The store node.

        Raises:
            `LIMIT` past the step allowance; the view's error for a row it cannot read.
        """
        self.ready()
        if head == self.t.local:
            return self.local(LocalId(UInt32(payload)))
        if self.t.h_kind[head] == KIND_POOLED:
            return self.t.node(head, 0, _pool_bytes(self.view, PoolId(UInt32(payload))), ks)
        if self.t.h_kind[head] == KIND_IMMEDIATE:
            return self.t.node(head, payload, List[UInt8](), ks)
        return self.t.node(head, 0, List[UInt8](), ks)

    def load(mut self, n: NodeId) raises -> Int:
        """A view node in the store, with its children and locals; an explicit stack.

        Args:
            n: The node.

        Returns:
            The store node.

        Raises:
            `LIMIT` past the step allowance; the view's error for a row it cannot read.
        """
        self.ready()
        var stack: List[UInt32] = [n.index]
        while len(stack) > 0:
            var top = stack[len(stack) - 1]
            if top in self.nodes:
                _ = stack.pop()
                continue
            self.t.tick()
            var row = self.view.node(NodeId(top))
            var ready = True
            var ks = List[Int]()
            for j in range(Int(row.arity)):
                var ch = self.view.child(NodeId(top), j).index
                var got = self.nodes.get(ch)
                if got:
                    ks.append(got.value())
                else:
                    ready = False
                    stack.append(ch)
            if not ready:
                continue
            _ = stack.pop()
            var head = Int(row.head.index)
            var r: Int
            if head == self.t.local:
                r = self.local(LocalId(UInt32(row.payload)))
            elif self.t.h_kind[head] == KIND_POOLED:
                r = self.t.node(head, 0, _pool_bytes(self.view, PoolId(UInt32(row.payload))), ks)
            elif self.t.h_kind[head] == KIND_IMMEDIATE:
                r = self.t.node(head, row.payload, List[UInt8](), ks)
            else:
                r = self.t.node(head, 0, List[UInt8](), ks)
            self.nodes[top] = r
        return self.nodes[n.index]


def _pool_bytes(view: DagView, p: PoolId) raises -> List[UInt8]:
    var out = List[UInt8]()
    for i in range(view.pool_length(p)):
        out.append(view.pool_byte(p, i))
    return out^
