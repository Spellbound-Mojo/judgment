"""Independent reference for the canonical closure K of a sequent (Definition Q-3d).

It implements the canonical closure of the theory of sequents
(docs/content/theory/sequents.md, Definition Q-3d, Lemmas Q-2b to Q-2g,
Theorems Q-3a and Q-3e) from that text alone, over a small model of
termbank's nodes (docs/content/spec/termbank.md):

- the closures `cl_{π,σ}(s)` in given orders of the locals `V` and the
  hypotheses `Γ`, and the statement key `I5` of Definition I-5;
- the statement graph: its vertices, edges (`⊛` for the term arguments of an
  ACU spine, `θ` from a local atom to its type), marks and exact labels,
  which read no type variable's name, no local's name, depth or row, and no
  hash;
- colour refinement to a stable colouring, and individualization;
- the search: target cells of locals before cells of hypotheses, and, with
  more than six type variables, before cells of type variables; members
  visited in T1.6 order, twins of one type, and automorphism pruning with
  maps recorded from every earlier leaf with an equal candidate;
- `K(s)`, the least candidate over the leaves: `I5(cl_{π,σ}(s))`, or with
  more than six type variables `I5(N(θ_ν(cl_{π,σ}(s))))`, `θ_ν` renaming
  them onto `?0, ?1, ...` in the leaf's colour order ν.

The structural order is T1.6 in one of two builds: `production`, with the
structural hash of T1.5, and `weak_hash`, where every structural hash is 0.
A local atom's hash folds `combine` from 0 over the `local` head's key, its
binding depth, `fnv1a64` of its name and the structural hash of its type
(T1.5); in T1.6 step 3 its payload hash is its depth and its payload bytes
are its name, and step 5 compares `LOCAL` row ids.

Canonical forms here cover what the closure needs: ACU spines are flattened
and their term arguments sorted by T1.6, duplicates kept. The model has no
units, literals or β-redexes; renaming locals or type variables and
abstracting locals create none (Lemma Q-2c).

Run it from the repository root:

    python3 tests/reference/closure_reference.py           # print each case's K and leaf counts
    python3 tests/reference/closure_reference.py --check   # regenerate both vector files and compare
    python3 tests/reference/closure_reference.py --write   # rewrite both vector files

The vector files, tests/reference/closure_vectors.txt (production) and
closure_vectors_weak.txt (weak_hash), are plain text, one record per line,
fields separated by one space. Node numbers are file-wide; every node comes
after its arguments, and a local's type before the local:

    closure-vectors FORMAT BUILD               FORMAT, then production or weak_hash
    head H NAME KIND BINDER NTYPE ACU          one per head, H = 0, 1,... in order
    local R DEPTH NAME TYPE                    a LOCAL row: binding depth, name, type node
    node I H PAYLOAD K A1..AK SHASH            one per node, I = 0, 1,... in order
    case NAME                                  starts a sequent
    sequent K L1..LK N H1..HN PHI M            V in binding order, Γ in T1.6 order, φ, type variables
    vertex V MARK KIND BODY.. C0 C             one per graph vertex, by node number
    edge V LABEL W                             out-edges of V in order (positions, then θ)
    twins C1..CC                               a twin class of two or more, in T1.6 order
    search D P1..PD C Y1:S1..YC:SC             a search node: path, target cell members
    leaf J D P1..PD K L1..LK N H1..HN M T1..TM CAND
                                               a visited leaf: path, π, σ, ν, candidate node
    auto J A B U1:W1..                         automorphism J, from leaf A to leaf B
    key CAND J M T1..TM                        K, the first leaf λ* with it, θ*'s order
    end NAME LEAVES AUTOS SEARCHNODES          closes the case

KIND is `none`, `immediate` or `pooled`; ACU is 1 when the head's term
arguments form an ACU spine with two or more of them; NTYPE is the head's
count of type arguments (they come first). PAYLOAD is `-`, `i:` and 16
hexadecimal digits, or `p:` and hexadecimal bytes; a `local` node's payload
is its LOCAL row. SHASH is the build's structural hash. In a `vertex` line
MARK is `m(v)`, KIND is 0 (a local atom of V), 1 (a type variable) or 2,
and BODY is empty, the argument count, or `KEY NAME PAYLOAD COUNT` with KEY
in 16 hexadecimal digits and PAYLOAD `i:` and 16 hexadecimal digits for an
immediate payload `(0, value)`, `p:` and hexadecimal bytes for a pooled one
`(1, bytes)`, or `n` for a head without payload, whose payload label `(2)`
follows both; C0 is the initial colour and C the root's stable
colour. LABEL is the child position, `*` for `⊛` and `t` for `θ`. In a
`leaf` line ν lists the type variables in colour order when the sequent has
more than six (M = 0 otherwise). In a
`search` line each member's state S is `v` (visited), `t` (a twin of an
earlier member) or `o` (in the orbit of a visited member). M in `sequent`
counts the sequent's distinct type variables; in `key`, T1..TM are the
statement's type variables in the order λ*'s renaming sends them to
`?0, ?1, ...`: for at most six, I5's, the first permutation in lexicographic
order when several give the key; for more, the colour order ν followed by
the first-occurrence renaming. Hexadecimal digits are lower case; other numbers are decimal.
"""
from dataclasses import dataclass
from functools import cmp_to_key
from itertools import permutations
from pathlib import Path
import sys

MASK = (1 << 64) - 1
GOLDEN = 0x9E3779B97F4A7C15
FORMAT = 1
STAR = 1 << 32          # the edge label ⊛ of an ACU spine's term arguments
THETA = (1 << 32) + 1   # the edge label θ from a local atom to its type
BUILDS = ('production', 'weak_hash')
RECORD = 'all'          # which earlier leaves an automorphism is recorded from (see canonical_closure)
HERE = Path(__file__).resolve().parent
VECTOR_FILES = {'production': HERE / 'closure_vectors.txt', 'weak_hash': HERE / 'closure_vectors_weak.txt'}


def fnv1a64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x100000001B3) & MASK
    return h


def mix64(z: int) -> int:
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)


def combine(h: int, x: int) -> int:
    return mix64(h ^ ((x + GOLDEN + ((h << 6) & MASK) + (h >> 2)) & MASK))


def _sign(x, y) -> int:
    return (x > y) - (x < y)


NONE, IMMEDIATE, POOLED = 0, 1, 2
KIND_NAMES = ('none', 'immediate', 'pooled')


@dataclass(frozen=True)
class Head:
    id: int
    name: str
    kind: int = NONE
    binder: int = 0      # variables bound over the last argument
    ntype: int = 0       # type arguments, which come first
    acu: bool = False    # an ACU declaration: its term arguments form a spine


class Bank:
    """Interned nodes `(head, payload, args)` and LOCAL rows `(depth, name, type)`.

    Node ids and row ids are this bank's; nothing in K reads them except
    T1.6 step 5, which compares head ids and, for two locals, row ids.
    """

    def __init__(self, build: str):
        assert build in BUILDS
        self.weak = build == 'weak_hash'
        self.heads, self.head_by_name = [], {}
        self.nodes, self.index, self.hashes = [], {}, []
        self.local_rows = []                  # row -> (depth, name, type node)
        self._cmp, self._norm, self._has_local = {}, {}, {}
        self.BVAR = self.head('bvar', IMMEDIATE)
        self.LOCAL = self.head('local', IMMEDIATE)
        self.TVAR = self.head('tvar', POOLED)
        self.LAM = self.head('lam', binder=1)
        self.LET = self.head('let', binder=1)
        self.ARROW = self.head('arrow')
        self.PROP = self.head('type:core.Prop')
        self.FORALL = self.head('const:core.forall', ntype=1)
        self.IMP = self.head('const:core.imp')

    # Heads and nodes.

    def head(self, name: str, kind=NONE, binder=0, ntype=0, acu=False) -> int:
        if name in self.head_by_name:
            h = self.heads[self.head_by_name[name]]
            assert (h.kind, h.binder, h.ntype, h.acu) == (kind, binder, ntype, acu), name
            return h.id
        h = Head(len(self.heads), name, kind, binder, ntype, acu)
        self.heads.append(h)
        self.head_by_name[name] = h.id
        return h.id

    def intern(self, h: int, payload, args=()) -> int:
        key = (h, payload, tuple(args))
        found = self.index.get(key)
        if found is not None:
            return found
        n = len(self.nodes)
        self.nodes.append(key)
        self.index[key] = n
        self.hashes.append(0 if self.weak else self._shash(h, payload, args))
        return n

    def _shash(self, h, payload, args) -> int:
        if h == self.LOCAL:
            depth, name, type_ = self.local_rows[payload]
            x = combine(0, fnv1a64(self.heads[h].name.encode()))
            x = combine(x, depth)
            x = combine(x, fnv1a64(name))
            return combine(x, self.hashes[type_])
        x = 0
        for v in (fnv1a64(self.heads[h].name.encode()), self._payload_hash(h, payload), len(args),
                  *(self.hashes[a] for a in args)):
            x = combine(x, v)
        return x

    def _payload_hash(self, h, payload) -> int:
        kind = self.heads[h].kind
        if h == self.LOCAL:
            return self.local_rows[payload][0]
        if kind == IMMEDIATE:
            return payload & MASK
        if kind == POOLED:
            return fnv1a64(payload)
        return 0

    def head_of(self, n) -> Head:
        return self.heads[self.nodes[n][0]]

    def payload(self, n):
        return self.nodes[n][1]

    def args(self, n) -> tuple:
        return self.nodes[n][2]

    def is_local(self, n) -> bool:
        return self.nodes[n][0] == self.LOCAL

    def is_tvar(self, n) -> bool:
        return self.nodes[n][0] == self.TVAR

    def local_of(self, n):
        """The row `(depth, name, type)` of a local atom."""
        return self.local_rows[self.payload(n)]

    def term_args(self, n) -> tuple:
        return self.args(n)[self.head_of(n).ntype:]

    def is_acu_spine(self, n) -> bool:
        return self.head_of(n).acu and len(self.term_args(n)) >= 2

    # Constructors. Each returns a canonical node.

    def tvar(self, name: str, classes=()) -> int:
        return self.intern(self.TVAR, name.encode(), tuple(classes))

    def tclass(self, name: str) -> int:
        return self.intern(self.head('class:' + name), 0)

    def tcon(self, name: str, *args) -> int:
        return self.intern(self.head('type:' + name), 0, args)

    def arrow(self, a, b) -> int:
        return self.intern(self.ARROW, 0, (a, b))

    def local(self, depth: int, name: str, type_: int) -> int:
        """A new LOCAL row and its atom."""
        row = len(self.local_rows)
        self.local_rows.append((depth, name.encode(), type_))
        return self.intern(self.LOCAL, row)

    def bvar(self, i: int) -> int:
        return self.intern(self.BVAR, i)

    def lam(self, type_, body) -> int:
        return self.intern(self.LAM, 0, (type_, body))

    def const(self, name: str, types=(), terms=(), acu=False) -> int:
        h = self.head('const:' + name, ntype=len(types), acu=acu)
        return self.spine(h, tuple(types), tuple(terms))

    def forall(self, type_, body) -> int:
        """forall[τ](λ:τ. body)."""
        return self.intern(self.FORALL, 0, (type_, self.lam(type_, body)))

    def imp(self, a, b) -> int:
        return self.intern(self.IMP, 0, (a, b))

    def spine(self, h, types, terms) -> int:
        """A constant's spine: ACU arguments flattened and sorted by T1.6 (C1.1 step 3)."""
        if self.heads[h].acu and len(terms) >= 2:
            flat = []
            for t in terms:
                if self.nodes[t][0] == h and self.args(t)[:len(types)] == types and self.is_acu_spine(t):
                    flat.extend(self.term_args(t))
                else:
                    flat.append(t)
            terms = tuple(sorted(flat, key=cmp_to_key(self.compare)))
        return self.intern(h, 0, types + terms)

    # The structural order (T1.6).

    def _content(self, n):
        h, payload, args = self.nodes[n]
        head = self.heads[h]
        if h == self.LOCAL:
            depth, name, _ = self.local_rows[payload]
            return (fnv1a64(head.name.encode()), head.name.encode(), depth, name, 0)
        pooled = payload if head.kind == POOLED else b''
        return (fnv1a64(head.name.encode()), head.name.encode(), self._payload_hash(h, payload), pooled, len(args))

    def compare(self, a, b) -> int:
        if a == b:
            return 0
        key = (a, b)
        c = self._cmp.get(key)
        if c is not None:
            return c
        c = _sign(self.hashes[a], self.hashes[b]) or _sign(self._content(a), self._content(b))
        if not c:
            for x, y in zip(self.args(a), self.args(b)):
                c = self.compare(x, y)
                if c:
                    break
        if not c:
            ha, hb = self.nodes[a][0], self.nodes[b][0]
            if ha == hb == self.LOCAL:
                c = _sign(self.payload(a), self.payload(b))
            else:
                c = _sign(ha, hb)
            assert c, 'equal content in two nodes'
        self._cmp[key] = c
        self._cmp[(b, a)] = -c
        return c

    def sort(self, nodes):
        return sorted(nodes, key=cmp_to_key(self.compare))

    def least(self, nodes):
        best = None
        for n in nodes:
            if best is None or self.compare(n, best) < 0:
                best = n
        return best

    # Canonical forms, renaming, abstraction.

    def normalize(self, n) -> int:
        """N(n) for the terms of this model: every ACU spine re-flattened and re-sorted."""
        r = self._norm.get(n)
        if r is None:
            h, payload, args = self.nodes[n]
            args = tuple(self.normalize(a) for a in args)
            head = self.heads[h]
            r = self.spine(h, args[:head.ntype], args[head.ntype:]) if head.acu else self.intern(h, payload, args)
            self._norm[n] = r
            self._norm[r] = r
        return r

    def has_local(self, n) -> bool:
        r = self._has_local.get(n)
        if r is None:
            r = self.is_local(n) or any(self.has_local(a) for a in self.args(n))
            self._has_local[n] = r
        return r

    def map_raw(self, n, atom, memo=None) -> int:
        """`n` with each atom `x` for which `atom(x)` is not None replaced, without normalizing."""
        memo = {} if memo is None else memo
        r = memo.get(n)
        if r is None:
            r = atom(n)
            if r is None:
                h, payload, args = self.nodes[n]
                r = self.intern(h, payload, tuple(self.map_raw(a, atom, memo) for a in args))
            memo[n] = r
        return r

    def rename_locals(self, n, mapping) -> int:
        """N(n[ρ]) for a map of local atoms to local atoms."""
        return self.normalize(self.map_raw(n, lambda x: mapping.get(x) if self.is_local(x) else None))

    def rename_tvars(self, n, mapping) -> int:
        """N(θ(n)) for a map of type-variable nodes to type-variable nodes."""
        return self.normalize(self.map_raw(n, lambda x: mapping.get(x) if self.is_tvar(x) else None))

    def abstract(self, n, order, d=0, memo=None) -> int:
        """abs^d_π n: the i-th local of π (from 1) by #(d + k − i), loose #j ≥ d by #(j + k)."""
        memo = {} if memo is None else memo
        key = (n, d)
        r = memo.get(key)
        if r is not None:
            return r
        k = len(order)
        h, payload, args = self.nodes[n]
        if h == self.LOCAL:
            i = order.index(n) + 1
            r = self.bvar(d + k - i)
        elif h == self.BVAR:
            r = self.bvar(payload + k) if payload >= d else n
        elif not self.has_local(n) and not self._has_bvar(n):
            r = n
        else:
            binder = self.heads[h].binder
            new = [self.abstract(a, order, d + (binder if i == len(args) - 1 else 0), memo)
                   for i, a in enumerate(args)]
            r = self.intern(h, payload, tuple(new))
        memo[key] = r
        return r

    def _has_bvar(self, n) -> bool:
        return self.nodes[n][0] == self.BVAR or any(self._has_bvar(a) for a in self.args(n))

    def instantiate(self, body, value, d=0, memo=None) -> int:
        """body{d := value} for a closed `value`: #d by value, loose #j > d by #(j − 1)."""
        memo = {} if memo is None else memo
        key = (body, d)
        r = memo.get(key)
        if r is not None:
            return r
        h, payload, args = self.nodes[body]
        if h == self.BVAR:
            r = value if payload == d else (self.bvar(payload - 1) if payload > d else body)
        elif not self._has_bvar(body):
            r = body
        else:
            binder = self.heads[h].binder
            new = [self.instantiate(a, value, d + (binder if i == len(args) - 1 else 0), memo)
                   for i, a in enumerate(args)]
            r = self.intern(h, payload, tuple(new))
        memo[key] = r
        return r

    def tvars(self, n):
        """Type variables in order of first occurrence, left to right (Definition S-3)."""
        out, seen = [], set()

        def walk(x):
            if x in seen:
                return
            seen.add(x)
            if self.is_tvar(x):
                out.append(x)
                return
            if self.is_local(x):
                walk(self.local_of(x)[2])
            for a in self.args(x):
                walk(a)
        walk(n)
        return out

    def show(self, n) -> str:
        """A readable rendering, for the summary and messages."""
        h, payload, args = self.nodes[n]
        head = self.heads[h]
        if h == self.LOCAL:
            return self.local_of(n)[1].decode()
        if h == self.BVAR:
            return f'#{payload}'
        if h == self.TVAR:
            return "'" + payload.decode()
        if h == self.FORALL:
            lam = args[1]
            return f'∀:{self.show(args[0])}. {self.show(self.args(lam)[1])}'
        if h == self.IMP:
            return f'({self.show(args[0])} → {self.show(args[1])})'
        name = head.name.split(':', 1)[-1]
        if not args:
            return name
        parts = [self.show(a) for a in args]
        if head.ntype:
            name += '[' + ', '.join(parts[:head.ntype]) + ']'
            parts = parts[head.ntype:]
        return f'{name}({", ".join(parts)})' if parts else name


# Sequents and closures.

@dataclass(frozen=True)
class Sequent:
    locals: tuple    # V: local atoms, any order
    hyps: tuple      # Γ: distinct canonical nodes
    concl: int       # φ


def check_sequent(bank: Bank, s: Sequent):
    """The refusals of 7.7 that a sequent row can meet: locals off one chain, coinciding hypotheses."""
    depths = [bank.local_of(x)[0] for x in s.locals]
    if len(set(depths)) != len(depths) or len(set(s.locals)) != len(s.locals):
        raise ValueError('SCOPE: two locals of V at one depth')
    if len(set(s.hyps)) != len(s.hyps):
        raise ValueError('MISMATCH: a repeated hypothesis')
    for part in (s.concl, *s.hyps):
        assert bank.normalize(part) == part, 'a part is not canonical'
        stack = [part]
        while stack:
            x = stack.pop()
            if bank.is_local(x) and x not in s.locals:
                raise ValueError('SCOPE: a local outside V')
            stack.extend(bank.args(x))


def binding_order(bank: Bank, s: Sequent):
    return tuple(sorted(s.locals, key=lambda x: bank.local_of(x)[0]))


def closure(bank: Bank, s: Sequent, pi, sigma) -> int:
    """cl_{π,σ}(s) = N(∀_{ℓ₁} ⋯ ∀_{ℓ_k}. A₁ → ⋯ → A_n → φ) = F_π(abs_π(A₁ → ⋯ → φ)) normalized."""
    body = s.concl
    for a in reversed(sigma):
        body = bank.imp(a, body)
    body = bank.abstract(body, tuple(pi))
    for x in reversed(pi):
        body = bank.forall(bank.local_of(x)[2], body)
    return bank.normalize(body)


def statement_key(bank: Bank, t: int):
    """I5(t) (Definition I-5) and its order: the type variables renamed onto ?0, ?1, ...

    The least renaming in T1.6 for one to six type variables, the
    first-occurrence renaming for more; among permutations that give the key,
    the order is that of the first in lexicographic order.
    """
    alphas = bank.tvars(t)
    m = len(alphas)
    if m == 0:
        return t, ()
    best, order = None, None
    perms = permutations(range(m)) if m <= 6 else [tuple(range(m))]
    for p in perms:
        mapping = {}
        for i in range(m):
            a = alphas[p[i]]
            mapping[a] = bank.tvar(f'?{i}', bank.args(a))
        cand = bank.rename_tvars(t, mapping)
        if best is None or bank.compare(cand, best) < 0:
            best, order = cand, tuple(alphas[p[i]] for i in range(m))
    return best, order


def open_statement(bank: Bank, t: int, k: int, n: int, names=None, depth0=1) -> Sequent:
    """The sequent o that opens a closed statement at k binders and n antecedents."""
    locs = []
    for i in range(k):
        h, _, args = bank.nodes[t]
        assert h == bank.FORALL, 'not a ∀ at a binder'
        type_, lam = args
        x = bank.local(depth0 + i, names[i] if names else f'o{i}', type_)
        locs.append(x)
        t = bank.normalize(bank.instantiate(bank.args(lam)[1], x))
    hyps = []
    for _ in range(n):
        h, _, args = bank.nodes[t]
        assert h == bank.IMP, 'not an implication at an antecedent'
        hyps.append(args[0])
        t = args[1]
    return Sequent(tuple(locs), tuple(hyps), t)


# The statement graph (7.3).

class Graph:
    def __init__(self, bank: Bank, s: Sequent):
        self.bank, self.s = bank, s
        self.vertices = []
        self.out = {}
        seen = set()
        roots = [s.concl, *s.hyps, *s.locals]
        stack = list(reversed(roots))
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            self.vertices.append(v)
            if bank.is_local(v):
                edges = [(THETA, bank.local_of(v)[2])]
            else:
                ntype = bank.head_of(v).ntype
                spine = bank.is_acu_spine(v)
                edges = [(STAR if spine and i >= ntype else i, w) for i, w in enumerate(bank.args(v))]
            self.out[v] = edges
            stack.extend(w for _, w in reversed(edges))
        self.vertices.sort()
        self.inn = {v: [] for v in self.vertices}
        for v in self.vertices:
            for label, w in self.out[v]:
                self.inn[w].append((v, label))
        self.mark = {v: 0 for v in self.vertices}
        self.mark[s.concl] |= 1
        for a in s.hyps:
            self.mark[a] |= 2
        self.locals = set(s.locals)
        self.hyps = set(s.hyps)
        self.label = {v: self._label(v) for v in self.vertices}

    def _label(self, v):
        bank = self.bank
        if v in self.locals:
            return (self.mark[v], 0, ())
        if bank.is_tvar(v):
            return (self.mark[v], 1, (len(bank.args(v)),))
        head = bank.head_of(v)
        payload = bank.payload(v)
        if head.kind == POOLED:
            p = (1, payload)
        else:
            p = (0, payload) if head.kind == IMMEDIATE else (2,)
        return (self.mark[v], 2, (fnv1a64(head.name.encode()), head.name.encode(), p, len(bank.args(v))))

    def initial(self):
        return dense_rank({v: self.label[v] for v in self.vertices})

    def refine(self, colour):
        """Rounds of 7.4 until a round makes no new colour."""
        while True:
            sig = {}
            for v in self.vertices:
                d = [(label, colour[w]) for label, w in self.out[v] if label != STAR]
                m = sorted(colour[w] for label, w in self.out[v] if label == STAR)
                u = sorted((colour[x], label) for x, label in self.inn[v])
                sig[v] = (colour[v], tuple(d), tuple(m), tuple(u))
            new = dense_rank(sig)
            if len(set(new.values())) == len(set(colour.values())):
                return new
            colour = new

    def individualize(self, colour, x):
        cell = colour[x]
        return self.refine(dense_rank({v: (colour[v], 1 if colour[v] == cell and v != x else 0)
                                       for v in self.vertices}))


def dense_rank(values: dict) -> dict:
    ranks = {val: i for i, val in enumerate(sorted(set(values.values())))}
    return {v: ranks[val] for v, val in values.items()}


def cells(colour, members):
    by = {}
    for v in members:
        by.setdefault(colour[v], []).append(v)
    return by


# The search (7.5).

@dataclass
class Leaf:
    path: tuple
    pi: tuple
    sigma: tuple
    candidate: int
    order: tuple       # the type variables in the order of ?0, ?1, ... in the candidate
    nu: tuple = ()     # for m > 6, the type variables in colour order; empty otherwise


@dataclass
class Result:
    graph: Graph
    root: dict
    twin_classes: list
    searches: list     # (path, members, states)
    leaves: list       # Leaf, in visiting order
    autos: list        # (from leaf, to leaf, map)
    key: int
    best: int          # index of λ*
    positional: int = 0  # recorded maps whose type-variable part differs from ν₁(i) ↦ ν₂(i)


def canonical_closure(bank: Bank, s: Sequent, prune=True, record=RECORD) -> Result:
    """K(s) by the search of 7.5; `prune=False` searches without automorphism pruning.

    When a leaf's candidate equals an earlier leaf's, `record='all'` records
    a map from every earlier leaf with that candidate, and `record='first'`
    only from the first.

    With more than six type variables the type-variable vertices are searched
    too, after the locals and the hypotheses. A leaf's candidate renames them
    onto ?0, ?1, ... in colour order ν and then by first occurrence (I5); a
    recorded map sends a type variable `a` of the earlier leaf to
    `θ₂⁻¹(θ₁(a))`, where `θᵢ` is leaf i's whole renaming.
    """
    check_sequent(bank, s)
    g = Graph(bank, s)
    tvars = {v for v in g.vertices if bank.is_tvar(v)}
    wide = tvars if len(tvars) > 6 else set()
    root = g.refine(g.initial())
    twin_memo = {}

    def twins(a, b):
        key = (min(a, b), max(a, b))
        if key not in twin_memo:
            twin_memo[key] = bank.local_of(a)[2] == bank.local_of(b)[2] and _swaps_to_itself(bank, s, a, b)
        return twin_memo[key]

    leaves, autos, searches, first_with = [], [], [], {}
    stats = {'positional': 0}
    twin_classes = []

    def target(colour):
        for group in (g.locals, g.hyps, wide):
            big = [(c, vs) for c, vs in cells(colour, group).items() if len(vs) > 1]
            if big:
                return min(big)[1], group is g.locals
        return None, False

    def orbit_of(visited, path):
        gens = [m for _, _, m in autos if all(m.get(p, p) == p for p in path)]
        parent = {}

        def find(x):
            while parent.get(x, x) != x:
                x = parent[x]
            return x
        for m in gens:
            for a, b in m.items():
                ra, rb = find(a), find(b)
                if ra != rb:
                    parent[ra] = rb
        return find, {find(v) for v in visited}

    def search(colour, path):
        members, is_locals = target(colour)
        if members is None:
            pi = tuple(sorted(g.locals, key=lambda v: colour[v]))
            sigma = tuple(sorted(g.hyps, key=lambda v: colour[v]))
            raw = closure(bank, s, pi, sigma)
            nu = ()
            if wide:
                nu = tuple(sorted(wide, key=lambda v: colour[v]))
                to_q = {a: bank.tvar(f'?{i}', bank.args(a)) for i, a in enumerate(nu)}
                cand, q_order = statement_key(bank, bank.rename_tvars(raw, to_q))
                back = {q: a for a, q in to_q.items()}
                order = tuple(back[q] for q in q_order)
            else:
                cand, order = statement_key(bank, raw)
            j = len(leaves)
            leaves.append(Leaf(tuple(path), pi, sigma, cand, order, nu))
            if prune and cand in first_with:
                for a in (first_with[cand] if record == 'all' else first_with[cand][:1]):
                    earlier = leaves[a]
                    m = {x: y for x, y in zip(earlier.pi + earlier.sigma, pi + sigma) if x != y}
                    if wide:
                        # θ₁ sends earlier.order[i] to ?i, θ₂⁻¹ sends ?i to order[i].
                        tv = {x: y for x, y in zip(earlier.order, order)}
                        if tv != dict(zip(earlier.nu, nu)):
                            stats['positional'] += 1
                        m.update((x, y) for x, y in tv.items() if x != y)
                    autos.append((a, j, m))
            first_with.setdefault(cand, []).append(j)
            return
        members = bank.sort(members)
        classes = []
        if is_locals:
            for v in members:
                for c in classes:
                    if twins(c[0], v):
                        c.append(v)
                        break
                else:
                    classes.append([v])
            for c in classes:
                if len(c) > 1 and c not in twin_classes:
                    twin_classes.append(list(c))
        rep = {v: c[0] for c in classes for v in c}
        states, visited = [], []
        entry = (tuple(path), tuple(members), states)
        searches.append(entry)
        for y in members:
            if rep.get(y, y) != y:
                states.append('t')
                continue
            if prune and visited:
                find, orbits = orbit_of(visited, path)
                if find(y) in orbits:
                    states.append('o')
                    continue
            states.append('v')
            visited.append(y)
            search(g.individualize(colour, y), path + [y])

    search(root, [])
    key = bank.least(leaf.candidate for leaf in leaves)
    best = next(i for i, leaf in enumerate(leaves) if leaf.candidate == key)
    return Result(g, root, twin_classes, searches, leaves, autos, key, best, stats['positional'])


def _swaps_to_itself(bank: Bank, s: Sequent, a, b) -> bool:
    """The transposition (a b) maps s to itself: N(φ[(a b)]) = φ and {N(A[(a b)])} = Γ."""
    m = {a: b, b: a}
    if bank.rename_locals(s.concl, m) != s.concl:
        return False
    return {bank.rename_locals(h, m) for h in s.hyps} == set(s.hyps)


def K(bank: Bank, s: Sequent, prune=True, record=RECORD) -> int:
    return canonical_closure(bank, s, prune, record).key


def all_order_closures(bank: Bank, s: Sequent):
    """I5(cl_{π,σ}(s)) over every order of V and Γ: for tests, not K."""
    return {statement_key(bank, closure(bank, s, pi, sigma))[0]
            for pi in permutations(s.locals) for sigma in permutations(s.hyps)}


# The cases of the vector files.

class Builder:
    """A sequent under construction: locals fixed on one chain, in binding order."""

    def __init__(self, bank: Bank):
        self.bank = bank
        self.chain = []

    def fix(self, name, type_):
        x = self.bank.local(len(self.chain) + 1, name, type_)
        self.chain.append(x)
        return x

    def fix_at(self, depth, name, type_):
        x = self.bank.local(depth, name, type_)
        self.chain.append(x)
        return x

    def sequent(self, hyps, concl):
        return Sequent(tuple(self.chain), tuple(hyps), concl)


def cases(bank: Bank):
    """(name, sequent) for every vector case, built in this bank."""
    b = bank
    nat, boolean = b.tcon('Nat'), b.tcon('Bool')
    out = []

    def P(*xs):
        return b.const('P', (), xs)

    def plus(*xs):
        return b.const('plus', (nat,), xs, acu=True)

    def times(*xs):
        return b.const('times', (nat,), xs, acu=True)

    # The review's {x:α, y:β} ⊢ R x y, and the same after α ↔ β and x ↔ y.
    alpha, beta = b.tvar('a'), b.tvar('b')
    for name, (t1, t2), (n1, n2) in (('review_R_x_y', (alpha, beta), ('x', 'y')),
                                       ('review_R_x_y_swapped', (beta, alpha), ('y', 'x'))):
        s = Builder(b)
        x, y = s.fix(n1, t1), s.fix(n2, t2)
        out.append((name, s.sequent((), b.const('R', (t1, t2), (x, y)))))

    # s1 and s2 that differ only in binding order.
    for name, first in (('binding_order_s1', 'x'), ('binding_order_s2', 'y')):
        s = Builder(b)
        xs = {}
        for n in (first, 'y' if first == 'x' else 'x'):
            xs[n] = s.fix(n, nat)
        out.append((name, s.sequent((), b.const('Q', (), (xs['x'], xs['y'])))))

    # P(g(x0,y0) + g(x1,y1)): K is not the least closure over all orders.
    def sum_of_g(m, name):
        s = Builder(b)
        terms = []
        for i in range(m):
            x, y = s.fix(f'x{i}', nat), s.fix(f'y{i}', nat)
            terms.append(b.const('g', (), (x, y)))
        out.append((name, s.sequent((), P(plus(*terms)) if m > 1 else P(terms[0]))))
    sum_of_g(2, 'review_P_g_sum_2')
    sum_of_g(6, 'sum_g_6')

    # Σ xᵢ·yᵢ: products are ACU too, so xᵢ and yᵢ are twins.
    for m in (3, 6):
        s = Builder(b)
        terms = []
        for i in range(m):
            x, y = s.fix(f'x{i}', nat), s.fix(f'y{i}', nat)
            terms.append(times(x, y))
        out.append((f'sum_products_{m}', s.sequent((), P(plus(*terms)))))

    # k locals of distinct type variables, used in no part.
    for k in (2, 3, 6):
        s = Builder(b)
        for i in range(k):
            s.fix(f'x{i}', b.tvar(f't{i}'))
        out.append((f'distinct_tvars_{k}', s.sequent((), b.const('C'))))

    # Seven type variables: I5 renames by first occurrence.
    s = Builder(b)
    for i in range(7):
        s.fix(f'x{i}', b.tvar(f't{i}'))
    out.append(('seven_tvars', s.sequent((), b.const('C'))))

    # Seven type variables inside an ACU spine: a map that renames type variables would prune
    # leaves whose first-occurrence keys differ, so only maps between equal closures are recorded.
    s = Builder(b)
    xs = [s.fix(f'x{i}', nat) for i in range(4)]
    names = ('ax', 'ca', 'ab', 'zy', 'xz', 'cc', 'ac')
    summands = [b.const('G', (b.tvar(n),), (xs[i % 4],)) for i, n in enumerate(names)]
    out.append(('seven_tvars_acu', s.sequent((), b.const('S', (), (b.const('sum', (), summands, acu=True),)))))

    # m disjoint 3-cycles of hypotheses E(a,b), E(b,c), E(c,a).
    for m in (1, 2, 4):
        s = Builder(b)
        hyps = []
        for i in range(m):
            a, c2, c3 = s.fix(f'a{i}', nat), s.fix(f'b{i}', nat), s.fix(f'c{i}', nat)
            hyps += [b.const('E', (), (a, c2)), b.const('E', (), (c2, c3)), b.const('E', (), (c3, a))]
        out.append((f'three_cycles_{m}', s.sequent(hyps, b.const('C'))))

    # A symmetric hypothesis set over twins, and hypotheses only.
    s = Builder(b)
    x, y = s.fix('x', nat), s.fix('y', nat)
    out.append(('symmetric_hyps_twins', s.sequent((b.const('A', (), (x,)), b.const('A', (), (y,))), b.const('C'))))
    s = Builder(b)
    hyps = (b.const('A', (), (b.const('c1'),)), b.const('A', (), (b.const('c2'),)), b.const('B'))
    out.append(('hypotheses_only', s.sequent(hyps, b.const('C'))))
    s = Builder(b)
    x = s.fix('x', nat)
    out.append(('hypothesis_is_conclusion', s.sequent((P(x), b.const('B')), P(x))))

    # ACU spines over locals with repeated arguments, at another depth.
    s = Builder(b)
    s.fix_at(3, 'u', boolean)
    x, y = s.fix_at(5, 'x', nat), s.fix_at(9, 'y', nat)
    out.append(('acu_repeated', s.sequent((P(plus(x, x, y)),), P(plus(x, y, y)))))

    # Unused locals of different types, and a:Nat, b:Bool unused.
    s = Builder(b)
    s.fix('a', nat), s.fix('b', boolean)
    out.append(('unused_nat_bool', s.sequent((), b.const('C'))))
    s = Builder(b)
    s.fix('a', nat), s.fix('b', nat), s.fix('c', boolean)
    out.append(('unused_mixed', s.sequent((), b.const('C'))))

    # k ≤ 1 and n ≤ 1: one leaf.
    s = Builder(b)
    x = s.fix('x', nat)
    out.append(('one_local_one_hyp', s.sequent((b.const('A', (), (x,)),), b.const('B', (), (x,)))))
    s = Builder(b)
    out.append(('closed', s.sequent((), b.const('C'))))

    # ({x}; ∅ ⊢ A x → B x) and ({x}; {A x} ⊢ B x): one K.
    s = Builder(b)
    x = s.fix('x', nat)
    out.append(('imp_in_conclusion', s.sequent((), b.imp(b.const('A', (), (x,)), b.const('B', (), (x,))))))
    s = Builder(b)
    x = s.fix('x', nat)
    out.append(('imp_as_hypothesis', s.sequent((b.const('A', (), (x,)),), b.const('B', (), (x,)))))

    # Type variables with a sort, under a λ, in a type argument.
    ord_ = b.tclass('Ord')
    a_ord, b_plain = b.tvar('a', (ord_,)), b.tvar('b')
    s = Builder(b)
    x, y = s.fix('x', a_ord), s.fix('y', b_plain)
    f = s.fix('f', b.arrow(a_ord, b_plain))
    body = b.lam(a_ord, b.const('eq', (b_plain,), (b.intern(b.head('app'), 0, (f, b.bvar(0))), y)))
    out.append(('sorted_tvars_lambda', s.sequent((b.const('Le', (a_ord,), (x, x)),), b.const('All', (a_ord,), (body,)))))

    # Polymorphic ACU over locals of a type variable: twins across a spine.
    s = Builder(b)
    gamma = b.tvar('g')
    xs = [s.fix(f'z{i}', gamma) for i in range(3)]
    out.append(('acu_polymorphic', s.sequent((b.const('PA', (gamma,), (b.const('plus', (gamma,), xs, acu=True),)),),
                                             b.const('PB', (gamma,), (xs[0],)))))

    # Twins in hypotheses of a 2-cycle: (a b) maps E(a,b) to E(b,a).
    s = Builder(b)
    a, c2 = s.fix('a', nat), s.fix('b', nat)
    out.append(('two_cycle', s.sequent((b.const('E', (), (a, c2)), b.const('E', (), (c2, a))), b.const('C'))))
    return out


# The vector files.

class Writer:
    def __init__(self, bank: Bank):
        self.bank = bank
        self.lines = []
        self.number = {}
        self.rows = {}

    def node(self, n) -> int:
        """The file number of node n, emitting it, its arguments and its local row first."""
        if n in self.number:
            return self.number[n]
        b = self.bank
        if b.is_local(n):
            depth, name, type_ = b.local_of(n)
            t = self.node(type_)
            row = b.payload(n)
            if row not in self.rows:
                self.rows[row] = len(self.rows)
                self.lines.append(f'local {self.rows[row]} {depth} {name.decode()} {t}')
            payload = f'i:{self.rows[row]:016x}'
            args = []
        else:
            args = [self.node(a) for a in b.args(n)]
            head = b.head_of(n)
            p = b.payload(n)
            payload = '-' if head.kind == NONE else (f'i:{p:016x}' if head.kind == IMMEDIATE else 'p:' + p.hex())
        i = len(self.number)
        self.number[n] = i
        fields = ['node', str(i), str(b.nodes[n][0]), payload, str(len(args)), *map(str, args),
                  f'{b.hashes[n]:016x}']
        self.lines.append(' '.join(fields))
        return i


def _label_text(label) -> str:
    mark, kind, body = label
    if kind == 0:
        return f'{mark} 0'
    if kind == 1:
        return f'{mark} 1 {body[0]}'
    key, name, p, count = body
    payload = f'i:{p[1]:016x}' if p[0] == 0 else ('p:' + p[1].hex() if p[0] == 1 else 'n')
    return f'{mark} 2 {key:016x} {name.decode()} {payload} {count}'


def vector_lines(build: str):
    bank = Bank(build)
    named = cases(bank)
    w = Writer(bank)
    body = []
    for name, s in named:
        r = canonical_closure(bank, s)
        num = w.node
        pi_b = binding_order(bank, s)
        hyps = bank.sort(s.hyps)
        body.append(f'case {name}')
        m = len(bank.tvars(closure(bank, s, pi_b, hyps)))
        body.append(' '.join(['sequent', str(len(pi_b)), *(str(num(x)) for x in pi_b), str(len(hyps)),
                              *(str(num(h)) for h in hyps), str(num(s.concl)), str(m)]))
        g = r.graph
        init = g.initial()
        for v in sorted(g.vertices, key=num):
            body.append(f'vertex {num(v)} {_label_text(g.label[v])} {init[v]} {r.root[v]}')
        for v in sorted(g.vertices, key=num):
            for label, x in g.out[v]:
                text = '*' if label == STAR else ('t' if label == THETA else str(label))
                body.append(f'edge {num(v)} {text} {num(x)}')
        for c in r.twin_classes:
            body.append(' '.join(['twins', str(len(c)), *(str(num(v)) for v in c)]))
        for path, members, states in r.searches:
            body.append(' '.join(['search', str(len(path)), *(str(num(p)) for p in path), str(len(members)),
                                  *(f'{num(y)}:{st}' for y, st in zip(members, states))]))
        for j, leaf in enumerate(r.leaves):
            body.append(' '.join(['leaf', str(j), str(len(leaf.path)), *(str(num(p)) for p in leaf.path),
                                  str(len(leaf.pi)), *(str(num(x)) for x in leaf.pi),
                                  str(len(leaf.sigma)), *(str(num(x)) for x in leaf.sigma),
                                  str(len(leaf.nu)), *(str(num(x)) for x in leaf.nu),
                                  str(num(leaf.candidate))]))
        for j, (a, c, mp) in enumerate(r.autos):
            pairs = sorted((num(x), num(y)) for x, y in mp.items())
            body.append(' '.join(['auto', str(j), str(a), str(c), *(f'{x}:{y}' for x, y in pairs)]))
        best = r.leaves[r.best]
        body.append(' '.join(['key', str(num(r.key)), str(r.best), str(len(best.order)),
                              *(str(num(t)) for t in best.order)]))
        body.append(f'end {name} {len(r.leaves)} {len(r.autos)} {len(r.searches)}')
    heads = [f'head {h.id} {h.name} {KIND_NAMES[h.kind]} {h.binder} {h.ntype} {int(h.acu)}' for h in bank.heads]
    return [f'closure-vectors {FORMAT} {build}', *heads, *w.lines, *body]


def summary(build='production'):
    bank = Bank(build)
    rows = []
    for name, s in cases(bank):
        r = canonical_closure(bank, s)
        rows.append((name, len(r.leaves), len(r.autos), bank.show(r.key)))
    return rows


def main(argv) -> int:
    if argv == []:
        for name, leaves, autos, key in summary():
            print(f'{name:28} leaves {leaves:3} autos {autos:3}  K = {key}')
        return 0
    if argv in (['--check'], ['--write']):
        status = 0
        for build in BUILDS:
            text = '\n'.join(vector_lines(build)) + '\n'
            path = VECTOR_FILES[build]
            if argv == ['--write']:
                path.write_text(text, encoding='utf-8')
                print(f'wrote {path.name}')
            elif not path.is_file() or path.read_text(encoding='utf-8') != text:
                print(f'{path.name} is missing or stale: run with --write', file=sys.stderr)
                status = 1
            else:
                print(f'{path.name} is up to date')
        return status
    print('usage: closure_reference.py [--check | --write]', file=sys.stderr)
    return 2


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
