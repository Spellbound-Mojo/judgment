"""Proof citations (ST9.1): the declarations each stored proof names, by one forward pass over a chain.

For a `PROOF` row r, C(r) is the set of declarations r's `D` operands name,
through their `DECL` or `REF` rows, together with C(j) for each `J` operand
j of r, except a `thm` row's `J`, which is the cited theorem's own proof. A
row's operands name only earlier rows of its chain, so `_St9Cites.add`
computes C for a sub-partition's rows from the sets of the rows before it:
each distinct set is stored once, as a sorted list of citation keys, and the
union of two stored sets is cached, so the work is linear in the rows and
the stored sets rather than in the sum of the proofs' sizes, which shared
rows make quadratic.

The writer runs the pass as it publishes each sub-partition and the loader
as it decodes each. Both read the same rows (`_St9Rows`), so they agree by
construction; tests compare the result with a separate per-theorem walk. Sets are kept by
identity; which of them section 7 lists, and at which positions, is the
caller's (`_st9_proof_positions`): core declarations are not listed.
"""

from std.collections import Dict
from termbank.dag import RULE_THM, proof_layout
from .errors import StoreError, StoreErrorKind
from ._identity_types import Identity
from ._st9_rows import _St9Rows, _T_DECL, _T_PROOF, _T_REF

struct _St9Cites(Copyable, Movable):
    """The citation sets of a chain's `PROOF` rows, and each export's proof citations as they are computed."""

    var row_set: List[UInt32]
    """Each row's set number, by row number in the current chain; 0, the empty set, for a row that is not a proof."""
    var sets: List[List[UInt32]]
    """The distinct sets, each a strictly increasing list of citation keys; set 0 is empty."""
    var interned: Dict[String, Int]
    """A set's elements, written out, to its number."""
    var unions: Dict[Int, Int]
    """The union of two set numbers (the smaller in the high half) to its number."""
    var key_of: Dict[Identity, Int]
    """A cited declaration's identity to its citation key."""
    var ids: List[Identity]
    """Each citation key's identity."""
    var exports: Dict[Identity, Int]
    """Each export's declaration to the set number of its proof row."""

    def __init__(out self):
        self.row_set = List[UInt32]()
        self.sets = List[List[UInt32]]()
        self.sets.append(List[UInt32]())
        self.interned = Dict[String, Int]()
        self.unions = Dict[Int, Int]()
        self.key_of = Dict[Identity, Int]()
        self.ids = List[Identity]()
        self.exports = Dict[Identity, Int]()

    def new_chain(mut self):
        """Start a chain whose rows are numbered from 0 (a first or a detached sub-partition, ST9.1)."""
        self.row_set.clear()

    def add(mut self, rows: _St9Rows, own: Span[mut=False, Identity, _], imports: List[Identity],
            exports: List[Tuple[Int, Int]]) raises StoreError:
        """The sets of a sub-partition's rows, numbered from `rows.base`, and its exports' proof citations.

        A row numbered at or above `rows.base` that an earlier call computed,
        for a sub-partition the writer took back and cut again, is computed
        again.

        Args:
            rows: The sub-partition's rows.
            own: Its section 2's identities: a `DECL` row's first operand is a position here.
            imports: Its section 1's identities: a `REF` row's first operand is a position here.
            exports: Each export's section-2 position and proof row.

        Raises:
            StoreError: `FORMAT` for a `J` operand that does not name an earlier row of the chain, or a `D` operand
                that names no `DECL` or `REF` row of the sub-partition.
        """
        if rows.base > len(self.row_set):
            raise StoreError(StoreErrorKind.FORMAT, "proof citations: a sub-partition's rows do not follow the chain's")
        self.row_set.resize(rows.base, 0)
        var premises = List[Int]()
        for r in range(rows.base, rows.end()):
            var tag = rows.tag(r)
            if tag < _T_PROOF:
                self.row_set.append(0)
                continue
            premises.clear()
            var layout = proof_layout(tag - _T_PROOF).as_bytes()
            var thm = tag - _T_PROOF == RULE_THM
            var at = 0
            var i = 0
            while i < len(layout):
                var c = layout[i]
                var grouped = c == 42 or c == 63  # `*` and `?`: a count, then the group's letters that many times
                var count = 1
                var lo = i
                var hi = i + 1
                if grouped:
                    count = Int(rows.op(r, at))
                    at += 1
                    lo = i + 1
                    hi = lo
                    while layout[hi] != 59:
                        hi += 1
                for _ in range(count):
                    for j in range(lo, hi):
                        var letter = layout[j]
                        var q = Int(rows.op(r, at))
                        at += 1
                        if letter == 74 and not thm:  # `J`, but not a `thm` row's: the cited theorem's own proof
                            if q < 0 or q >= r:
                                raise StoreError(StoreErrorKind.FORMAT, String("proof citations: row ", r,
                                                 "'s premise is not an earlier row"))
                            premises.append(Int(self.row_set[q]))
                        elif letter == 68:  # `D`
                            premises.append(self._singleton(self._key(rows, r, q, own, imports)))
                i = hi + 1 if grouped else i + 1
            var cur = 0
            for s in premises:
                cur = self._union(cur, s)
            self.row_set.append(UInt32(cur))
        for e in exports:
            var position = e[0]
            var proof = e[1]
            if position < 0 or position >= len(own) or proof < 0 or proof >= len(self.row_set):
                raise StoreError(StoreErrorKind.FORMAT, "proof citations: an export outside its sub-partition")
            self.exports[own[position]] = Int(self.row_set[proof])

    def cites(self, declaration: Identity) -> List[Identity]:
        """The proof citations computed for an export's declaration, unordered; empty when it has none."""
        var out = List[Identity]()
        var s = self.exports.get(declaration)
        if s:
            for k in self.sets[s.value()]:
                out.append(self.ids[Int(k)])
        return out^

    def _key(mut self, rows: _St9Rows, r: Int, q: Int, own: Span[mut=False, Identity, _], imports: List[Identity]) raises StoreError -> Int:
        if q < rows.base or q >= rows.end() or (rows.tag(q) != _T_DECL and rows.tag(q) != _T_REF):
            raise StoreError(StoreErrorKind.FORMAT, String("proof citations: row ", r,
                             "'s declaration operand names no DECL or REF row of its sub-partition"))
        var at = Int(rows.op(q, 0))
        var decl = rows.tag(q) == _T_DECL
        if at < 0 or at >= (len(own) if decl else len(imports)):
            raise StoreError(StoreErrorKind.FORMAT, String("proof citations: row ", q, " names no declaration"))
        var id = own[at] if decl else imports[at]
        var k = self.key_of.get(id)
        if k:
            return k.value()
        var key = len(self.ids)
        self.key_of[id] = key
        self.ids.append(id)
        return key

    def _singleton(mut self, key: Int) -> Int:
        var name = String("s", key)
        var got = self.interned.get(name)
        if got:
            return got.value()
        var n = len(self.sets)
        self.sets.append([UInt32(key)])
        self.interned[name] = n
        return n

    def _union(mut self, a: Int, b: Int) -> Int:
        if a == b or b == 0:
            return a
        if a == 0:
            return b
        var lo = min(a, b)
        var hi = max(a, b)
        var pair = (lo << 32) | hi
        var got = self.unions.get(pair)
        if got:
            return got.value()
        var merged = List[UInt32](capacity=len(self.sets[lo]) + len(self.sets[hi]))
        ref x = self.sets[lo]
        ref y = self.sets[hi]
        var i = 0
        var j = 0
        while i < len(x) or j < len(y):
            if j >= len(y) or (i < len(x) and x[i] < y[j]):
                merged.append(x[i])
                i += 1
            elif i >= len(x) or y[j] < x[i]:
                merged.append(y[j])
                j += 1
            else:
                merged.append(x[i])
                i += 1
                j += 1
        var result: Int
        if len(merged) == len(x):
            result = lo
        elif len(merged) == len(y):
            result = hi
        else:
            var name = String("m")
            for k in merged:
                name += String(",", k)
            var found = self.interned.get(name)
            if found:
                result = found.value()
            else:
                result = len(self.sets)
                self.sets.append(merged^)
                self.interned[name] = result
        self.unions[pair] = result
        return result


def _st9_proof_positions(cited: List[Identity], index: Dict[Identity, Int], profile: Dict[Identity, Int],
                         entries: Int) -> List[Int]:
    """Proof citations as section 7 lists them (ST7.3): a section-7 entry's position, or `entries` plus a profile
    declaration's position in the header's list; core declarations, in neither, are left out. Strictly increasing."""
    var out = List[Int]()
    for id in cited:
        var at = index.get(id)
        if at:
            out.append(at.value())
        else:
            var p = profile.get(id)
            if p:
                out.append(entries + p.value())
    sort(out)
    return out^
