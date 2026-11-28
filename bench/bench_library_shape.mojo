"""The shape of a proof-DAG library, per provider: what importing and rechecking one theorem would cost.

A measurement, not a gate: `pixi run bench-library-shape LIBRARY [--statements] [--through] [--limit N] [--tsv FILE]`.

It streams the current version's partitions in chain order and keeps the
rows in compact arrays: one tag byte per row, a `u32` offset into a byte
column of LEB128 back-distances to the rows it references (ST9.3), a `u16`
visit stamp, a saturating `u8` provider count and a proof-row flag: about
nine bytes per row plus the reference column. A head row (`DECL`,
`REF`, `PART`) keeps its declaration's index in that column instead. No
`DagBank` is built. Declarations come from section 2's ST1.4 bytes: their
reference tables and node counts. A core or profile declaration has no
bytes in the library; it counts as a leaf, and separately.

For each provider p, an export-table entry (a `Proven` with its proof):

- Sig(p): the declarations its ST1.4 record cites, transitively, with the
  `Instance` and `ClassRelation` declarations whose classes and type
  constructors are all in it (to a fixed point): an over-approximation of
  what its sorts' memberships could need. Proofs are not followed; a cited
  theorem contributes its statement only.
- Proof(p): the rows reachable from p's proof row, stopping at head rows,
  not following a `thm` row's premise (the cited theorem's own proof), and
  stopping at another provider's proof row: the converter cites an earlier
  theorem by sharing its proof row, not with `thm`. `--through` walks into
  those proofs instead (each proof inlined, transitively).
- Cite(p): the other providers' proof rows that walk stops at, with the
  `Axiom` and `Fact` declarations (and, with `--through`, the `Proven`
  ones) its rows name through a rule's `D` operand or a dependency set,
  not as a `THEORY` row's generator.

Import cost is Sig(p)'s statement and definition nodes plus p's statement
nodes (ST1.4 node-table entries); recheck cost adds |Proof(p)| rows and
the statement nodes of Cite(p). It prints their percentiles, the sharing
of proof rows across providers (Σ|Proof(p)| against |∪ Proof(p)|) and how
shared rows split by kind, overall and for rows in at least 2, 10 and 100
providers' proofs. `--limit N` measures the first N providers only;
`--tsv FILE` writes one line per provider.

`--statements` measures a statement-only import instead, from section 2
alone (no rows are decoded): for each provider of the manifest, its
declaration and the declarations its ST1.4 record cites by identity,
transitively; their count, their section-2 bytes and the distinct
sub-partitions whose section 2 holds them.
"""
from judgment_store._library_dir import _read_version
from std.collections import Array as InlineArray, Dict
from std.sys import argv, exit
from std.time import perf_counter_ns
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_CLASS, DECL_CLASS_RELATION, DECL_FACT, DECL_INSTANCE, DECL_PROVEN, RULE_THM
from judgment_store.errors import StoreError, StoreErrorKind
from judgment_store._identity_types import Identity
from judgment_store._manifest import PROVEN, _Manifest
from judgment_store._st9_codec import _Digest, _st9_decode_after, _st9_decode_exports_after
from judgment_store._st9_library import _digest, _read_file
from judgment_store._st9_partition import _st9_read_partition
from judgment_store._st9_rows import (
    _NONE, _S_PREMISE, _St9Rows, _St9Visitor, _T_APP, _T_BVAR, _T_CLASS, _T_CONTEXT, _T_DECL, _T_DSET,
    _T_HSET, _T_LAMBDA, _T_LET, _T_LITERAL, _T_LOCAL, _T_LOCAL_NODE, _T_PART, _T_POOL, _T_PROOF, _T_REF, _T_SPINE,
    _T_THEORY, _T_TVAR, _T_TYPE, _walk_row,
)

# Row categories for the report.
comptime _C_TYPE = 0
comptime _C_TERM = 1
comptime _C_POOL = 2
comptime _C_LOCAL = 3
comptime _C_CONTEXT = 4
comptime _C_SET = 5
comptime _C_THEORY = 6
comptime _C_HEAD = 7
comptime _C_PROOF = 8
comptime _CATS = 9


def _cat_name(c: Int) -> String:
    if c == _C_TYPE:
        return "type (TVAR, TYPE, CLASS)"
    if c == _C_TERM:
        return "term (other nodes)"
    if c == _C_POOL:
        return "POOL"
    if c == _C_LOCAL:
        return "LOCAL"
    if c == _C_CONTEXT:
        return "CONTEXT"
    if c == _C_SET:
        return "HSET, DSET"
    if c == _C_THEORY:
        return "THEORY"
    if c == _C_HEAD:
        return "DECL, REF, PART"
    return "PROOF"


@always_inline
def _category(tag: UInt8) -> Int:
    if tag == _T_TVAR or tag == _T_TYPE or tag == _T_CLASS:
        return _C_TYPE
    if tag <= _T_CLASS:
        return _C_TERM
    if tag == _T_POOL:
        return _C_POOL
    if tag == _T_LOCAL:
        return _C_LOCAL
    if tag == _T_CONTEXT:
        return _C_CONTEXT
    if tag == _T_HSET or tag == _T_DSET:
        return _C_SET
    if tag == _T_THEORY:
        return _C_THEORY
    if tag == _T_DECL or tag == _T_REF or tag == _T_PART:
        return _C_HEAD
    return _C_PROOF


@always_inline
def _is_head(tag: UInt8) -> Bool:
    return tag == _T_DECL or tag == _T_REF or tag == _T_PART


struct _Scan(_St9Visitor):
    """A visitor over one decoded row's operands (`_walk_row`): its references and its section position."""

    var ops: List[UInt64]
    var at: Int
    var refs: List[UInt64]
    var streams: List[Int]
    var pos: UInt64

    def __init__(out self):
        self.ops = List[UInt64]()
        self.at = 0
        self.refs = List[UInt64]()
        self.streams = List[Int]()
        self.pos = 0

    def reset(mut self, rows: _St9Rows, r: Int):
        self.ops.clear()
        var s = rows.op_start(r)
        for i in range(rows.op_count(r)):
            self.ops.append(rows.ops[s + i])
        self.at = 0
        self.refs.clear()
        self.streams.clear()
        self.pos = 0

    def _take(mut self) raises StoreError -> UInt64:
        if self.at >= len(self.ops):
            raise StoreError(StoreErrorKind.FORMAT, "a row's operands end before its grammar")
        self.at += 1
        return self.ops[self.at - 1]

    def _ref(mut self, stream: Int) raises StoreError:
        var x = self._take()
        if x != _NONE:
            self.refs.append(x)
            self.streams.append(stream)

    def back(mut self, stream: Int, kind: Int) raises StoreError:
        self._ref(stream)

    def opt_back(mut self, stream: Int, kind: Int) raises StoreError:
        self._ref(stream)

    def delta(mut self, stream: Int, kind: Int) raises StoreError:
        self._ref(stream)

    def value(mut self, stream: Int, low: UInt64, limit: UInt64) raises StoreError -> Int:
        return Int(self._take())

    def adjacent(mut self, stream: Int, kind: Int) raises StoreError:
        self._ref(stream)

    def count(mut self, target: Int, minimum: Int) raises StoreError -> Int:
        return Int(self._take())

    def set(mut self, n: Int, kind: Int) raises StoreError:
        for _ in range(n):
            self._ref(6)

    def position(mut self, which: Int) raises StoreError:
        self.pos = self._take()

    def serial(mut self) raises StoreError:
        _ = self._take()

    def raw_bytes(mut self, n: Int) raises StoreError:
        pass


@always_inline
def _put_varint(mut out: List[UInt8], v: UInt64):
    var x = v
    while x >= 0x80:
        out.append(UInt8(x & 0x7F) | 0x80)
        x >>= 7
    out.append(UInt8(x))


struct _Decl(Copyable, Movable):
    var core: Bool
    var kind: UInt8
    var nodes: Int
    var refs: List[Int]
    var partition: Int
    """The sub-partition whose section 2 holds it; -1 for a core or profile declaration."""
    var bytes: Int
    """Its section-2 entry: identity, length and ST1.4 bytes."""

    def __init__(out self, core: Bool, kind: UInt8, nodes: Int, var refs: List[Int], partition: Int = -1, bytes: Int = 0):
        self.core = core
        self.kind = kind
        self.nodes = nodes
        self.refs = refs^
        self.partition = partition
        self.bytes = bytes


struct _Provider(Copyable, Movable):
    var name: String
    var decl: Int
    var proof: Int

    def __init__(out self, name: String, decl: Int, proof: Int):
        self.name = name
        self.decl = decl
        self.proof = proof


def _u32_at(data: Span[UInt8, _], at: Int) raises -> Int:
    if at + 4 > len(data):
        raise Error("truncated u32 at byte " + String(at))
    var v = 0
    for i in range(4):
        v |= Int(data[at + i]) << (8 * i)
    return v


def _identity_at(data: Span[UInt8, _], at: Int) raises -> Identity:
    if at + 32 > len(data):
        raise Error("truncated identity at byte " + String(at))
    var id = Identity(_digest_zero())
    for j in range(32):
        id.bytes[j] = data[at + j]
    return id


def _digest_zero() -> InlineArray[UInt8, 32]:
    return InlineArray[UInt8, 32](fill=0)


struct _Library(Movable):
    var tags: List[UInt8]
    var off: List[UInt32]
    var edges: List[UInt8]
    var decls: List[_Decl]
    var index: Dict[Identity, Int]
    var providers: List[_Provider]
    var core: Int

    def __init__(out self):
        self.tags = List[UInt8]()
        self.off = List[UInt32]()
        self.off.append(0)
        self.edges = List[UInt8]()
        self.decls = List[_Decl]()
        self.index = Dict[Identity, Int]()
        self.providers = List[_Provider]()
        self.core = 0

    def resolve(self, id: Identity) raises -> Int:
        var found = self.index.get(id)
        if not found:
            raise Error("a declaration cites an identity the library has not declared: " + String(id))
        return found.value()

    def add_partition(mut self, file: List[UInt8], root: Optional[Identity], declarations: Int, k: Int, rows_too: Bool,
                      mut budget: Budget) raises:
        var sections = _st9_read_partition(file, budget)
        # Section 1: the imports in sorted order; an identity not yet seen is a core or profile declaration.
        ref s1 = sections.contents[0]
        var nimports = _u32_at(s1, 0)
        var imports = List[Int](capacity=nimports)
        for i in range(nimports):
            var id = _identity_at(s1, 4 + 32 * i)
            var found = self.index.get(id)
            if found:
                imports.append(found.value())
            else:
                var k = len(self.decls)
                self.decls.append(_Decl(True, 255, 0, List[Int]()))
                self.index[id] = k
                self.core += 1
                imports.append(k)
        # Section 2: the own declarations' ST1.4 bytes: form tag, reference table, node table.
        ref s2 = sections.contents[1]
        var n = _u32_at(s2, 0)
        var at = 4
        var first_own = len(self.decls)
        for _ in range(n):
            var id = _identity_at(s2, at)
            var length = _u32_at(s2, at + 32)
            var b = at + 36
            var kind = s2[b] - 32
            var nrefs = _u32_at(s2, b + 1)
            var refs = List[Int](capacity=nrefs)
            for r in range(nrefs):
                var x = self.resolve(_identity_at(s2, b + 5 + 36 * r))
                if x not in refs:
                    refs.append(x)
            var nodes = _u32_at(s2, b + 5 + 36 * nrefs)
            self.index[id] = len(self.decls)
            self.decls.append(_Decl(False, kind, nodes, refs^, k, 36 + length))
            at = b + length
        if not rows_too:
            return
        # Sections 5 and 8: the rows, numbered after the chain's.
        var digest = Optional[_Digest](None)
        if root:
            digest = Optional(_digest(root.value()))
        var rows = _st9_decode_after(sections.directory, sections.blocks, digest, Span(self.tags), nimports,
                                     declarations, budget)
        # Section 10: the providers, by section-2 position and proof row.
        var exports = _st9_decode_exports_after(sections.contents[9], rows, Span(self.tags), declarations, budget)
        for e in exports:
            self.providers.append(_Provider(e.name, first_own + e.declaration, e.proof))
        var scan = _Scan()
        for r in range(rows.base, rows.end()):
            var tag = rows.tag(r)
            scan.reset(rows, r)
            _walk_row(scan, tag)
            self.tags.append(tag)
            if tag == _T_DECL:
                _put_varint(self.edges, UInt64(first_own + Int(scan.pos)))
            elif tag == _T_REF:
                _put_varint(self.edges, UInt64(imports[Int(scan.pos)]))
            elif tag == _T_PART:
                # Its own DECL row: the declaration is that row's.
                var d = self.head_decl(Int(scan.refs[0]))
                _put_varint(self.edges, UInt64(d))
            else:
                var thm = tag == _T_PROOF + RULE_THM
                for i in range(len(scan.refs)):
                    if thm and scan.streams[i] == _S_PREMISE:
                        continue  # the cited theorem's own proof: a citation, not this proof's rows
                    _put_varint(self.edges, UInt64(r) - scan.refs[i])
            if len(self.edges) > Int(UInt32.MAX):
                raise Error("the reference column passed 4 GiB: widen the offsets")
            self.off.append(UInt32(len(self.edges)))

    def head_decl(self, row: Int) -> Int:
        var at = Int(self.off[row])
        var v = 0
        var shift = 0
        while True:
            var b = self.edges[at]
            v |= Int(b & 0x7F) << shift
            at += 1
            if b < 0x80:
                break
            shift += 7
        return v


struct _Stats(Movable):
    var rows: List[Int]
    var cats: List[Int]

    def __init__(out self):
        self.rows = List[Int]()
        self.cats = List[Int]()
        for _ in range(_CATS):
            self.cats.append(0)


def _percentiles(label: String, var xs: List[Int]):
    if len(xs) == 0:
        print(label, ": none")
        return
    sort(xs)
    var n = len(xs)
    var total = 0
    for x in xs:
        total += x
    print(label, ": p50", xs[n // 2], "| p90", xs[min(n - 1, (n * 9) // 10)], "| p99", xs[min(n - 1, (n * 99) // 100)],
          "| max", xs[n - 1], "| mean", total // n, "| sum", total)


def _signature(lib: _Library, decl: Int, sorted_decls: List[Int], mut sig_mark: List[Int], mut stack: List[Int],
               pi: Int) -> List[Int]:
    """The declarations `decl`'s record cites, transitively, closed under the instances and class relations whose
    non-theorem references are all in it; `sig_mark` entries equal to `pi` mark membership."""
    var sig = List[Int]()
    stack.clear()
    for x in lib.decls[decl].refs:
        if sig_mark[x] != pi:
            sig_mark[x] = pi
            stack.append(x)
    var changed = True
    while changed:
        while len(stack) > 0:
            var d = stack.pop()
            sig.append(d)
            for x in lib.decls[d].refs:
                if sig_mark[x] != pi:
                    sig_mark[x] = pi
                    stack.append(x)
        changed = False
        for d in sorted_decls:
            if sig_mark[d] == pi or d == decl:
                continue
            var all_in = True
            for x in lib.decls[d].refs:
                var k = lib.decls[x].kind
                if not lib.decls[x].core and (k == DECL_PROVEN or k == DECL_AXIOM or k == DECL_FACT):
                    continue
                if sig_mark[x] != pi:
                    all_in = False
                    break
            if all_in:
                sig_mark[d] = pi
                stack.append(d)
                changed = True
    return sig^


def _statement_import(lib: _Library, m: _Manifest, path: String, tsv: String) raises:
    """A statement-only import per provider: its declaration and every declaration its ST1.4 record cites by
    identity, transitively (section 2 alone). Prints the closure's declarations, section-2 bytes and the distinct
    sub-partitions whose section 2 holds them, as percentiles over the manifest's library providers."""
    var seen = Dict[Int, Bool]()
    var provs = List[Int]()
    var kinds = List[UInt8]()
    for st in m.statements:
        if not st.partition:
            continue
        var found = lib.index.get(st.provider.identity)
        if not found:
            raise Error("a provider the partitions do not declare: " + String(st.provider.identity))
        var d = found.value()
        if d in seen:
            continue
        seen[d] = True
        provs.append(d)
        kinds.append(st.kind)
    var mark = List[Int](length=len(lib.decls), fill=-1)
    var pmark = List[Int](length=len(m.partitions), fill=-1)
    var stack = List[Int]()
    # The class layer (D2): every Class, ClassRelation and Instance declaration and what they cite, transitively.
    var in_layer = List[Bool](length=len(lib.decls), fill=False)
    for d in range(len(lib.decls)):
        var k = lib.decls[d].kind
        if not lib.decls[d].core and (k == DECL_CLASS or k == DECL_CLASS_RELATION or k == DECL_INSTANCE):
            in_layer[d] = True
            stack.append(d)
    var layer_decls = 0
    var layer_bytes = 0
    var layer_parts = List[Bool](length=len(m.partitions), fill=False)
    var layer_kinds = 0
    while len(stack) > 0:
        var d = stack.pop()
        if lib.decls[d].core:
            continue
        layer_decls += 1
        layer_bytes += lib.decls[d].bytes
        layer_parts[lib.decls[d].partition] = True
        var k = lib.decls[d].kind
        if k == DECL_CLASS or k == DECL_CLASS_RELATION or k == DECL_INSTANCE:
            layer_kinds += 1
        for r in lib.decls[d].refs:
            if not in_layer[r]:
                in_layer[r] = True
                stack.append(r)
    var layer_partitions = 0
    for x in layer_parts:
        if x:
            layer_partitions += 1
    var with_counts = List[Int]()
    var with_bytes = List[Int]()
    var with_parts = List[Int]()
    var counts = List[Int]()
    var bytes = List[Int]()
    var parts = List[Int]()
    var cores = List[Int]()
    var proven_counts = List[Int]()
    var proven_bytes = List[Int]()
    var proven_parts = List[Int]()
    var lines = List[String]()
    for i in range(len(provs)):
        var p = provs[i]
        var n = 0
        var b = 0
        var np = 0
        var nc = 0
        var extra_n = 0
        var extra_b = 0
        var extra_p = 0
        stack.clear()
        stack.append(p)
        mark[p] = i
        while len(stack) > 0:
            var d = stack.pop()
            ref x = lib.decls[d]
            if x.core:
                nc += 1
            else:
                n += 1
                b += x.bytes
                if not in_layer[d]:
                    extra_n += 1
                    extra_b += x.bytes
                if pmark[x.partition] != i:
                    pmark[x.partition] = i
                    np += 1
                    if not layer_parts[x.partition]:
                        extra_p += 1
            for r in x.refs:
                if mark[r] != i:
                    mark[r] = i
                    stack.append(r)
        with_counts.append(layer_decls + extra_n)
        with_bytes.append(layer_bytes + extra_b)
        with_parts.append(layer_partitions + extra_p)
        counts.append(n)
        bytes.append(b)
        parts.append(np)
        cores.append(nc)
        if kinds[i] == PROVEN:
            proven_counts.append(n)
            proven_bytes.append(b)
            proven_parts.append(np)
        if tsv:
            lines.append(String(p, "\t", Int(kinds[i]), "\t", lib.decls[p].partition, "\t", n, "\t", b, "\t", np, "\t", nc))
    var library_bytes = 0
    var library_decls = 0
    for d in lib.decls:
        if not d.core:
            library_bytes += d.bytes
            library_decls += 1
    print()
    print("library:", path, "|", len(m.partitions), "partitions,", library_decls, "declarations,", library_bytes,
          "section-2 bytes,", lib.core, "core or profile;", len(provs), "providers (", len(proven_counts), "PROVEN )")
    print("statement-only import: the provider's declaration and its ST1.4 citations by identity, transitively")
    _percentiles("declarations (library)", counts^)
    _percentiles("section-2 bytes", bytes^)
    _percentiles("distinct sub-partitions' section 2", parts^)
    _percentiles("core or profile declarations reached", cores^)
    _percentiles("PROVEN providers: declarations", proven_counts^)
    _percentiles("PROVEN providers: section-2 bytes", proven_bytes^)
    _percentiles("PROVEN providers: distinct sub-partitions", proven_parts^)
    print("class layer (D2):", layer_kinds, "Class, ClassRelation and Instance declarations;", layer_decls,
          "declarations with what they cite,", layer_bytes, "section-2 bytes, in", layer_partitions, "sub-partitions")
    _percentiles("with the class layer: declarations", with_counts^)
    _percentiles("with the class layer: section-2 bytes", with_bytes^)
    _percentiles("with the class layer: distinct sub-partitions", with_parts^)
    if tsv:
        with open(tsv, "w") as f:
            f.write("declaration\tkind\tpartition\tclosure_decls\tsection2_bytes\tpartitions\tcore\n")
            for line in lines:
                f.write(line + "\n")
        print("per-provider table:", tsv)


def _rss_mib() -> Int:
    try:
        with open("/proc/self/status", "r") as f:
            for line in f.read().split("\n"):
                if line.startswith("VmHWM:"):
                    var parts = line.split()
                    return Int(String(parts[1])) // 1024
    except:
        pass
    return -1


def _seconds(start: Int) -> Float64:
    return Float64(Int(perf_counter_ns()) - start) / 1e9


def main() raises:
    var args = List[String]()
    for a in argv():
        args.append(String(a))
    if len(args) < 2:
        print("usage: bench_library_shape LIBRARY [--statements] [--through] [--limit N] [--tsv FILE]")
        exit(2)
    var path = args[1]
    var limit = -1
    var tsv = String()
    var through = False
    var statements = False
    var i = 2
    while i < len(args):
        if args[i] == "--limit" and i + 1 < len(args):
            limit = Int(args[i + 1])
            i += 2
        elif args[i] == "--statements":
            statements = True
            i += 1
        elif args[i] == "--through":
            through = True
            i += 1
        elif args[i] == "--tsv" and i + 1 < len(args):
            tsv = args[i + 1]
            i += 2
        else:
            print("unknown argument", args[i])
            exit(2)
    var budget = Budget(UInt64.MAX)
    var start = Int(perf_counter_ns())
    var version = _read_version(path, None, budget)
    ref m = version.manifest
    var lib = _Library()
    for k in range(len(m.partitions)):
        ref p = m.partitions[k]
        var file = _read_file(String(path, "/parts/", p.file, ".jlp"))
        lib.add_partition(file, p.root, p.declarations, k, not statements, budget)
        if k % 10 == 9 or k + 1 == len(m.partitions):
            print("read", k + 1, "of", len(m.partitions), "partitions:", len(lib.tags), "rows,", len(lib.edges),
                  "reference bytes,", len(lib.decls), "declarations,", lib.core, "core,", len(lib.providers),
                  "providers;", _seconds(start), "s, peak RSS", _rss_mib(), "MiB")
    if statements:
        _statement_import(lib, m, path, tsv)
        print("time", _seconds(start), "s, peak RSS", _rss_mib(), "MiB")
        return
    var nrows = len(lib.tags)
    var ndecls = len(lib.decls)
    # Each provider's proof row: where a walk stops, as a citation, unless `--through`.
    var is_proof = List[Bool](length=nrows, fill=False)
    var provider_of = Dict[Int, Int]()
    for k in range(len(lib.providers)):
        if not is_proof[lib.providers[k].proof]:
            is_proof[lib.providers[k].proof] = True
            provider_of[lib.providers[k].proof] = k
    # Per-row state: a visit stamp (u16, cleared on wrap) and a saturating provider count.
    var stamp = List[UInt16](length=nrows, fill=0)
    var shared = List[UInt8](length=nrows, fill=0)
    var dstamp = List[Int](length=ndecls, fill=-1)
    var sig_mark = List[Int](length=ndecls, fill=-1)
    # Instances and class relations, for the sort closure of Sig.
    var sorted_decls = List[Int]()
    for d in range(ndecls):
        if not lib.decls[d].core and (lib.decls[d].kind == DECL_INSTANCE or lib.decls[d].kind == DECL_CLASS_RELATION):
            sorted_decls.append(d)
    var nprov = len(lib.providers) if limit < 0 else min(limit, len(lib.providers))
    var import_cost = List[Int]()
    var recheck_cost = List[Int]()
    var proof_sizes = List[Int]()
    var sig_sizes = List[Int]()
    var cite_sizes = List[Int]()
    var decl_cite_sizes = List[Int]()
    var core_cites = List[Int]()
    var total_proof = 0
    var lines = List[String]()
    var stack = List[Int]()
    var cur: UInt16 = 0
    var mark = 0
    var walk = Int(perf_counter_ns())
    for pi in range(nprov):
        ref pv = lib.providers[pi]
        if cur == UInt16.MAX:
            for r in range(nrows):
                stamp[r] = 0
            cur = 0
        cur += 1
        # Proof(p) and the declarations at its boundary.
        var proof_rows = 0
        var cites = 0
        var decl_cites = 0
        var core_cited = 0
        var cite_nodes = 0
        stack.clear()
        stack.append(pv.proof)
        stamp[pv.proof] = cur
        while len(stack) > 0:
            var r = stack.pop()
            proof_rows += 1
            if shared[r] < 255:
                shared[r] += 1
            var at = Int(lib.off[r])
            var end = Int(lib.off[r + 1])
            var from_theory = lib.tags[r] == _T_THEORY
            while at < end:
                var v = 0
                var shift = 0
                while True:
                    var b = lib.edges[at]
                    v |= Int(b & 0x7F) << shift
                    at += 1
                    if b < 0x80:
                        break
                    shift += 7
                var t = r - v
                if stamp[t] == cur:
                    continue
                if from_theory and _is_head(lib.tags[t]):
                    continue  # a theory's generators: where the proof is checked, not what it cites
                stamp[t] = cur
                if not through and is_proof[t]:
                    # Another provider's proof: a cited theorem, whose statement the recheck reads.
                    cites += 1
                    cite_nodes += lib.decls[lib.providers[provider_of[t]].decl].nodes
                    continue
                if _is_head(lib.tags[t]):
                    var d = lib.head_decl(t)
                    if dstamp[d] != pi:
                        dstamp[d] = pi
                        if lib.decls[d].core:
                            core_cited += 1
                        elif d != pv.decl and (lib.decls[d].kind == DECL_PROVEN or lib.decls[d].kind == DECL_AXIOM
                                               or lib.decls[d].kind == DECL_FACT):
                            decl_cites += 1
                            if lib.decls[d].kind != DECL_PROVEN or through:
                                cites += 1
                                cite_nodes += lib.decls[d].nodes
                    continue
                stack.append(t)
        total_proof += proof_rows
        # Sig(p): the declarations its record cites, transitively, then the sort closure.
        var sig = _signature(lib, pv.decl, sorted_decls, sig_mark, stack, mark)
        mark += 1
        var sig_nodes = 0
        for d in sig:
            sig_nodes += lib.decls[d].nodes
        var stmt = lib.decls[pv.decl].nodes
        import_cost.append(sig_nodes + stmt)
        recheck_cost.append(proof_rows + sig_nodes + stmt + cite_nodes)
        proof_sizes.append(proof_rows)
        sig_sizes.append(len(sig))
        cite_sizes.append(cites)
        decl_cite_sizes.append(decl_cites)
        core_cites.append(core_cited)
        if tsv:
            lines.append(String(pv.name, "\t", proof_rows, "\t", len(sig), "\t", sig_nodes, "\t", stmt, "\t", cites, "\t",
                                cite_nodes, "\t", core_cited))
        if pi % 500 == 499:
            print("walked", pi + 1, "of", nprov, "providers;", _seconds(walk), "s")
    var all_import = List[Int]()
    for d in range(ndecls):
        if lib.decls[d].core:
            continue
        var sig = _signature(lib, d, sorted_decls, sig_mark, stack, mark)
        mark += 1
        var n = lib.decls[d].nodes
        for x in sig:
            n += lib.decls[x].nodes
        all_import.append(n)
    print()
    print("library:", path, "|", len(m.partitions), "partitions,", nrows, "rows,", ndecls - lib.core, "declarations,",
          lib.core, "core or profile,", len(lib.providers), "providers,", nprov, "measured")
    print("units: import and recheck costs add ST1.4 node-table entries (statements, definitions) and rows (proofs)")
    print("Proof(p):", "through other providers' proofs (inlined)" if through else "stopping at other providers' proof rows (cited)")
    _percentiles("import cost (Sig nodes + statement nodes)", import_cost^)
    _percentiles("import cost of every library declaration", all_import^)
    _percentiles("recheck cost (Proof rows + Sig + statement + Cite statements)", recheck_cost^)
    _percentiles("|Proof(p)| rows", proof_sizes^)
    _percentiles("|Sig(p)| declarations", sig_sizes^)
    _percentiles("|Cite(p)| theorems cited", cite_sizes^)
    _percentiles("library theorems named by a D operand or dependency set", decl_cite_sizes^)
    _percentiles("core or profile declarations at the proof boundary", core_cites^)
    # Sharing of proof rows.
    var union = 0
    var all_cats = List[Int](length=_CATS, fill=0)
    var union_cats = List[Int](length=_CATS, fill=0)
    var thresholds: List[Int] = [2, 10, 100]
    var at_least = List[List[Int]]()
    var rows_at_least = List[Int]()
    for _ in range(len(thresholds)):
        at_least.append(List[Int](length=_CATS, fill=0))
        rows_at_least.append(0)
    for r in range(nrows):
        var c = _category(lib.tags[r])
        all_cats[c] += 1
        var n = Int(shared[r])
        if n == 0:
            continue
        union += 1
        union_cats[c] += 1
        for k in range(len(thresholds)):
            if n >= thresholds[k]:
                at_least[k][c] += 1
                rows_at_least[k] += 1
    print()
    print("sharing: Σ|Proof(p)|", total_proof, "| |∪ Proof(p)|", union, "| duplication factor",
          Float64(total_proof) / Float64(max(union, 1)))
    print("rows by kind: library | in some proof | in ≥2 | in ≥10 | in ≥100 providers' proofs")
    for c in range(_CATS):
        print("  ", _cat_name(c), ":", all_cats[c], "|", union_cats[c], "|", at_least[0][c], "|", at_least[1][c], "|",
              at_least[2][c])
    print("   total :", nrows, "|", union, "|", rows_at_least[0], "|", rows_at_least[1], "|", rows_at_least[2])
    print("time", _seconds(start), "s, peak RSS", _rss_mib(), "MiB")
    if tsv:
        with open(tsv, "w") as f:
            f.write("name\tproof_rows\tsig_decls\tsig_nodes\tstatement_nodes\tcites\tcite_nodes\tcore_at_boundary\n")
            for line in lines:
                f.write(line + "\n")
        print("per-provider table:", tsv)
