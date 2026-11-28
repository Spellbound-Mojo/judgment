"""The canonical closure `K` against the independent reference's vectors (Definition Q-3d; the vectors of KC1.14).

The test reads tests/reference/closure_vectors.txt (closure_vectors_weak.txt in
the `weak_hash` build), builds its heads, `LOCAL` rows and nodes in a test bank,
checks each node's structural hash against the file, and for each case runs
`produce_canonical` on the case's sequent with tracing on. It then writes the
graph, the initial and stable colours, the twin classes, the search nodes,
the leaves, the automorphisms, the key and the counts in the file's format,
and compares them with the file line by line. The format is described in
tests/reference/closure_reference.py.

The bank gives each constant the type parameters its head line counts and
each ACU head an ACU operator declaration, so that the checker's canonical
construction flattens and sorts the same spines as the reference.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.sys import get_defined_string
from std.testing import assert_equal, assert_true

from checker_support import MemBank, MemView, _key
from support.vectors import hex_of, parse_bytes, parse_hex
from judgment_core.checker_base import (
    NONE, Ref, DEP_LOCAL, dep_item, is_scratch,
    K_BOUND, K_LOCAL, K_LAMBDA, K_LET, K_APPLY, K_TVAR, K_CONSTANT, K_TYPE_CONSTRUCTOR, K_CLASS,
    PAYLOAD_NONE, PAYLOAD_IMMEDIATE, PAYLOAD_POOLED, LOCAL_FLAG, TVAR_FLAG,
    DECL_TYPE_CONSTRUCTOR, DECL_CONSTANT, DECL_ACU_OPERATOR, DECL_CLASS, ENTRY_NONE, ENTRY_FIX,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from termbank.dag import CoreIds
from judgment_core.checker_rules import produce_canonical
from judgment_core.checker_closure import CanonicalClosure, STAR, THETA, KIND_LOCAL, KIND_TVAR, VISITED, TWIN

comptime WEAK = get_defined_string["TEST_VARIANT", ""]() == "weak_hash"
comptime VECTOR_FILE = "tests/reference/closure_vectors_weak.txt" if WEAK else "tests/reference/closure_vectors.txt"
"""The vector file of this build, relative to the repository root."""


def _hex16(x: UInt64) -> String:
    comptime digits = "0123456789abcdef"
    var out = String()
    for i in range(15, -1, -1):
        out += String(digits[byte = Int((x >> UInt64(4 * i)) & 15)])
    return out


struct _Bank(Movable):
    """The vector file's heads, rows and nodes in a test bank, with the maps between the two numberings."""

    var bank: ArcPointer[MemBank]
    var thy: UInt32
    var heads: List[UInt32]
    """File head → bank head."""
    var nodes: List[UInt32]
    """File node → bank node."""
    var number: Dict[UInt64, Int]
    """Bank node → file node."""
    var locals: List[UInt32]
    """File `LOCAL` row → bank local."""
    var local_row: Dict[Int, Int]
    """File node of a local atom → its file row."""

    def __init__(out self, bank: ArcPointer[MemBank]):
        self.bank = bank
        self.thy = NONE
        self.heads = List[UInt32]()
        self.nodes = List[UInt32]()
        self.number = Dict[UInt64, Int]()
        self.locals = List[UInt32]()
        self.local_row = Dict[Int, Int]()

    def view(self) -> MemView:
        return MemView(self.bank, self.bank[].top())

    def num(self, r: Ref) raises -> Int:
        if is_scratch(r):
            raise Error("a scratch node where the reference has a node of the file")
        var found = self.number.get(r)
        if not found:
            raise Error(String("bank node ", r, " is no node of the file"))
        return found.value()


def _is_local_head(lines: List[String], h: Int) raises -> Bool:
    for line in lines:
        var f = line.split(" ")
        if String(f[0]) == "head" and Int(f[1]) == h:
            return String(f[2]) == "local"
    return False


def _build(lines: List[String]) raises -> _Bank:
    var bank = ArcPointer(MemBank())
    var out = _Bank(bank)
    ref b = bank[]
    var by_name = Dict[String, Int]()
    # Each local's predecessor in its case's binding order, from the `sequent` lines; locals are numbered in that
    # order, so a predecessor is created first.
    var prev = Dict[Int, Int]()
    for line in lines:
        var f = line.split(" ")
        if String(f[0]) == "node" and String(f[3]).startswith("i:") and _is_local_head(lines, Int(f[2])):
            out.local_row[Int(f[1])] = Int(parse_hex(String(String(f[3])[byte=2:])))
    for line in lines:
        var f = line.split(" ")
        if String(f[0]) == "sequent":
            var k = Int(f[1])
            for i in range(k):
                var row = out.local_row[Int(f[2 + i])]
                prev[row] = out.local_row[Int(f[1 + i])] if i > 0 else -1
    # Heads, in file order; constants and type constructors get declarations, ACU heads an operator.
    var segment = b.segment()
    var empty = b.theory(List[UInt64]())
    var pos: UInt32 = 0
    var acu_heads = List[Int]()
    var tvar_head: UInt32 = NONE
    var decls = List[UInt32]()
    for line in lines:
        var f = line.split(" ")
        if String(f[0]) != "head":
            continue
        var name = String(f[2])
        var kind_text = String(f[3])
        var payload = PAYLOAD_NONE if kind_text == "none" else (PAYLOAD_IMMEDIATE if kind_text == "immediate" else PAYLOAD_POOLED)
        var binder = UInt8(Int(f[4]))
        var ntype = Int(f[5])
        var acu = Int(f[6]) == 1
        var flags: UInt8 = 0
        var cls: UInt8
        var decl: UInt32 = NONE
        if name == "bvar":
            cls = K_BOUND
        elif name == "local":
            cls = K_LOCAL
            flags = LOCAL_FLAG
        elif name == "tvar":
            cls = K_TVAR
            flags = TVAR_FLAG
        elif name == "lam":
            cls = K_LAMBDA
        elif name == "let":
            cls = K_LET
        elif name == "app":
            cls = K_APPLY
        elif name.startswith("const:"):
            cls = K_CONSTANT
            pos += 1
            decl = b.decl(DECL_CONSTANT, segment, pos, empty)
            for i in range(ntype):
                var param = b.node(tvar_head, UInt64(b.name(String("param.", i))), List[UInt32]())
                b.d_params[Int(decl)].append(param)
        elif name.startswith("class:"):
            cls = K_CLASS
            pos += 1
            decl = b.decl(DECL_CLASS, segment, pos, empty)
        else:
            cls = K_TYPE_CONSTRUCTOR
            pos += 1
            decl = b.decl(DECL_TYPE_CONSTRUCTOR, segment, pos, empty)
        var h = b.head(name, payload, binder, flags, cls, decl)
        if decl != NONE:
            b.d_head[Int(decl)] = h
        if name == "tvar":
            tvar_head = h
        if acu:
            acu_heads.append(len(out.heads))
        by_name[name] = len(out.heads)
        out.heads.append(h)
        decls.append(decl)
    var arrow = out.heads[by_name["arrow"]]
    # The ACU operators: c : C → C → C with C the type parameter, or a carrier of its own without one.
    var acu_decls = List[UInt32]()
    for i in acu_heads:
        var d = decls[i]
        var carrier: UInt32
        if len(b.d_params[Int(d)]) == 1:
            carrier = b.d_params[Int(d)][0]
        else:
            pos += 1
            var cd = b.decl(DECL_TYPE_CONSTRUCTOR, segment, pos, empty)
            var ch = b.head(String("type:carrier.", i), PAYLOAD_NONE, 0, 0, K_TYPE_CONSTRUCTOR, cd)
            b.d_head[Int(cd)] = ch
            carrier = b.leaf(ch)
        b.d_type[Int(d)] = b.node(arrow, 0, [carrier, b.node(arrow, 0, [carrier, carrier])])
        pos += 1
        var a = b.decl(DECL_ACU_OPERATOR, segment, pos, empty)
        b.d_type[Int(a)] = carrier
        b.d_targs[Int(a)] = b.d_params[Int(d)].copy()
        acu_decls.append(a)
    out.thy = b.theory([(UInt64(segment) << 32) | UInt64(pos)])
    b.sig_of[Int(out.thy)] = Int(out.thy)
    for j in range(len(acu_heads)):
        b.sig_acus[_key(UInt64(out.thy), UInt64(decls[acu_heads[j]]))] = [acu_decls[j]]
    # The core heads before any node: a local atom's hash reads them.
    b.core.bvar = out.heads[by_name["bvar"]]
    b.core.local = out.heads[by_name["local"]]
    b.core.tvar = out.heads[by_name["tvar"]]
    var root = b.frame(NONE, out.thy, ENTRY_NONE, NONE)
    var fix_frames = Dict[Int, UInt32]()
    var prop: UInt32 = NONE
    # Rows and nodes, in file order; a local's frame chain follows its case's binding order.
    for line in lines:
        var f = line.split(" ")
        var tag = String(f[0])
        if tag == "local":
            var row = Int(f[1])
            var depth = UInt32(Int(f[2]))
            var p = prev.get(row).or_else(-1)
            var parent = root if p < 0 else fix_frames[p]
            while b.c_depth[Int(parent)] + 1 < depth:
                parent = b.frame(parent, out.thy, ENTRY_NONE, NONE)
            var l = b.local(String(f[3]), out.nodes[Int(f[4])])
            fix_frames[row] = b.frame(parent, out.thy, ENTRY_FIX, l)
            assert_equal(Int(row), len(out.locals), "LOCAL rows in order")
            out.locals.append(l)
        elif tag == "node":
            var i = Int(f[1])
            var h = Int(f[2])
            var text = String(f[3])
            var payload: UInt64 = 0
            if text.startswith("i:"):
                payload = parse_hex(String(text[byte=2:]))
                if h == by_name["local"]:
                    payload = UInt64(out.locals[Int(payload)])
            elif text.startswith("p:"):
                payload = UInt64(b.bytes(parse_bytes(String(text[byte=2:]))))
            var k = Int(f[4])
            var children = List[UInt32]()
            for a in range(k):
                children.append(out.nodes[Int(f[5 + a])])
            var n = b.node(out.heads[h], payload, children)
            assert_equal(Int(i), len(out.nodes), "nodes in order")
            assert_equal(_hex16(b.n_shash[Int(n)]), String(f[5 + k]), String("the structural hash of node ", i))
            out.nodes.append(n)
            out.number[UInt64(n)] = i
            if h == by_name["type:core.Prop"] and k == 0:
                prop = n
    b.core = CoreIds(
        out.heads[by_name["bvar"]], out.heads[by_name["local"]], out.heads[by_name["tvar"]], out.heads[by_name["app"]],
        out.heads[by_name["lam"]], out.heads[by_name["let"]], arrow, NONE, out.heads[by_name["const:core.imp"]],
        out.heads[by_name["const:core.forall"]], NONE, NONE, prop, NONE, NONE, out.thy, NONE, NONE, NONE,
    )
    return out^


def _label(b: MemBank, st: CanonicalClosure, x: Int) -> String:
    var text = String(st.mark[x], " ", st.kind[x])
    if st.kind[x] == KIND_LOCAL:
        return text
    var n = Int(st.verts[x])
    var h = Int(b.n_head[n])
    var count = len(b.n_children[n])
    if st.kind[x] == KIND_TVAR:
        return String(text, " ", count)
    var payload: String
    if b.h_payload[h] == PAYLOAD_IMMEDIATE:
        payload = String("i:", _hex16(b.n_payload[n]))
    elif b.h_payload[h] == PAYLOAD_POOLED:
        payload = String("p:", hex_of(b.pool[Int(b.n_payload[n])]))
    else:
        payload = "n"
    var name = String()
    for c in b.pool[Int(b.h_name[h])]:
        name += chr(Int(c))
    return String(text, " ", _hex16(b.h_key[h]), " ", name, " ", payload, " ", count)


def _sorted_by_number(fb: _Bank, st: CanonicalClosure) raises -> List[Int]:
    var out = List[Int]()
    for x in range(st.vertex_count()):
        out.append(x)
    for i in range(1, len(out)):
        var y = out[i]
        var j = i
        while j > 0 and fb.num(st.verts[out[j - 1]]) > fb.num(st.verts[y]):
            out[j] = out[j - 1]
            j -= 1
        out[j] = y
    return out^


def _nums(fb: _Bank, st: CanonicalClosure, xs: List[Int]) raises -> String:
    var out = String(len(xs))
    for x in xs:
        out += String(" ", fb.num(st.verts[x]))
    return out


def _case_lines(fb: _Bank, st: CanonicalClosure, name: String) raises -> List[String]:
    ref b = fb.bank[]
    var out = List[String]()
    out.append(String("case ", name))
    # The sequent as given: V in binding order, Γ in T1.6 order, φ, and the count of type variables.
    var sequent = String("sequent ", len(st.locals))
    for l in st.locals:
        for x in range(st.vertex_count()):
            if st.kind[x] == KIND_LOCAL and Int(b.n_payload[Int(st.verts[x])]) == Int(l):
                sequent += String(" ", fb.num(st.verts[x]))
    sequent += String(" ", len(st.hyps))
    for h in st.hyps:
        sequent += String(" ", fb.num(h))
    sequent += String(" ", fb.num(st.conclusion), " ", len(st.tvar_v))
    out.append(sequent)
    var order = _sorted_by_number(fb, st)
    for x in order:
        out.append(String("vertex ", fb.num(st.verts[x]), " ", _label(b, st, x), " ", st.initial[x], " ", st.root[x]))
    for x in order:
        for e in range(st.out_start[x], st.out_start[x + 1]):
            var l = st.out_label[e]
            var text = String("*") if l == STAR else (String("t") if l == THETA else String(l))
            out.append(String("edge ", fb.num(st.verts[x]), " ", text, " ", fb.num(st.verts[st.out_to[e]])))
    for c in st.twin_classes:
        out.append(String("twins ", _nums(fb, st, c)))
    for i in range(len(st.search_path)):
        var line = String("search ", _nums(fb, st, st.search_path[i]), " ", len(st.search_members[i]))
        for j in range(len(st.search_members[i])):
            var state = st.search_states[i][j]
            var letter = "v" if state == VISITED else ("t" if state == TWIN else "o")
            line += String(" ", fb.num(st.verts[st.search_members[i][j]]), ":", letter)
        out.append(line)
    for j in range(st.leaf_count()):
        out.append(String(
            "leaf ", j, " ", _nums(fb, st, st.leaf_path[j]), " ", _nums(fb, st, st.leaf_pi[j]), " ",
            _nums(fb, st, st.leaf_sigma[j]), " ", _nums(fb, st, st.leaf_nu[j]), " ", fb.num(st.leaf_cand[j]),
        ))
    for a in range(len(st.auto_from)):
        ref pairs = st.auto_pairs[a]
        var keyed = List[Int]()
        for i in range(0, len(pairs), 2):
            keyed.append(fb.num(st.verts[pairs[i]]) * (1 << 30) + fb.num(st.verts[pairs[i + 1]]))
        sort(keyed)
        var line = String("auto ", a, " ", st.auto_from[a], " ", st.auto_to[a])
        for k in keyed:
            line += String(" ", k >> 30, ":", k & ((1 << 30) - 1))
        out.append(line)
    var key = String("key ", fb.num(st.key), " ", st.best, " ", len(st.leaf_order[st.best]))
    for t in st.leaf_order[st.best]:
        key += String(" ", fb.num(t))
    out.append(key)
    out.append(String("end ", name, " ", st.leaf_count(), " ", len(st.auto_from), " ", len(st.search_path)))
    return out^


def run() raises:
    """Run the test's checks."""
    var text: String
    with open(VECTOR_FILE, "r") as f:
        text = f.read()
    var lines = List[String]()
    for line in text.split("\n"):
        if line.byte_length() > 0:
            lines.append(String(line))
    assert_equal(lines[0], String("closure-vectors 1 ", "weak_hash" if WEAK else "production"), "the file's format and build")
    var fb = _build(lines)
    var cases = 0
    var i = 0
    while i < len(lines):
        if not lines[i].startswith("case "):
            i += 1
            continue
        var name = String(lines[i][byte=5:])
        var sequent = lines[i + 1]
        var f = sequent.split(" ")
        var k = Int(f[1])
        var s = Scratch(ScratchLimits(1 << 16, 1 << 30))
        s.steps = UInt64.MAX
        s.out_locals.clear()
        s.out_hyps.clear()
        for j in range(k):
            var row = fb.local_row[Int(f[2 + j])]
            s.out_locals.append(dep_item(DEP_LOCAL, fb.locals[row]))
        var n = Int(f[2 + k])
        for j in range(n):
            s.out_hyps.append(Ref(fb.nodes[Int(f[3 + k + j])]))
        s.out_conclusion = Ref(fb.nodes[Int(f[3 + k + n])])
        var st = produce_canonical(fb.view(), s, fb.thy, trace=True)
        var mine = _case_lines(fb, st, name)
        var j = 0
        while i + j < len(lines):
            var theirs = lines[i + j]
            if j >= len(mine):
                raise Error(String(name, ": the reference has more lines from ", theirs))
            if mine[j] != theirs:
                raise Error(String(name, ": line ", j, "\n  reference: ", theirs, "\n  checker:   ", mine[j]))
            if theirs.startswith("end "):
                break
            j += 1
        assert_equal(j + 1, len(mine), String(name, ": line count"))
        i += j + 1
        cases += 1
    var listed = 0
    for line in lines:
        if line.startswith("case "):
            listed += 1
    assert_equal(cases, listed, "every case of the file")
    assert_true(cases > 0, "the file has cases")
    print("closure vectors:", cases, "cases")


def main() raises:
    run()
