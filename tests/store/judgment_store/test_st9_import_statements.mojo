"""Trusted statement-only import (ST9.8, library format 2.2).

bool-def followed by bool-int, published in small sub-partitions, is
checked against a declaration index computed from the partitions' section 2
and a separate proof walk; re-encoding gives the bytes the writer published. Then:

- importing one late theorem reads only the partitions of its statement
  closure and the class layer, declares it as an `Axiom` stand-in bound
  to the library's identity, and the bank verifies every new row;
- importing everything declares every library declaration in commit order;
- only section 2 of each partition is read, and each declaration's bytes
  must have the identity the index lists: a changed section-2 byte is
  refused (`FORMAT` from the inflater, or `IDENTITY`), a changed byte
  elsewhere is never read, and an identity the library lacks is
  `MISSING_DEPENDENCY`;
- section 7's proof citations equal a separate per-theorem walk of each
  proof's rows (ST9.1); one tampered by a position is refused by a whole
  load (`FORMAT`, naming the declaration) and accepted, as trusted, by a
  statement-only import.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_PROVEN, DagBank, DeclId
from judgment_store.errors import StoreErrorKind
from judgment_store._convert_dag import _convert_main
from judgment_store._identity_types import Identity
from judgment_store._library_dir import _current, _current_bytes
from judgment_store._library_files import _file_hash
from judgment_store._manifest import PROVEN, _Manifest, _decode_manifest, _encode_manifest
from judgment_store._st9_bank import _St9Core
from judgment_store._st9_import import _st9_import_all, _st9_import_statements
from judgment_store._st9_library import (_st9_load_into, _read_file, _section1_identities,
                                         _stated_identities, _digest)
from judgment_store._st9_partition import _st9_read_partition
from judgment_store._st9_codec import _st9_decode_after, _st9_decode_exports_after
from judgment_store._st9_rows import _T_DECL, _T_PROOF, _T_REF
from termbank.dag import RULE_THM
from termbank.dag import proof_layout

from store.support.manifest import declaration_index

comptime BOOL_DEF = ".cache/opentheory/bool-def-1.11/bool-def.art"
comptime BOOL_INT = ".cache/opentheory/bool-int-1.18/bool-int.art"


def read(path: String) raises -> List[UInt8]:
    var data: List[UInt8]
    with open(path, "r") as f:
        data = f.read_bytes()
    return data^


def write(path: String, data: List[UInt8]) raises:
    with open(path, "w") as f:
        f.write_bytes(Span(data))


def manifest(path: String) raises -> Tuple[Identity, _Manifest]:
    var b = Budget(UInt64.MAX)
    var current = _current(path).value()
    return (current, _decode_manifest(read(String(path, "/manifests/", current, ".jlm")), b))


def check_index(path: String, m: _Manifest, expected: Identity) raises:
    """Recomputing the index and proof citations preserves the published manifest's bytes."""
    var b = Budget(UInt64.MAX)
    var recomputed = m.copy()
    recomputed.decls = declaration_index(path, m, b)
    var proof = reference_proof_cites(path, m)
    for i in range(len(recomputed.decls)):
        recomputed.decls[i].proof_cites = proof[i].copy()
    assert_true(_file_hash(_encode_manifest(recomputed, b)) == expected,
                "the writer's index is the one computed from the partitions")


struct Fresh(Movable):
    var bank: DagBank
    var w: ArcPointer[DagWriter]
    var core: _St9Core

    def __init__(out self) raises:
        self.bank = DagBank()
        self.w = ArcPointer(self.bank.writer())
        self.core = _St9Core(self.bank, self.w[])


from termbank.dag import DagWriter


def expect(path: String, wanted: List[Identity], kind: StoreErrorKind, what: String) raises:
    var f = Fresh()
    var b = Budget(UInt64.MAX)
    var caught = False
    try:
        _ = _st9_import_statements(path, None, wanted, f.bank, f.w, f.core, b)
    except e:
        caught = True
        assert_equal(e.kind, kind, String(what, ": ", e))
    assert_true(caught, String("accepted: ", what))


def expect_one_of(path: String, wanted: List[Identity], a: StoreErrorKind, b: StoreErrorKind, what: String) raises:
    var f = Fresh()
    var budget = Budget(UInt64.MAX)
    var caught = False
    try:
        _ = _st9_import_statements(path, None, wanted, f.bank, f.w, f.core, budget)
    except e:
        caught = True
        assert_true(e.kind == a or e.kind == b, String(what, ": ", e))
    assert_true(caught, String("accepted: ", what))


def reference_proof_cites(path: String, m: _Manifest) raises -> List[List[Int]]:
    """Each section-7 entry's proof citations by a walk of each export's proof alone (ST9.1's definition, without
    `_St9Cites`): the `D` operands of the rows its `J` operands reach, not entering a `thm` row's premise."""
    var b = Budget(UInt64.MAX)
    var premises = List[List[Int]]()  # by row number of the (single) chain
    var named = List[List[Identity]]()
    var tags = List[UInt8]()
    var roots = List[Tuple[Identity, Int]]()
    for k in range(len(m.partitions)):
        ref p = m.partitions[k]
        assert_true(not p.detached, "one chain")
        var file = _read_file(String(path, "/parts/", p.file, ".jlp"))
        var sections = _st9_read_partition(file, b)
        var section1 = _section1_identities(sections.contents[0])
        var stated = _stated_identities(sections.contents[1])
        var rows = _st9_decode_after(sections.directory, sections.blocks, Optional(_digest(p.root)),
                                     Span(tags), len(section1), p.declarations, b)
        for e in _st9_decode_exports_after(sections.contents[9], rows, Span(tags), p.declarations, b):
            roots.append((stated[e.declaration], e.proof))
        for r in range(rows.base, rows.end()):
            var tag = rows.tag(r)
            var js = List[Int]()
            var ds = List[Identity]()
            if tag >= _T_PROOF:
                var layout = proof_layout(tag - _T_PROOF).as_bytes()
                # Operands in layout order; a group's count comes where its `*` or `?` stands.
                var at = 0
                var i = 0
                while i < len(layout):
                    var lo = i
                    var hi = i + 1
                    var n = 1
                    if layout[i] == 42 or layout[i] == 63:
                        n = Int(rows.op(r, at))
                        at += 1
                        lo = i + 1
                        hi = lo
                        while layout[hi] != 59:
                            hi += 1
                    for _ in range(n):
                        for j in range(lo, hi):
                            var q = Int(rows.op(r, at))
                            at += 1
                            if layout[j] == 74 and tag - _T_PROOF != RULE_THM:
                                js.append(q)
                            elif layout[j] == 68:
                                var pos = Int(rows.op(q, 0))
                                ds.append(stated[pos] if rows.tag(q) == _T_DECL else section1[pos])
                    i = hi + 1 if lo != i else hi
            premises.append(js^)
            named.append(ds^)
            tags.append(tag)
    var by_decl = Dict[Identity, List[Identity]]()
    for root in roots:
        var seen = Dict[Int, Bool]()
        var stack: List[Int] = [root[1]]
        var cited = List[Identity]()
        while len(stack) > 0:
            var r = stack.pop()
            if r in seen:
                continue
            seen[r] = True
            for id in named[r]:
                if id not in cited:
                    cited.append(id)
            for q in premises[r]:
                stack.append(q)
        by_decl[root[0]] = cited^
    var out = List[List[Int]]()
    for d in m.decls:
        var positions = List[Int]()
        var cited = by_decl.get(d.identity)
        if cited:
            for id in cited.value():
                var at = m.find_decl(id)
                if at:
                    positions.append(at.value())
                for i in range(len(m.profile)):
                    if m.profile[i] == id:
                        positions.append(len(m.decls) + i)
        sort(positions)
        out.append(positions^)
    return out^


def main() raises:
    var dir = mkdtemp()
    var path = String(dir, "/bool")
    var args: List[String] = ["convert_dag", "--out", path, "--name", "bool", "--progress", "1000", "--sub-bytes", "16384",
                              "--source", "HOL Light|bool-def-1.11|bool-1.37|bool-def", "--source",
                              "HOL Light|bool-int-1.18|bool-1.37|bool-int", BOOL_DEF, BOOL_INT]
    assert_equal(_convert_main(args), 0, "convert-dag publishes the library")
    var written = manifest(path)
    var hash = written[0]
    var m = written[1].copy()
    check_index(path, m, hash)
    assert_equal(len(m.decls), 93, "the index lists every library declaration")
    var total = 0
    for p in m.partitions:
        total += p.declarations
    assert_equal(len(m.decls), total)
    # The latest PROVEN statement of the last partition.
    var late = -1
    for i in range(len(m.statements)):
        if m.statements[i].kind == PROVEN and m.statements[i].partition and m.statements[i].partition.value() == len(m.partitions) - 1:
            late = i
    assert_true(late >= 0, "a theorem in the last partition")
    var sid = m.statements[late].identity
    var provider = m.statements[late].provider.identity
    # Selective import.
    var f = Fresh()
    var b = Budget(UInt64.MAX)
    var got = _st9_import_statements(path, None, [sid], f.bank, f.w, f.core, b)
    assert_true(got.current == hash)
    assert_true(len(got.decls) > 0 and len(got.decls) < len(m.decls), "a closure, not the library")
    assert_true(got.partitions_read < len(m.partitions), "only the closure's partitions are read")
    assert_true(sid in got.providers, "the statement has its provider")
    var standin = got.standins.get(provider)
    assert_true(Bool(standin), "the theorem is a stand-in")
    var view = f.bank.check_view()
    assert_equal(view.decl_kind(DeclId(standin.value())), DECL_AXIOM, "an Axiom in the bank")
    assert_equal(f.core.library_kinds.get(provider).value(), DECL_PROVEN, "a Proven in the library")
    assert_true(f.core.refs.get(provider).value() == standin.value(), "bound to the library's identity")
    assert_true(f.bank.watermark() == f.bank.committed(), "every imported row is verified")
    print("st9 import: one theorem:", len(got.decls), "of", len(m.decls), "declarations,", got.partitions_read, "of",
          len(m.partitions), "partitions,", got.bytes_read, "file bytes,", got.decl_bytes, "declaration bytes")
    # Everything, in commit order.
    var g = Fresh()
    var all = _st9_import_all(path, None, g.bank, g.w, g.core, b)
    assert_equal(len(all.decls), len(m.decls), "every declaration")
    assert_equal(all.partitions_read, len(m.partitions))
    var last_partition = -1
    var last_position = -1
    for id in all.identities:
        var e = m.decls[m.find_decl(id).value()].copy()
        assert_true(e.partition > last_partition or (e.partition == last_partition and e.position > last_position),
                    "commit order")
        last_partition = e.partition
        last_position = e.position
    assert_true(g.bank.watermark() == g.bank.committed())
    # Refusals.
    var missing = Identity(InlineArray[UInt8, 32](fill=7))
    expect(path, [missing], StoreErrorKind.MISSING_DEPENDENCY, "an identity the library lacks")
    var victim = m.decls[m.find_decl(provider).value()].partition
    var part_path = String(path, "/parts/", m.partitions[victim].file, ".jlp")
    var original = read(part_path)
    # Section 2's payload: after the 61-byte header, section 1 (12-byte header and payload) and section 2's header.
    var n1 = 0
    for i in range(8):
        n1 |= Int(original[61 + 4 + i]) << (8 * i)
    var s2 = 61 + 12 + n1 + 12
    var n2 = 0
    for i in range(8):
        n2 |= Int(original[s2 - 8 + i]) << (8 * i)
    # A changed byte in section 2 is refused: by the inflater, or by the declaration identities the index lists.
    var damaged = original.copy()
    damaged[s2 + n2 - 3] ^= 0x10
    write(part_path, damaged)
    expect_one_of(path, [sid], StoreErrorKind.FORMAT, StoreErrorKind.IDENTITY, "a section-2 byte changed")
    # A byte outside section 2 is never read: the import does not depend on it.
    damaged = original.copy()
    damaged[len(damaged) - 1] ^= 1
    write(part_path, damaged)
    var h = Fresh()
    var again = _st9_import_statements(path, None, [sid], h.bank, h.w, h.core, b)
    assert_equal(len(again.decls), len(got.decls), "only section 2 is read")
    write(part_path, original)
    # Proof citations: section 7's equal a per-theorem walk of each proof.
    var reference = reference_proof_cites(path, m)
    var citing = -1
    var listed = 0
    for i in range(len(m.decls)):
        assert_equal(len(m.decls[i].proof_cites), len(reference[i]), String("entry ", i, "'s proof citations"))
        for j in range(len(reference[i])):
            assert_equal(m.decls[i].proof_cites[j], reference[i][j], String("entry ", i, "'s proof citation ", j))
        listed += len(reference[i])
        if len(reference[i]) > 0 and citing < 0:
            citing = i
    assert_true(citing >= 0, "some theorem's proof cites a declaration")
    print("st9 import: proof citations:", listed, "over", len(m.decls), "entries")
    # Tampered by one position: a whole load refuses it, naming the declaration; a statement import trusts it.
    var tampered = m.copy()
    ref list = tampered.decls[citing].proof_cites
    var moved = 0
    while moved in list or moved == citing:
        moved += 1
    list[len(list) - 1] = moved
    sort(list)
    var bytes = _encode_manifest(tampered, b)
    var tampered_hash = _file_hash(bytes)
    write(String(path, "/manifests/", tampered_hash, ".jlm"), bytes)
    write(String(path, "/CURRENT"), _current_bytes(tampered_hash))
    var refused = False
    try:
        var l = Fresh()
        _ = _st9_load_into(path, l.bank, l.w, l.core, 2, b)
    except e:
        var text = String(e)
        refused = "FORMAT" in text and "proof citations of declaration" in text and String(m.decls[citing].identity) in text
        assert_true(refused, String("a tampered proof citation: ", e))
    assert_true(refused, "a whole load refuses a tampered proof citation")
    var t = Fresh()
    var trusted = _st9_import_statements(path, None, [sid], t.bank, t.w, t.core, b)
    assert_true(trusted.current == tampered_hash, "a statement import trusts section 7's proof citations")
    write(String(path, "/CURRENT"), _current_bytes(hash))
    print("st9 import: selective, whole, commit order, stand-ins, the hash chain and proof citations passed")


from std.collections import Array as InlineArray
