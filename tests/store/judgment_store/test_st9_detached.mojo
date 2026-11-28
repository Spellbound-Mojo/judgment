"""Detached additions and edits (ST9.1, Rule L1 as amended): later versions written over an imported base.

Four versions of one library, each a small article over the logic core:

- v1 proves p = p (p : bool);
- v2, over v1's imported statements, states p = p as an axiom, which
  resolves to v1's theorem's stand-in (no axiom is declared), and proves
  (p = p) = (p = p) from it. Its local p has v1's binding site, so the
  whole load maps it to v1's local and fix frame: a detached chain's
  rows map onto an earlier chain's (ST9.8);
- v3, over v2's, assumes q = q (an axiom, q : bool -> bool) and proves
  (q = q) = (q = q) from it;
- v4, over v3's, proves q = q, superseding v3's axiom, and withdraws v2's
  theorem, which nothing cites;
- v5 proves X, r = r; v6 proves Y, (r = r) = (r = r), from X; v7 replaces
  Y's proof by one by reflexivity alone (I4b) and withdraws X, which only
  Y's replaced proof cited. Withdrawing X while Y's current proof cites it,
  and a new proof of X through Y, a dependent of X, are refused; v8
  withdraws Y, whose section-8 entry stays.

Each version is checked by a whole load (the base's partitions, then each
detached chain over the theory before it), and v2's additions also over
v1's imported statements: section 1 names v1's `Proven` by its library
identity either way (S2's T3). Section 7 is compared with the index
computed from the partitions' section 2 (`declaration_index`). A
withdrawal of a cited statement and edits without a base are refused. After v4 the canonical name
of q = q resolves to v4's `Proven`, by the manifest (`Library.find`) and in
the whole load, though v3's `Axiom` of the same name stays in its
partition.
"""
from std.collections import Array as InlineArray
from std.memory import ArcPointer
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DagWriter, DeclId
from judgment_store._convert_dag import _convert_main
from judgment_store._identity_types import Identity, Reference
from judgment_store._library_dir import _current
from judgment_store._st9_library import _file_hash
from judgment_store._manifest import AXIOM, PROVEN, _Manifest, _decode_manifest, _encode_manifest
from judgment_store.errors import StoreErrorKind
from judgment_store._st9_bank import _St9Core
from store.support.manifest import declaration_index
from judgment_store._st9_import import _st9_import_all
from judgment_store._st9_library import _St9Base, _st9_library_dependents, _st9_load_into
from judgment_store.theorem_library import Library
from termbank.dag import DECL_PROVEN
from judgment_store._st9_partition import _st9_read_partition


comptime PRELUDE = String(
    "6\nversion\n",
    # 0 bool, 1 bool -> bool, 2 bool -> bool -> bool, 3 p : bool, 4 the term p, 5 p = p
    "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n1\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n",
    "\"p\"\n0\nref\nvar\n3\ndef\npop\n3\nref\nvarTerm\n4\ndef\npop\n",
    "\"=\"\nconst\n2\nref\nconstTerm\n4\nref\nappTerm\n4\nref\nappTerm\n5\ndef\npop\n",
)

comptime V1 = String(PRELUDE, "4\nref\nrefl\nnil\n5\nref\nthm\n")
"""|- p = p by reflexivity."""

comptime V2 = String(
    PRELUDE,
    # the axiom |- p = p (6), then |- (p = p) = (p = p) by deductAntisym of it with itself
    "nil\n5\nref\naxiom\n6\ndef\npop\n6\nref\n6\nref\ndeductAntisym\n",
    "\"=\"\nconst\n2\nref\nconstTerm\n5\nref\nappTerm\n5\nref\nappTerm\n7\ndef\npop\nnil\n7\nref\nthm\n",
)
"""Cites p = p as an axiom (v1's theorem) and proves (p = p) = (p = p) from it."""

comptime Q_PRELUDE = String(
    "6\nversion\n",
    # 0 bool, 1 bool -> bool, 2 bool -> bool -> bool, 8 (bool -> bool) -> bool, 9 (bool -> bool) -> 8, 3 q : bool -> bool,
    # 4 the term q, 5 q = q
    "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n1\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n",
    "\"->\"\ntypeOp\n1\nref\n0\nref\nnil\ncons\ncons\nopType\n8\ndef\npop\n",
    "\"->\"\ntypeOp\n1\nref\n8\nref\nnil\ncons\ncons\nopType\n9\ndef\npop\n",
    "\"q\"\n1\nref\nvar\n3\ndef\npop\n3\nref\nvarTerm\n4\ndef\npop\n",
    "\"=\"\nconst\n9\nref\nconstTerm\n4\nref\nappTerm\n4\nref\nappTerm\n5\ndef\npop\n",
)
"""With q : bool -> bool, q = q is another statement than p = p (statements are closed: a variable's name does not
matter, its type does). 5 is q = q."""

comptime V3 = String(
    Q_PRELUDE,
    "nil\n5\nref\naxiom\n6\ndef\npop\n6\nref\n6\nref\ndeductAntisym\n",
    "\"=\"\nconst\n2\nref\nconstTerm\n5\nref\nappTerm\n5\nref\nappTerm\n7\ndef\npop\nnil\n7\nref\nthm\n",
)
"""Assumes q = q and proves (q = q) = (q = q) from it: the axiom is declared because a proof cites it."""

comptime V4 = String(Q_PRELUDE, "4\nref\nrefl\nnil\n5\nref\nthm\n")
"""Proves q = q: with `--supersede`, the axiom's new provider."""

comptime R_PRELUDE = String(
    "6\nversion\n",
    # 0 bool, 1 bool -> bool, 2 bool -> bool -> bool, 8 2 -> bool, 9 2 -> 8, 3 r : 2, 4 the term r, 5 r = r,
    # 16 (r = r) = (r = r)
    "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n1\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n",
    "\"->\"\ntypeOp\n2\nref\n0\nref\nnil\ncons\ncons\nopType\n8\ndef\npop\n",
    "\"->\"\ntypeOp\n2\nref\n8\nref\nnil\ncons\ncons\nopType\n9\ndef\npop\n",
    "\"r\"\n2\nref\nvar\n3\ndef\npop\n3\nref\nvarTerm\n4\ndef\npop\n",
    "\"=\"\nconst\n9\nref\nconstTerm\n4\nref\nappTerm\n4\nref\nappTerm\n5\ndef\npop\n",
    "\"=\"\nconst\n2\nref\nconstTerm\n5\nref\nappTerm\n5\nref\nappTerm\n16\ndef\npop\n",
)
"""r : bool -> bool -> bool, a type no earlier version's statement uses. 5 is X, r = r; 16 is Y, (r = r) = (r = r)."""

comptime V5 = String(R_PRELUDE, "4\nref\nrefl\nnil\n5\nref\nthm\n")
"""Proves X, r = r, by reflexivity."""

comptime V6 = String(R_PRELUDE, "nil\n5\nref\naxiom\n6\ndef\npop\n6\nref\n6\nref\ndeductAntisym\nnil\n16\nref\nthm\n")
"""Proves Y from X (v5's theorem, cited as an axiom) by deductAntisym: Y's proof cites X."""

comptime V7 = String(R_PRELUDE, "5\nref\nrefl\nnil\n16\nref\nthm\n")
"""A new proof of Y, by reflexivity alone: it cites nothing (I4b, with `--supersede` of Y)."""

comptime V7C = String(R_PRELUDE, "nil\n16\nref\naxiom\n15\ndef\npop\n15\nref\n4\nref\nrefl\neqMp\nnil\n5\nref\nthm\n")
"""A new proof of X through Y: eqMp of Y and r = r by reflexivity. Y depends on X, so the new proof is circular
(refused, with `--supersede` of X)."""


def read(path: String) raises -> List[UInt8]:
    var data: List[UInt8]
    with open(path, "r") as f:
        data = f.read_bytes()
    return data^


def manifest(target: String, version: String) raises -> _Manifest:
    var b = Budget(UInt64.MAX)
    return _decode_manifest(read(String(target, "/manifests/", version, ".jlm")), b)


def article(dir: String, name: String, text: String) raises -> String:
    var path = String(dir, "/", name, ".art")
    with open(path, "w") as f:
        f.write(text)
    return path


def convert(target: String, path: String, base: Bool, var extra: List[String] = List[String]()) raises -> Int:
    var args: List[String] = ["convert_dag", "--out", target, "--name", "detached", "--progress", "1000"]
    if base:
        args.append("--base")
        args.append(target)
    for e in extra:
        args.append(e)
    args.append(path)
    return _convert_main(args)


def provider_of(m: _Manifest, kind: UInt8, partition: Int) raises -> Tuple[Identity, Identity]:
    """The (statement, provider) of the one statement of `kind` provided in `partition`."""
    for st in m.statements:
        if st.kind == kind and st.partition and st.partition.value() == partition:
            return (st.identity, st.provider.identity)
    raise Error(String("no statement of kind ", kind, " in partition ", partition))


def section1(target: String, file: Identity) raises -> List[Identity]:
    var b = Budget(UInt64.MAX)
    var bytes = read(String(target, "/parts/", file, ".jlp"))
    var sections = _st9_read_partition(bytes, b)
    ref c = sections.contents[0]
    var n = Int(c[0]) | (Int(c[1]) << 8) | (Int(c[2]) << 16) | (Int(c[3]) << 24)
    var out = List[Identity]()
    for i in range(n):
        var id = Identity(InlineArray[UInt8, 32](fill=0))
        for j in range(32):
            id.bytes[j] = c[4 + 32 * i + j]
        out.append(id)
    return out^


def same_index(target: String, m: _Manifest, what: String) raises:
    """Section 7 is what the partitions' section 2 give (an independent computation, `declaration_index`)."""
    var b = Budget(UInt64.MAX)
    var index = declaration_index(target, m, b)
    assert_equal(len(index), len(m.decls), String(what, ": section 7's length"))
    for i in range(len(index)):
        assert_true(index[i].identity == m.decls[i].identity, String(what, ": entry ", i, "'s identity"))
        assert_equal(index[i].partition, m.decls[i].partition, String(what, ": entry ", i, "'s partition"))
        assert_equal(index[i].position, m.decls[i].position, String(what, ": entry ", i, "'s position"))
        assert_equal(Int(index[i].kind), Int(m.decls[i].kind), String(what, ": entry ", i, "'s kind"))
        assert_equal(len(index[i].name), len(m.decls[i].name), String(what, ": entry ", i, "'s name"))
        assert_equal(len(index[i].cites), len(m.decls[i].cites), String(what, ": entry ", i, "'s citations"))
        for j in range(len(index[i].cites)):
            assert_equal(index[i].cites[j], m.decls[i].cites[j], String(what, ": entry ", i, "'s citation ", j))


struct Fresh(Movable):
    var bank: DagBank
    var w: ArcPointer[DagWriter]
    var core: _St9Core

    def __init__(out self) raises:
        self.bank = DagBank()
        self.w = ArcPointer(self.bank.writer())
        self.core = _St9Core(self.bank, self.w[])


def whole(target: String, version: String, proven: Optional[Identity] = None) raises -> Int:
    """Load a version whole into a fresh bank, rechecked; its declarations. With `proven`, that statement's provider
    (section 3's) is a loaded `Proven` declaration."""
    var f = Fresh()
    var b = Budget(UInt64.MAX)
    var loading = _st9_load_into(target, f.bank, f.w, f.core, 2, b, version=Optional(Identity.from_hex(version)))
    if proven:
        var found = False
        for st in loading.statements:
            if st.identity == proven.value():
                for i in range(len(loading.identities)):
                    if loading.identities[i] == st.provider.identity:
                        assert_equal(Int(f.w[].view().decl_kind(DeclId(loading.decls[i]))), Int(DECL_PROVEN),
                                     "the statement's provider is loaded as a Proven")
                        found = True
        assert_true(found, "the statement's provider is loaded")
    return len(loading.decls)


def retained_base(path: String, version: Identity) raises -> _St9Base:
    var f = Fresh()
    var budget = Budget(UInt64.MAX)
    var imported = _st9_import_all(path, Optional(version), f.bank, f.w, f.core, budget)
    var base = _St9Base(imported.current, imported.manifest.copy(), [], [], imported=True)
    return base.copy()


def main() raises:
    var dir = mkdtemp()
    var target = dir + "/lib"
    var b = Budget(UInt64.MAX)

    # v1: one theorem; the writer emits format 2.2.
    assert_equal(convert(target, article(dir, "v1", V1), False), 0, "v1")
    var v1 = String(_current(target).value())
    var m1 = manifest(target, v1)
    same_index(target, m1, "v1")
    var p1 = provider_of(m1, PROVEN, 0)
    var retained = retained_base(target, Identity.from_hex(v1))

    # v2 over v1's imported statements: the axiom resolves to v1's stand-in, so v2 declares no axiom and needs no
    # source; its partition is detached and section 1 names v1's Proven by its library identity (T3).
    assert_equal(convert(target, article(dir, "v2", V2), True), 0, "v2 over the imported v1")
    var v2 = String(_current(target).value())
    var m2 = manifest(target, v2)
    # Importer and bank are gone, and CURRENT advanced: every retained metadata field is still v1.
    assert_true(String(retained.current) == v1)
    assert_true(String(_file_hash(_encode_manifest(retained.manifest[], b))) == v1,
                "shared base metadata outlives the import and remains immutable across publication")
    assert_true(String(m2.parent.value()) == v1, "v2's parent is v1")
    assert_equal(len(m2.partitions), 2, "one partition appended")
    assert_true(m2.partitions[0].file == m1.partitions[0].file, "v1's partition kept by hash")
    assert_true(m2.partitions[1].detached, "v2's partition is detached")
    for st in m2.statements:
        assert_true(st.kind != AXIOM, "no axiom: the stated axiom is v1's theorem")
    var p2 = provider_of(m2, PROVEN, 1)
    var names = section1(target, m2.partitions[1].file)
    var found = False
    for id in names:
        found = found or id == p1[1]
    assert_true(found, "section 1 names v1's Proven by its library identity")
    same_index(target, m2, "v2")
    # Reloaded with the base loaded (whole) and with the base imported (its additions alone).
    # v2's local p has v1's binding site: loaded whole, v2's chain maps it to v1's local and fix frame (ST9.8).
    assert_equal(whole(target, v2), 2, "v2 loads whole: v1's theorem and v2's")
    var f = Fresh()
    var imported = _st9_import_all(target, Optional(Identity.from_hex(v1)), f.bank, f.w, f.core, b)
    assert_equal(len(imported.decls), 1, "v1's statement layer: one stand-in")
    var additions = _st9_load_into(target, f.bank, f.w, f.core, 2, b, version=Optional(Identity.from_hex(v2)),
                                   additions=True)
    assert_equal(len(additions.decls), 1, "v2's additions load over v1's imported statements")
    # v2's proof cites v1's provider: its sub-partition 1 depends on it.
    var deps = _st9_library_dependents(target, [p1[0], p2[0]], b)
    assert_equal(len(deps[0]), 1, "one sub-partition cites p = p")
    assert_equal(deps[0][0], 1, "v2's")
    assert_equal(len(deps[1]), 0, "nothing cites (p = p) = (p = p)")

    # Refused, each leaving v2 current: withdrawing p = p (v2's proof cites it), and edits without a base.
    var refused: List[String] = ["--withdraw", String(p1[0])]
    assert_equal(convert(target, article(dir, "v3a", V1), True, refused^), 1, "a cited statement is not withdrawn")
    assert_true(String(_current(target).value()) == v2, "a refused version leaves v2 current")
    var unbased: List[String] = ["--supersede", String(p1[0])]
    assert_equal(convert(dir + "/other", article(dir, "v3b", V1), False, unbased^), 1, "an edit needs a base")

    # v3 over v2's imported statements: the axiom q = q and a theorem citing it, its own chain.
    var source: List[String] = ["--source", "Test|v3|detached|q"]
    assert_equal(convert(target, article(dir, "v3", V3), True, source^), 0, "v3 assumes q = q")
    var v3 = String(_current(target).value())
    var m3 = manifest(target, v3)
    assert_equal(len(m3.partitions), 3, "v3 appends a partition")
    assert_true(m3.partitions[2].detached, "v3's partition starts its own detached chain")
    var a3 = provider_of(m3, AXIOM, 2)
    same_index(target, m3, "v3")
    assert_equal(whole(target, v3), 4, "v3 loads whole: its axiom and theorem after v1's and v2's theorems")

    # v4 over v3's imported statements: q = q proved, superseding the axiom; (p = p) = (p = p) withdrawn.
    var edits: List[String] = ["--supersede", String(a3[0]), "--withdraw", String(p2[0])]
    assert_equal(convert(target, article(dir, "v4", V4), True, edits^), 0, "v4 supersedes and withdraws")
    var v4 = String(_current(target).value())
    var m4 = manifest(target, v4)
    assert_equal(len(m4.partitions), 4, "v4 appends a partition")
    assert_true(m4.partitions[3].detached, "v4's partition starts its own detached chain")
    assert_equal(len(m4.superseded), 1, "one superseded provider")
    assert_true(m4.superseded[0].statement == a3[0] and m4.superseded[0].provider.identity == a3[1],
                "v3's axiom is superseded")
    assert_equal(m4.superseded[0].partition, 2, "in v3's partition")
    var p4 = provider_of(m4, PROVEN, 3)
    assert_true(p4[0] == a3[0], "v4 provides q = q")
    assert_true(p4[1] != a3[1], "by a new declaration: a Proven, not the Axiom")
    for st in m4.statements:
        assert_true(st.identity != p2[0], "(p = p) = (p = p) is withdrawn")
    assert_equal(len(m4.withdrawn), 1, "one withdrawal recorded")
    same_index(target, m4, "v4")
    # Hand-built: v4's manifest listing its own Proven as a proof replaced in v3's partition, which never declared it,
    # is refused by the codec: the partition's declarations no longer match.
    var shaped = m4.copy()
    shaped.superseded[0].provider = Reference(p4[1], 0)
    var miscounted = False
    try:
        _ = _encode_manifest(shaped, b)
    except e:
        miscounted = e.kind == StoreErrorKind.FORMAT and "declaration index lists" in e.message
    assert_true(miscounted, "a replaced proof at a partition that does not declare it is refused")
    # The canonical name, which v3's Axiom and v4's Proven share, resolves to the provider sections 3 and 7 name.
    var lib = Library.open(target)
    var info = lib.find(String("judgment.stmt.", a3[0]))
    assert_true(Bool(info), "q = q is found by its canonical name")
    assert_equal(info.value().kind, "theorem", "the name resolves to v4's Proven")
    assert_equal(info.value().partition, 3, "in v4's partition")
    assert_true(info.value().provider.identity == p4[1], "the section-7 provider")
    # Four versions, three detached chains, each over the theory before it: v4 loads whole and rechecks, with both
    # declarations of the name, and the statement's provider is the Proven.
    assert_equal(whole(target, v4, Optional(a3[0])), 5, "v4 loads whole")

    # Replacing a proof (I4b). v5 proves X; v6 proves Y through X, so Y's proof cites X (section 7's proof citations).
    assert_equal(convert(target, article(dir, "v5", V5), True), 0, "v5 proves X")
    var v5 = String(_current(target).value())
    var x = provider_of(manifest(target, v5), PROVEN, 4)
    assert_equal(convert(target, article(dir, "v6", V6), True), 0, "v6 proves Y through X")
    var v6 = String(_current(target).value())
    var m6 = manifest(target, v6)
    var y = provider_of(m6, PROVEN, 5)
    var y_at = m6.find_decl(y[1]).value()
    var x_at = m6.find_decl(x[1]).value()
    assert_true(x_at in m6.decls[y_at].proof_cites, "Y's proof cites X")
    same_index(target, m6, "v6")
    # Refused, each leaving v6 current: withdrawing X, which Y's proof cites; a new proof of X through Y, which
    # depends on X (circular).
    var cited_x: List[String] = ["--withdraw", String(x[0])]
    assert_equal(convert(target, article(dir, "v7a", V1), True, cited_x^), 1, "X is cited by Y's proof")
    var circular: List[String] = ["--supersede", String(x[0])]
    assert_equal(convert(target, article(dir, "v7c", V7C), True, circular^), 1, "a new proof of X through Y")
    assert_true(String(_current(target).value()) == v6, "refused versions leave v6 current")
    # v7: Y's proof replaced by one that cites nothing, and X, which only Y's replaced proof cited, withdrawn.
    var replace: List[String] = ["--supersede", String(y[0]), "--withdraw", String(x[0])]
    assert_equal(convert(target, article(dir, "v7", V7), True, replace^), 0, "v7 replaces Y's proof and withdraws X")
    var v7 = String(_current(target).value())
    var m7 = manifest(target, v7)
    assert_equal(len(m7.partitions), 7, "v7 appends a partition")
    var y7 = provider_of(m7, PROVEN, 6)
    assert_true(y7[0] == y[0] and y7[1] == y[1], "Y keeps its statement and its declaration")
    var entry = m7.decls[m7.find_decl(y[1]).value()].copy()
    assert_equal(entry.partition, 6, "section 7 places Y at its new proof")
    assert_equal(len(entry.proof_cites), 0, "the new proof cites nothing")
    var recorded = False
    for e in m7.superseded:
        recorded = recorded or (e.statement == y[0] and e.provider.identity == y[1] and e.partition == 5)
    assert_true(recorded, "section 8 records the replaced proof in v6's partition")
    for st in m7.statements:
        assert_true(st.identity != x[0], "X is withdrawn")
    assert_true(Bool(m7.find_decl(x[1])), "X's declaration stays in v5's partition")
    same_index(target, m7, "v7")
    var named = Library.open(target).find(String("judgment.stmt.", y[0]))
    assert_true(Bool(named) and named.value().partition == 6, "Y's name resolves to its new proof's partition")
    # The whole load declares Y at both proofs and checks both; X is declared in v5's partition for the old one.
    assert_equal(whole(target, v7, Optional(y[0])), 8, "v7 loads whole: Y at both proofs, with X for the old one")
    # v8 withdraws Y, whose proof v7 replaced: section 8 keeps the replaced proof's entry, which section 7 still
    # classifies, and v8 loads whole.
    var drop_y: List[String] = ["--withdraw", String(y[0])]
    assert_equal(convert(target, article(dir, "v8", V1), True, drop_y^), 0, "v8 withdraws Y")
    var v8 = String(_current(target).value())
    var m8 = manifest(target, v8)
    for st in m8.statements:
        assert_true(st.identity != y[0], "Y is withdrawn")
    var kept = False
    for e in m8.superseded:
        kept = kept or (e.statement == y[0] and e.provider.identity == y[1] and e.partition == 5)
    assert_true(kept, "section 8 keeps the replaced proof's entry")
    same_index(target, m8, "v8")
    assert_equal(whole(target, v8), 8, "v8 loads whole")
    print("st9 detached: v1 → v2 (stand-in, v1's local) → v3 (axiom) → v4 (supersede, withdraw) → v5, v6 →",
          "v7 (a replaced proof, a released lemma) → v8 (a replaced theorem withdrawn); whole and additions loads verified")
