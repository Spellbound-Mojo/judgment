"""The Store's `Library` read side (P4.5): `open`, `version`, `theorems`, `find` and `dependents`.

1. A converted library: bool-int with the classical profile, which the writer writes in format 2.2. `open` reads only
   the manifest. `theorems` lists its 82 theorems and the profile's statements under canonical names. `find` takes a
   statement identity and misses an unknown key; `dependents` reads the declaration index. After
   `convert_dag --base` appends a version, the opened library is no longer current, and both versions open.
2. A format-2.2 manifest built in memory: names come from an alias first, then from the provider's declaration name
   and part, then the canonical name. `find` works by name. `dependents` inverts the index's citations. The catalogue (P4 item 6): `categories(under=)`
   and `theorems(under=)` over dotted names, and the name syntax `valid_theorem_name`.
"""
from std.os import getenv, makedirs
from std.time import perf_counter_ns
from std.testing import assert_equal, assert_false, assert_true
from judgment_store import Library, StoreError, StoreErrorKind, TheoremInfo, valid_theorem_name
from judgment_store._convert_dag import _convert_main
from judgment_store._identity_types import Identity, Reference
from judgment_store.theorem_library import _check_export_name
from judgment_store._manifest import PROVEN, _Manifest, _ManifestDecl, _ManifestName, _ManifestPartition, _ManifestStatement

comptime BOOL_INT = ".cache/opentheory/bool-int-1.18/bool-int.art"


def _ident(first: Int) raises -> Identity:
    var id = Identity.from_hex(String("00" * 32))
    id.bytes[0] = UInt8(first)
    return id


def converted() raises:
    var dir = String(getenv("TMPDIR", "/tmp"), "/theorem_library.", perf_counter_ns())
    makedirs(dir)
    var lib_dir = dir + "/bool-int"
    var args: List[String] = ["convert_dag", "--out", lib_dir, "--profile", "classical", "--source",
                              "HOL Light|bool-int-1.18|bool-1.37|bool-int", BOOL_INT]
    assert_equal(_convert_main(args), 0, "bool-int converts")
    var lib = Library.open(lib_dir)
    assert_true(lib.is_current(), "just opened: current")
    var all = lib.theorems()
    var theorems = 0
    var profile = 0
    for t in all:
        if t.kind == "theorem":
            theorems += 1
            assert_true(t.name == String("judgment.stmt.", t.sid), "a canonical name")
            assert_true(t.partition >= 0, "a library sub-partition")
        elif t.kind == "profile":
            profile += 1
            assert_equal(t.partition, -1, "the profile")
    assert_equal(theorems, 82, "bool-int's theorems")
    assert_true(profile > 0, "the profile's statements")
    var first = all[0].copy()
    var found = lib.find(String(first.sid))
    assert_true(Bool(found) and found.value().sid == first.sid, "find by statement identity")
    assert_true(Bool(lib.find(first.name)), "find by canonical name")
    assert_false(Bool(lib.find("no.such.theorem")), "an unknown name")
    assert_false(Bool(lib.find(String("ab" * 32))), "an unknown statement identity")
    _ = lib.dependents(String(first.sid))
    # A later version: the opened library is no longer current; both versions open.
    var empty = dir + "/empty.art"
    with open(empty, "w") as f:
        f.write("6\nversion\n")
    var old = lib.version()
    var extend: List[String] = ["convert_dag", "--out", dir + "/plain", "--source",
                                "HOL Light|bool-int-1.18|bool-1.37|bool-int", BOOL_INT]
    assert_equal(_convert_main(extend), 0, "a plain library")
    var plain = Library.open(dir + "/plain")
    var again: List[String] = ["convert_dag", "--out", dir + "/plain", "--base", dir + "/plain", "--source",
                               "Test|e-1|test|e", empty]
    assert_equal(_convert_main(again), 0, "a second version")
    assert_false(plain.is_current(), "a later version was published")
    var before = Library.open(dir + "/plain", Optional(plain.version()))
    assert_true(before.version() == plain.version(), "the old version opens")
    assert_true(Library.open(dir + "/plain").version() != plain.version(), "CURRENT is the new version")
    _ = old
    print("theorem library: converted:", theorems, "theorems,", profile, "profile statements; versions open")


def catalogue_index() raises:
    # Three declarations: c (a constant, no statement), d (a definition of c, provider of s1, cites c), t (a theorem,
    # provider of s2, cites c and d). s1 has the alias "c_def"; s2 is named by t's declaration name.
    var c = _ident(1)
    var d = _ident(2)
    var t = _ident(3)
    var s1 = _ident(10)
    var s2 = _ident(11)
    var parts = List[_ManifestPartition]()
    parts.append(_ManifestPartition("lib", 0, _ident(99), 0, 0, _ident(99), List[Int](), 3, 2, 1, 0))
    var statements = List[_ManifestStatement]()
    statements.append(_ManifestStatement(s1, 3, Optional(0), Reference(d, 0), 1))
    statements.append(_ManifestStatement(s2, PROVEN, Optional(0), Reference(t, 0), 0))
    # Three more theorems named in the catalogue (P4 item 6): algebra.group, algebra.ring, logic.
    statements.append(_ManifestStatement(_ident(12), PROVEN, Optional(0), Reference(_ident(22), 0), 0))
    statements.append(_ManifestStatement(_ident(13), PROVEN, Optional(0), Reference(_ident(23), 0), 0))
    statements.append(_ManifestStatement(_ident(14), PROVEN, Optional(0), Reference(_ident(24), 0), 0))
    var names = List[_ManifestName]()
    names.append(_ManifestName("algebra.group.assoc", 2, List[String]()))
    names.append(_ManifestName("algebra.ring.distrib", 3, List[String]()))
    names.append(_ManifestName("c_def", 0, List[String]()))
    names.append(_ManifestName("logic.refl", 4, List[String]()))
    var m = _Manifest(List[Identity](), None, parts^, statements^, names^, [])
    m.decls.append(_ManifestDecl(c, 0, 0, 1, List[UInt8]("c".as_bytes()), List[Int]()))
    m.decls.append(_ManifestDecl(d, 0, 1, 2, List[UInt8]("c".as_bytes()), [0]))
    m.decls.append(_ManifestDecl(t, 0, 2, 4, List[UInt8]("my_thm".as_bytes()), [0, 1]))
    var lib = Library(String("/nonexistent"), _ident(50), m^)
    var all = lib.theorems()
    assert_equal(all[0].name, String("c_def"), "an alias first")
    assert_equal(all[1].name, String("my_thm"), "else the provider's declaration name")
    assert_equal(len(all[1].citations), 2, "t cites c and d")
    assert_true(Bool(lib.find("my_thm")) and lib.find("my_thm").value().sid == s2, "find by declaration name")
    assert_true(Bool(lib.find("c_def")) and lib.find("c_def").value().sid == s1, "find by alias")
    var deps = lib.dependents("c_def")
    assert_equal(len(deps), 1, "t cites d: one dependent of c_def")
    assert_true(deps[0].sid == s2, "it is my_thm")
    assert_equal(len(lib.dependents("my_thm")), 0, "nothing cites t")
    # The catalogue: categories from the dotted names, theorems under a category.
    var top = lib.categories()
    assert_equal(len(top), 2, "algebra and logic; a theorem's own component is not a category")
    assert_true(top[0] == "algebra" and top[1] == "logic", "in byte order")
    var algebra = lib.categories(under="algebra")
    assert_true(len(algebra) == 2 and algebra[0] == "group" and algebra[1] == "ring", "below algebra")
    assert_equal(len(lib.categories(under="algebra.group")), 0, "a category of theorems only")
    assert_equal(len(lib.theorems(under="algebra")), 2, "two theorems below algebra")
    var group = lib.theorems(under="algebra.group")
    assert_true(len(group) == 1 and group[0].name == "algebra.group.assoc", "one below algebra.group")
    assert_equal(len(lib.theorems(under="alg")), 0, "a category is whole components")
    assert_equal(len(lib.theorems()), 5, "every statement")
    assert_true(Bool(lib.find("algebra.ring.distrib")), "find by a dotted name")
    # The name syntax: dot-separated snake_case components.
    assert_true(valid_theorem_name("hol_probability.martingale.martingale_convergence"), "a long name")
    assert_true(valid_theorem_name("x") and valid_theorem_name("a1.b_2"), "one component; digits and underscores")
    assert_true(valid_theorem_name("judgments.x") and valid_theorem_name("a.judgment"), "judgment is reserved first only")
    var bad: List[String] = ["", ".a", "a.", "a..b", "A.b", "a.B", "1a", "a.2b", "a-b", "_a", "a.b c", "a.b'",
                              "judgment", "judgment.stmt.x"]
    for name in bad:
        assert_false(valid_theorem_name(name), String("not a theorem name: '", name, "'"))
    # The export-name table, the same as test_ws_session's: ws_session's `_export_name` must accept and refuse
    # exactly what `_check_export_name` does (judgment_shell cannot import the Store).
    var sid = String("0123456789abcdef" * 4)
    var good: List[String] = ["my.t", "a", "a1_b.c_2", "judgments.t", String("judgment.stmt.", sid),
                              String("judgment.stmt.", sid.upper())]
    var refused_names: List[String] = ["My.t", "my..t", ".t", "my.", "my.1t", "my-t", "", "judgment", "judgment.x",
                                       "judgment.stmt.AB12", String("judgment.stmt.", sid, "0"),
                                       String("judgment.stmt.", String(sid[byte=0:63]), "g")]
    for name in good:
        _check_export_name(name)
    for name in refused_names:
        var refusing = False
        try:
            _check_export_name(name)
        except e:
            refusing = e.kind == StoreErrorKind.LIBRARY
        assert_true(refusing, String("an export name refused: '", name, "'"))
    print("theorem library: format 2.2: aliases, declaration names, find by name, dependents, the catalogue")


def _ident_u16(n: Int) raises -> Identity:
    var id = Identity.from_hex(String("00" * 32))
    id.bytes[0] = UInt8((n >> 8) & 0xFF)
    id.bytes[1] = UInt8(n & 0xFF)
    return id


def _pad4(n: Int) -> String:
    var s = String(n)
    while s.byte_length() < 4:
        s = "0" + s
    return s^


def test_binary_search_find() raises:
    comptime N = 3093
    var parts = List[_ManifestPartition]()
    parts.append(_ManifestPartition("lib", 0, _ident(99), 0, 0, _ident(99), List[Int](), N, N, N, 0))
    var statements = List[_ManifestStatement](capacity=N)
    var names = List[_ManifestName](capacity=N)
    for i in range(N):
        var sid = _ident_u16(i + 1)
        statements.append(_ManifestStatement(sid, PROVEN, Optional(0), Reference(_ident_u16(10000 + i), 0), 0))
        names.append(_ManifestName(String("cat.thm_", _pad4(i)), i, List[String]()))
    var m = _Manifest(List[Identity](), None, parts^, statements^, names^, [])
    var lib = Library(String("/nonexistent"), _ident(55), m^)
    var t0 = perf_counter_ns()
    for i in range(N):
        var alias_name = String("cat.thm_", _pad4(i))
        var by_name = lib.find(alias_name)
        assert_true(Bool(by_name) and by_name.value().sid == _ident_u16(i + 1), "binary search finds every alias")
        var by_sid = lib.find(String(_ident_u16(i + 1)))
        assert_true(Bool(by_sid) and by_sid.value().name == alias_name, "binary search finds every sid")
    # Boundary misses: before first, between entries, after last.
    assert_false(Bool(lib.find("cat.thm_")), "miss before first alias")
    assert_false(Bool(lib.find("cat.thm_1500x")), "miss between aliases")
    assert_false(Bool(lib.find("cat.thm_9999")), "miss after last alias")
    assert_false(Bool(lib.find(String(_ident_u16(0)))), "miss before first sid")
    assert_false(Bool(lib.find(String(_ident_u16(N + 1)))), "miss after last sid")
    var ms = (perf_counter_ns() - t0) // 1_000_000
    print("theorem library: binary search over", N, "aliases + sids:", ms, "ms")


def test_dependents_and_categories_scale() raises:
    # Target #5: Library.__init__ O(1) reverse-index dedup, O(K log K) dependents via _decl_statements,
    # and O(S + C log C) categories via Dict dedup + merge sort.
    comptime N = 2000
    var parts = List[_ManifestPartition]()
    parts.append(_ManifestPartition("lib", 0, _ident(99), 0, 0, _ident(99), List[Int](), N, N, N, 0))
    var statements = List[_ManifestStatement](capacity=N)
    var names = List[_ManifestName](capacity=N)
    var decls = List[_ManifestDecl](capacity=N)
    # Put categories in reverse order across aliases so merge sort must reorder all C distinct categories.
    # Alias names themselves must stay sorted in manifest order: `c_0000.thm` .. `c_1999.thm` vs
    # `top.z_1999.thm` (we interleave two levels so `categories(under="top")` sees 500 distinct categories
    # repeated 4x each in non-sorted statement order!).
    for i in range(N):
        var sid = _ident_u16(i + 1)
        var did = _ident_u16(10000 + i)
        statements.append(_ManifestStatement(sid, PROVEN, Optional(0), Reference(did, 0), 0))
        var cites = List[Int]()
        var proof_cites = List[Int]()
        if i > 0:
            # Every declaration cites decl 0 in BOTH cites and proof_cites (tests O(1) dedup!).
            cites.append(0)
            proof_cites.append(0)
            # Also cite the immediate predecessor so sparse dependents are tested too.
            if i > 1:
                proof_cites.append(i - 1)
        decls.append(_ManifestDecl(did, 0, i, 4, List[UInt8](), cites^, proof_cites^))
    # Build names in sorted order, mapping to statements in reverse category order.
    # Statements 0..1999: statement `i` gets category `g_<499 - (i % 500)>`.
    # Since `names` is sorted by alias string, we emit aliases `top.g_0000.t_0000` .. `top.g_0499.t_0003`.
    for cat in range(500):
        for rep in range(4):
            var stmt_idx = rep * 500 + (499 - cat)
            names.append(_ManifestName(String("top.g_", _pad4(cat), ".t_", _pad4(rep)), stmt_idx, List[String]()))
    var m = _Manifest(List[Identity](), None, parts^, statements^, names^, [])
    m.decls = decls^
    var t0 = perf_counter_ns()
    var lib = Library(String("/nonexistent"), _ident(56), m^)
    var init_ms = (perf_counter_ns() - t0) // 1_000_000

    # Popular root: decl 0 is cited by all 1,999 other declarations (via both cites and proof_cites);
    # dependents must deduplicate and preserve exact manifest statement order 1..N-1.
    var t1 = perf_counter_ns()
    var root_deps = lib.dependents(String(_ident_u16(1)))
    assert_equal(len(root_deps), N - 1, "decl 0 has all N-1 statements as unique dependents")
    assert_true(root_deps[0].sid == _ident_u16(2), "first dependent is statement 1")
    assert_true(root_deps[N - 2].sid == _ident_u16(N), "last dependent is statement N-1")
    # Sparse dependents across all N statements (previously O(N^2 log N)):
    for i in range(1, N - 1):
        var deps = lib.dependents(String(_ident_u16(i + 1)))
        assert_equal(len(deps), 1, "each chain node has exactly 1 dependent")
        assert_true(deps[0].sid == _ident_u16(i + 2), "exact next statement")
    assert_equal(len(lib.dependents(String(_ident_u16(N)))), 0, "tail has 0 dependents")
    var deps_ms = (perf_counter_ns() - t1) // 1_000_000

    # Categories: 500 distinct sub-categories under "top", returned in exact byte order.
    var t2 = perf_counter_ns()
    var cats = lib.categories(under="top")
    var cats_ms = (perf_counter_ns() - t2) // 1_000_000
    assert_equal(len(cats), 500, "500 distinct categories under top")
    for c in range(500):
        assert_equal(cats[c], String("g_", _pad4(c)), "categories sorted in byte order")
    print("theorem library: scale init=", init_ms, "ms, all", N, "dependents=", deps_ms, "ms, 500 categories=", cats_ms, "ms")


def main() raises:
    catalogue_index()
    test_binary_search_find()
    test_dependents_and_categories_scale()
    converted()
