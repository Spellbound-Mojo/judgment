"""A whole recheck of a proof-DAG library version (P4.3, P5.2 S-b): `Library.recheck`.

bool-def then bool-int, converted into small sub-partitions with no profile, are rechecked whole at 1, 2 and 4
workers: each report names the version, verifies every row, and lists the same declarations in the same order with
the same provider and export counts. A recheck writes no file: every file's bytes, and the hash its name gives, are
unchanged. A snapshot of the version holds the same rows the recheck verified, and a session over it imports each
theorem by every name `find` takes for it. A spent budget is LIMIT.
"""
from std.os import listdir
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import LibErrorKind, Session
from judgment_store import Library, LibraryRecheck, StoreErrorKind
from judgment_store._convert_dag import _convert_main
from judgment_store._library_files import _file_hash

comptime BOOL_DEF = ".cache/opentheory/bool-def-1.11/bool-def.art"
comptime BOOL_INT = ".cache/opentheory/bool-int-1.18/bool-int.art"


def _files(path: String) raises -> List[String]:
    # Every manifest and partition file with its bytes' hash, and CURRENT's contents.
    var out = List[String]()
    for dir in ["manifests", "parts"]:
        var names = listdir(String(path, "/", dir))
        sort(names)
        for name in names:
            with open(String(path, "/", dir, "/", name), "r") as f:
                var data = f.read_bytes()
                out.append(String(dir, "/", name, "=", _file_hash(Span(data))))
    with open(String(path, "/CURRENT"), "r") as f:
        out.append(String("CURRENT=", f.read()))
    return out^


def _same_report(a: LibraryRecheck, b: LibraryRecheck, what: String) raises:
    assert_true(a.version == b.version, String(what, ": the version"))
    assert_equal(a.rows, b.rows, String(what, ": the rows"))
    assert_equal(a.providers, b.providers, String(what, ": the providers"))
    assert_equal(a.exports, b.exports, String(what, ": the exports"))
    assert_equal(len(a.declarations), len(b.declarations), String(what, ": the declarations"))
    for i in range(len(a.declarations)):
        assert_true(a.declarations[i] == b.declarations[i], String(what, ": declaration ", i))


def main() raises:
    var dir = mkdtemp()
    var path = String(dir, "/bool")
    var args: List[String] = ["convert_dag", "--out", path, "--name", "bool", "--progress", "1000", "--sub-bytes",
                              "16384", "--source", "HOL Light|bool-def-1.11|bool-1.37|bool-def", "--source",
                              "HOL Light|bool-int-1.18|bool-1.37|bool-int", BOOL_DEF, BOOL_INT]
    assert_equal(_convert_main(args), 0, "convert-dag publishes the library")
    var lib = Library.open(path)
    assert_true(len(lib._catalog[].manifest.partitions) > 1, "several sub-partitions")
    var before = _files(path)
    var b = Budget(UInt64.MAX)
    var one = lib.recheck(b, workers=1)
    assert_true(one.version == lib.version(), "the version opened")
    assert_true(one.rows > 0 and len(one.declarations) > 0 and one.exports > 0, String("a whole recheck: ", one))
    for workers in [2, 4]:
        _same_report(one, lib.recheck(b, workers=workers), String("at ", workers, " workers"))
    var after = _files(path)
    assert_equal(len(before), len(after), "a recheck writes no file")
    for i in range(len(before)):
        assert_equal(before[i], after[i], "a recheck changes no file")
    var snap = lib.snapshot(b, workers=4)
    assert_equal(UInt64(snap._view.view.watermark()), one.rows, "the snapshot holds the rows the recheck verified")
    # Every name `find` takes is importable (or refused with its reason): an article's theorem by its listed name
    # (its declaration's name, section 7) and by its canonical name, a theorem stated in key form included.
    var imported = 0
    for t in lib.theorems():
        for key in [t.name, String("judgment.stmt.", t.sid)]:
            var d = Session.open(snap)
            try:
                _ = d.import_fact(key)
                imported += 1
            except e:
                assert_true(e.kind == LibErrorKind.UNSUPPORTED, String(key, ": imported or refused with its reason: ",
                                                                        e))
    assert_true(imported > 0, "the library's theorems import by name")
    # A spent budget is LIMIT, not the load's LIBRARY.
    for k in range(2):
        var kind = Optional[StoreErrorKind]()
        var small = Budget(100)
        try:
            if k == 0:
                _ = lib.recheck(small)
            else:
                _ = lib.snapshot(small)
        except e:
            kind = e.kind
        assert_true(Bool(kind) and kind.value() == StoreErrorKind.LIMIT, "a spent budget is LIMIT")
    print("test_library_recheck_dag: ok")
