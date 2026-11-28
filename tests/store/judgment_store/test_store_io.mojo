"""Deferred Store effects, typed refusals, retryable changes and scoped article cleanup."""
from std.os import listdir, makedirs
from std.ffi import c_int, external_call
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_false, assert_true
from fp.effects.async_runtime import IO, run
from termbank import Budget
from judgment_shell import Session, TheoremExport
from judgment_store import Article, Library, StoreError, StoreErrorKind, write_article, write_article_io
from judgment_store._effects import _run_store_io
from judgment_store._library_files import _c_path, _close, _create_exclusive, _file_id_at, _list_directory
from judgment_store._library_files import _open_regular_at, _open_root, _open_subdirectory, _random_token, _read_file_at, _set_mtime_at, _status_at
from judgment_store.article_source import _remove_tree


def _rename(source: String, target: String) raises:
    var from_bytes = _c_path(source)
    var to_bytes = _c_path(target)
    assert_equal(external_call["rename", Int32](from_bytes.unsafe_ptr(), to_bytes.unsafe_ptr()), Int32(0))


def _directory(article: Article) -> IO[String, StoreError]:
    return IO[String, StoreError].pure(article.directory)


def _fail(article: Article) -> IO[NoneType, StoreError]:
    _ = article
    return IO[NoneType, StoreError].raise_error(StoreError(StoreErrorKind.LIBRARY, "body refused"))


def _cancel(article: Article) -> IO[NoneType, StoreError]:
    _ = article
    return IO[NoneType, StoreError].canceled()


def _check(directory: String) raises:
    var path = directory + "/library"
    var unopened = Library.open_io(path)
    var create = Library.create_io(path, "none")
    assert_false(exists(path), "constructing IO must not create a directory or read a missing manifest")
    var lib = _run_store_io(create^)
    var opened = _run_store_io(unopened^)
    assert_true(lib.version() == opened.version(), "CURRENT is read at execution")
    _ = Library.create_io(directory + "/dropped", "none")
    assert_false(exists(directory + "/dropped"), "dropping an unopened action has no effects")
    var profile = _run_store_io(lib.profile_snapshot_io())
    var session = Session.open(profile)
    var fact = session.prove_step("io.truth", session.refl(session.true_()))
    var first = lib.change()
    first.add(session.export(fact, "io.truth"))
    var stale = lib.change()
    stale.add(session.export(fact, "io.alias"))
    var current = lib.is_current_io()
    var publish = first^.publish_io()
    assert_true(lib.is_current(), "publication is deferred")
    var published = _run_store_io(publish^)
    var version = published.result.copy().raise_on_err()
    assert_true(published.change.published.value() == version, "completed operation returns its state")
    assert_false(_run_store_io(current^), "current-version check is deferred")
    var refused = False
    try:
        _ = stale.publish()
    except e:
        refused = e.kind == StoreErrorKind.CONFLICT
    assert_true(refused, "stale publication refuses with the original typed error")
    assert_equal(len(stale.exports), 1, "failure restores the pending change")
    assert_false(Bool(stale.published), "failed change remains unpublished")
    stale.rebase()
    _ = stale.publish()
    var latest = Library.open(path)
    assert_true(Bool(latest.find("io.alias")), "the restored change can rebase and publish")
    var snapshot = _run_store_io(latest.snapshot_io(workers=2))
    var loaded = Session.open(snapshot)
    assert_equal(loaded.import_fact("io.truth").format(), "⊢ True = True")
    var report = _run_store_io(latest.recheck_io(workers=2))
    assert_true(report.version == latest.version())
    # Statement import still mutates only the caller's workspace, through owned read results.
    var cited = Session.open(profile)
    assert_true(cited.import_theorem(latest, "io.truth").format().startswith("[imported] [axiom] ⊢ True = True"),
                "statement-only imports retain their explicit imported-assumption provenance")
    var work = Budget(0)
    refused = False
    try:
        _ = latest.snapshot(work)
    except e:
        refused = e.kind == StoreErrorKind.LIMIT
    assert_true(refused, "load preserves typed budget refusal")
    assert_equal(work.remaining, UInt64(0))
    # Constructing a load must not cache partition bytes before the effect runs.
    var pending_load = latest.snapshot_io()
    var part = String(path, "/parts/", latest._catalog[].manifest.partitions[0].file, ".jlp")
    _rename(part, part + ".held")
    refused = False
    try:
        _ = _run_store_io(pending_load^)
    except e:
        refused = e.kind == StoreErrorKind.MISSING_DEPENDENCY
    _rename(part + ".held", part)
    assert_true(refused, "partition bytes are read at IO execution, not construction")
    var scratch = directory + "/scratch"
    makedirs(scratch)
    var article_path = directory + "/proof.art"
    var exports = List[TheoremExport]()
    exports.append(session.export(fact, "io.truth"))
    var write = write_article_io(article_path, exports.copy(), scratch=scratch)
    assert_false(exists(article_path), "article writing is deferred")
    _ = _run_store_io(write^)
    assert_true(exists(article_path))
    assert_equal(len(listdir(scratch)), 0, "verification releases scratch files")
    var sync_path = directory + "/sync.art"
    work = Budget(UInt64.MAX)
    write_article(sync_path, exports, work, scratch=scratch)
    assert_true(work.remaining < UInt64.MAX, "sync write returns its charged budget")
    with open(article_path, "r") as a:
        with open(sync_path, "r") as b:
            assert_equal(a.read(), b.read(), "sync and IO APIs share one encoder")
    var scoped = Article.resource(article_path, scratch=scratch).use(_directory)
    assert_equal(len(listdir(scratch)), 0, "resource construction does not acquire")
    var temporary = _run_store_io(scoped^)
    assert_false(exists(temporary), "resource releases after success")
    var failure = run(Article.resource(article_path, scratch=scratch).use(_fail))
    assert_true(Bool(failure) and failure.value().is_err(), "body failure is retained")
    assert_equal(len(listdir(scratch)), 0, "resource releases after failure")
    var canceled = run(Article.resource(article_path, scratch=scratch).use(_cancel))
    assert_false(Bool(canceled), "body cancellation is retained")
    assert_equal(len(listdir(scratch)), 0, "resource releases after cancellation")
    var missing = run(Article.open_io(directory + "/missing.art", scratch=scratch))
    assert_true(Bool(missing) and missing.value().is_err(), "acquisition fails in IO")
    assert_equal(len(listdir(scratch)), 0, "failed acquisition releases its directory")
    var sealed = session.seal()
    var empty = Library.create(directory + "/snapshot", "none")
    var change = empty.change()
    work = Budget(0)
    refused = False
    try:
        change.add_snapshot(sealed, "", work)
    except e:
        refused = e.kind == StoreErrorKind.LIMIT
    assert_true(refused, "snapshot preparation fails under its allowance")
    assert_equal(work.remaining, UInt64(0), "failure restores the caller's allowance")
    assert_false(Bool(change.snapshot), "failure leaves the change empty")
    var added = _run_store_io(change^.add_snapshot_io(sealed, ""))
    _ = added.result.copy().raise_on_err()
    assert_true(Bool(added.change.snapshot), "owned snapshot transcription succeeds")
    _ = added.change.publish()
    print("Store IO: deferred reads/writes, checked imports, conflict recovery, budgets, and resource cleanup passed")


def main() raises:
    var directory = mkdtemp()
    try:
        _file_primitives(directory)
        _check(directory)
    except e:
        _remove_tree(directory)
        raise e^
    _remove_tree(directory)


def _file_primitives(directory: String) raises:
    var root = _open_root(directory + "/files", True)
    assert_equal(_random_token().byte_length(), 32)
    var data: List[UInt8] = [1, 2, 3, 4]
    var created = _create_exclusive(root, "item", Span(data))
    assert_true(created)
    assert_false(_create_exclusive(root, "item", Span(data)))
    var status = _status_at(root, "item").value()
    assert_true(status.regular)
    assert_equal(status.size, 4)
    assert_true(_file_id_at(root, "item").value() == created.value())
    assert_equal(_read_file_at(root, "item", 4).value(), data)
    assert_false(_read_file_at(root, "missing", 4))
    _set_mtime_at(root, "item", Optional(Int64(123)))
    assert_equal(_status_at(root, "item").value().mtime, 123)
    var child = _open_subdirectory(root, "sub", True)
    assert_true(child)
    _close(child.value(), "sub")
    var target = _c_path("item")
    var link = _c_path("link")
    assert_equal(external_call["symlinkat", c_int](target.unsafe_ptr(), root, link.unsafe_ptr()), c_int(0))
    assert_false(_status_at(root, "link").value().regular)
    var refused = False
    try:
        _ = _open_regular_at(root, "link")
    except e:
        refused = e.kind == StoreErrorKind.FORMAT
    assert_true(refused, "a symbolic link is never followed as a regular library file")
    var entries = _list_directory(root, 3)
    assert_equal(len(entries), 3)
    var types = List[UInt8]()
    for entry in entries:
        types.append(entry.type)
    assert_true(UInt8(8) in types)
    assert_true(UInt8(4) in types)
    assert_true(UInt8(10) in types)
    refused = False
    try:
        _ = _list_directory(root, 2)
    except e:
        refused = e.kind == StoreErrorKind.LIMIT
    assert_true(refused, "directory iteration retains its entry capacity")
    _close(root, "files")
