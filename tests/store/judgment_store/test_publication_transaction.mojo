"""Buffered and streaming publication share ST7.2 fault sites, ownership and commit outcomes."""
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_store import StoreErrorKind
from judgment_store._library_dir import _Faults, _Publication, _PublicationOutcome, _current, _publish, _publish_observed, _unlock
from store.support.library_fs import bytes_of, hash_of, manifest_of, remove_tree


def main() raises:
    var dir = mkdtemp()
    var p = bytes_of("p")
    var q = bytes_of("q")
    var parts = List[List[UInt8]]()
    parts.append(p.copy())
    parts.append(q.copy())
    parts.append(p.copy())
    # Input order differs from manifest order; publication follows the latter, including repeated files.
    var shuffled = List[List[UInt8]]()
    shuffled.append(q.copy())
    shuffled.append(p.copy())
    var base = manifest_of([], [], None)
    var v1 = hash_of(base)
    var manifest = manifest_of(["a", "b", "c"], parts, v1)
    var v2 = hash_of(manifest)
    var budget = Budget(UInt64.MAX)
    # 2 opening sites + 3 sites for each of p, q and the manifest + 5 commit sites.
    for streamed in [False, True]:
        for crash in [False, True]:
            for site in range(1, 18):
                var path = String(dir, "/", streamed, "-", crash, "-", site)
                _ = _publish(path, [], base, None, budget)
                var outcome = _PublicationOutcome()
                var failed = False
                var written = 0
                var reused = 0
                var sites = 0
                try:
                    if streamed:
                        var tx = _Publication(path, v1, _Faults(at=site, crash=crash, kind=StoreErrorKind.LIMIT))
                        try:
                            for part in parts:
                                _ = tx.install(Span(part), budget)
                            var done = tx.finish(manifest, budget)
                            written = done.written
                            reused = done.reused
                            sites = done.sites
                            outcome.replaced = tx.outcome.replaced
                        except error:
                            outcome.replaced = tx.outcome.replaced
                            tx.abort()
                            raise error^
                    else:
                        var faults = _Faults(at=site, crash=crash, kind=StoreErrorKind.LIMIT)
                        var done = _publish_observed(path, shuffled, manifest, v1, budget, faults, outcome)
                        written = done.written
                        reused = done.reused
                        sites = done.sites
                except error:
                    failed = True
                    assert_equal(error.kind, StoreErrorKind.LIMIT)
                    assert_equal("is current, but" in error.message, site >= 15)
                if not failed:
                    assert_equal(written, 3)
                    assert_equal(reused, 1)
                    assert_equal(sites, 16)
                assert_equal(failed, site <= 16)
                assert_equal(exists(String(path, "/parts/", hash_of(p), ".jlp")), site >= 4)
                assert_equal(exists(String(path, "/parts/", hash_of(q), ".jlp")), site >= 7)
                assert_equal(outcome.replaced, site >= 15)
                assert_true(_current(path).value() == (v2 if site >= 15 else v1))
                assert_equal(exists(path + "/LOCK"), crash and failed)
                if crash and failed:
                    _ = _unlock(path)
                remove_tree(path)
    # The buffered entry still refuses invalid input before creating a directory.
    for mode in range(3):
        var path = String(dir, "/invalid", mode)
        var bad_budget = Budget(0 if mode == 2 else UInt64.MAX)
        var failed = False
        try:
            _ = _publish(path, shuffled.copy() if mode == 1 else List[List[UInt8]](), base,
                         Optional(v1) if mode == 0 else None, bad_budget)
        except error:
            failed = error.kind == (StoreErrorKind.LIMIT if mode == 2 else StoreErrorKind.FORMAT)
        assert_true(failed)
        assert_true(not exists(path))
    # An interfering writer's CURRENT and replacement LOCK remain its own.
    for streamed in [False, True]:
        for steal in [False, True]:
            var path = String(dir, "/interference", streamed, steal)
            _ = _publish(path, [], base, None, budget)
            var faults = _Faults(interfere_at=0 if steal else 12, interfere_with=v2, steal_at=12 if steal else 0)
            var failed = False
            try:
                if streamed:
                    var tx = _Publication(path, v1, faults^)
                    try:
                        for part in parts:
                            _ = tx.install(Span(part), budget)
                        _ = tx.finish(manifest, budget)
                    except error:
                        tx.abort()
                        raise error^
                else:
                    var outcome = _PublicationOutcome()
                    _ = _publish_observed(path, shuffled, manifest, v1, budget, faults, outcome)
            except error:
                failed = error.kind == StoreErrorKind.CONFLICT
            assert_true(failed)
            assert_equal(exists(path + "/LOCK"), steal)
            assert_true(_current(path).value() == (v1 if steal else v2))
            remove_tree(path)
    remove_tree(dir)
