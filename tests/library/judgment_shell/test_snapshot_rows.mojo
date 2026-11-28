"""`snapshot_rows` (Store implementer interface): a sealed snapshot's rows, read-only, exactly its verified prefix.

`SnapshotRows` holds an immutable `DagView`, the profile, the core's and the profile's extent, the profile axioms and
whether the snapshot holds a library version's declarations: no writer, bank or session. The test checks that

1. the view covers exactly the snapshot's verified prefix: every row below its top is verified, and its declarations
   are the core's and the session's, counted independently through a session over the snapshot;
2. a later seal over the same bank does not widen an earlier snapshot's rows, and reading them twice gives the same
   prefix (reading writes nothing);
3. the profile axioms are the session's `profile_axiom`s, the profile is `none` and there are no imports.
"""
from std.testing import assert_equal, assert_true

from termbank.dag import DeclId, DECL_AXIOM, T_DECL
from judgment_shell import SnapshotRows, snapshot_rows
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core, _decls_above_core


def _decls(rows: SnapshotRows) raises -> Int:
    return Int(rows.view.counts_at(rows.view.top())[T_DECL])


def main() raises:
    var core = _core()
    var core_rows = snapshot_rows(core)
    var core_decls = _decls(core_rows)
    assert_equal(Int(core_rows.profile_end), core_decls, "the core snapshot has nothing past the core")

    var d = Session.open(core, 10_000_000)
    var t = d.declare_type("t")
    _ = d.symbol("c", t)
    _ = d.profile_axiom("p.principle", d.true_())
    _ = d.axiom("p.plain", d.true_())
    var first = d.seal()
    var rows = snapshot_rows(first)

    # 1. Exactly the verified prefix.
    assert_equal(UInt64(rows.view.watermark()), UInt64(rows.view.top()), "every row of the view is verified")
    var over = Session.open(first, 10_000_000)
    assert_equal(_decls(rows) - core_decls, _decls_above_core(over), "the core's and the session's declarations")
    assert_equal(_decls(rows) - core_decls, 4)
    assert_equal(rows.profile, 0, "built over the logic core")
    assert_equal(Int(rows.profile_end), core_decls)
    assert_true(not rows.imports)

    # 3. The profile axioms: the session's profile_axiom, not its plain axiom.
    assert_equal(len(rows.profile_axioms), 1)
    var principle = rows.profile_axioms[0]
    assert_equal(rows.view.decl_kind(DeclId(principle)), DECL_AXIOM)
    assert_equal(Int(principle), _decls(rows) - 2, "the third declaration past the core")

    # 2. A later seal of the same bank does not reach the earlier snapshot's rows; a second read is the same.
    var top = UInt64(rows.view.top())
    _ = over.symbol("later", over.import_type("t"))
    var second = over.seal()
    var later = snapshot_rows(second)
    assert_true(UInt64(later.view.top()) > top, "the later snapshot is longer")
    assert_equal(_decls(later), _decls(rows) + 1)
    var again = snapshot_rows(first)
    assert_equal(UInt64(again.view.top()), top, "the earlier snapshot's rows end where they did")
    assert_equal(_decls(again), _decls(rows))
    assert_equal(UInt64(rows.view.top()), top, "a view already read is immutable")
    print("PASS snapshot_rows reads exactly the verified prefix, read-only")
