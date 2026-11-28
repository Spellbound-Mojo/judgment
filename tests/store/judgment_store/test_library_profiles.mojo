"""Exact profile descriptors track checked builders; identity order and every byte matter."""
from std.testing import assert_equal, assert_true
from judgment_store import Library, StoreErrorKind
from std.tempfile import mkdtemp
from termbank import Budget
from store.support.library_fs import remove_tree
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE, PROFILE_NONE
from judgment_store._profiles import _profile_identities, _st9_profile_of
from judgment_store._identity_types import Identity


def refused(ids: List[Identity]) raises:
    var caught = False
    try:
        _ = _st9_profile_of(ids)
    except error:
        caught = error.kind == StoreErrorKind.LIBRARY
    assert_true(caught, "only the exact ordered identities identify a built-in profile")


def main() raises:
    assert_equal(_st9_profile_of([]), PROFILE_NONE)
    for p in [PROFILE_CLASSICAL, PROFILE_ISABELLE]:
        var ids = _profile_identities(p)
        assert_equal(_st9_profile_of(ids), p, "descriptor drift: rebuild with generate_profiles.mojo")
        var changed = ids.copy()
        changed[0].bytes[0] ^= UInt8(1)
        refused(changed)
        changed = ids.copy()
        var first = changed[0]
        changed[0] = changed[1]
        changed[1] = first
        refused(changed)
        changed = ids.copy()
        _ = changed.pop()
        refused(changed)
    # Profile-only snapshots use the captured, checked manifest; no path reread is needed.
    var path = mkdtemp()
    var library = Library.create(path, "classical")
    remove_tree(path)
    var budget = Budget(UInt64.MAX)
    assert_equal(library.profile_snapshot(budget).profile(), PROFILE_CLASSICAL)
    var failed = False
    try:
        _ = library.recheck(budget)
    except:
        failed = True
    assert_true(failed, "a whole recheck still requires the library's files")
