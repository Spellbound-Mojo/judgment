"""Save a checked theorem and recover it in a fresh session."""

from std.tempfile import mkdtemp
from std.testing import assert_equal
from judgment import Session
from judgment_store import Identity, Library
from termbank import Budget


def main() raises:
    # Use your own persistent directory to keep the library between runs.
    var path = String(mkdtemp(), "/my_library")
    var budget = Budget(10_000_000)
    var library = Library.create(path, "none")
    var s = Session.open(library.profile_snapshot(budget))
    var proof = s.theorem("truth_refl", s.true_() == s.true_())
    proof.rfl()
    var theorem = proof.finish()

    var change = library.change()
    change.add(s.export(theorem, "basics.truth_refl"))
    var version = change.publish()
    print("Published theorems:", len(Library.open(path).theorems()))

    # This part can run in another process, with only the directory and version.
    var saved_version = String(version)
    var reopened = Library.open(path, version=Optional(Identity.from_hex(saved_version)))
    var loaded = Session.open(reopened.snapshot(budget))
    var recovered = loaded.import_fact("basics.truth_refl")
    assert_equal(reopened.version(), version)
    assert_equal(len(recovered.axioms()), 0)
    assert_equal(len(recovered.admissions()), 0)
    print("Reopened:", recovered)
    var reuse = loaded.theorem("reused", recovered.statement())
    reuse.exact(recovered)
    print("Reused:", reuse.finish())
