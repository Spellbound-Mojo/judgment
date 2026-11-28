"""Acceptance V07: a forged or altered `TheoremExport` is refused at publication, and `CURRENT` stays as it was.

`TheoremExport` has public fields, so a caller can build one that `Session.export` never made. `LibraryChange.add`
accepts it; `publish` replays every row through the construction engine and the library's load rechecks it (ST7.6).
Each forgery below starts from a genuine export and changes one thing: the profile (`LIBRARY`, a session theorem over
another profile), the name, to the canonical name of a statement the export does not prove (`LIBRARY`), the
statement the `Proven` row states (`REPLAY`), and a proof row's rule (`REPLAY`).
"""
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from judgment_shell import Session, TheoremExport
from judgment_store import Library, StoreErrorKind
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL
from store.support.session import read
from termbank import Budget
from termbank.dag import T_NODE, T_PROOF


def refused(path: String, var forged: TheoremExport, kind: StoreErrorKind, what: String) raises:
    var before = read(String(path, "/CURRENT"))
    var change = Library.open(path).change()
    change.add(forged^)
    var got = String("accepted")
    try:
        _ = change.publish()
    except e:
        got = String(e.kind)
    assert_equal(got, String(kind), what)
    assert_equal(read(String(path, "/CURRENT")), before, String(what, ": CURRENT is unchanged"))


def main() raises:
    var budget = Budget(10000000)
    var path = String(mkdtemp(), "/lib")
    var lib = Library.create(path, "none")
    var s = Session.open(lib.profile_snapshot(budget))
    var t = s.truth(s.base())
    var both = s.prove_step("basics.both", s.and_intro(t, t))
    var truth = s.prove_step("basics.truth", s.truth(s.base()))

    # The genuine export publishes.
    var first = lib.change()
    first.add(s.export(truth, "basics.truth"))
    _ = first.publish()

    # Another profile than the library's.
    var profile = s.export(both, "basics.both")
    profile.profile = PROFILE_CLASSICAL
    refused(path, profile^, StoreErrorKind.LIBRARY, "another profile")

    # The canonical name of a statement this export does not prove.
    var name = s.export(both, "basics.both")
    name.name = String("judgment.stmt.", "0" * 64)
    refused(path, name^, StoreErrorKind.LIBRARY, "a canonical name of another statement")

    # The `Proven` row's statement is another term: its node's head, a core head, is replaced by the next one.
    var statement = s.export(both, "basics.both")
    var found = False
    for i in range(len(statement.rows)):
        if statement.rows[i].table == T_NODE and UInt64(i) == statement.statement:
            statement.rows[i].fields[0] += 1
            found = True
    assert_true(found, "the export has its statement's node")
    refused(path, statement^, StoreErrorKind.REPLAY, "another statement")

    # A proof row of another rule.
    var proof = s.export(both, "basics.both")
    found = False
    for i in range(len(proof.rows)):
        if proof.rows[i].table == T_PROOF and not found:
            proof.rows[i].fields[0] = proof.rows[i].fields[0] ^ 1
            found = True
    assert_true(found, "the export has a proof row")
    refused(path, proof^, StoreErrorKind.REPLAY, "a proof row of another rule")
    print("forged exports: another profile, name, statement and proof are refused; CURRENT is unchanged")
