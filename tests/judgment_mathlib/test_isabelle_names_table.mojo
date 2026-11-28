"""The override table of judgment_mathlib (ST9.9): it parses, and it separates every collision it was made for.

Each entry is a library name (Definition L-3a), listed once. The long names
the table settles, with the long names they collided with, resolve to
pairwise distinct names, and each override replaces a normalized name that
is missing or collides (Definition L-3b).
"""
from std.testing import assert_equal, assert_false, assert_true
from judgment_store._theorem_names import _NameOverrides, _normalized_name

comptime TABLE = "scripts/isabelle/isabelle_names.tsv"


def source(session: String, full: String) -> List[String]:
    return ["Isabelle", "Isabelle2025-2", session, "T", full]


def run() raises:
    """Run the test's checks."""
    var text: String
    with open(TABLE, "r") as f:
        text = f.read()
    var table = _NameOverrides.parse(text)
    # The bridge's eta axiom has no normalized name; the override gives it one.
    assert_false(Bool(_normalized_name("axiom-extensionality-1.9.eta")), "eta has no normalized name")
    assert_equal(table.name_of(["OpenTheory", "1.4", "axiom-extensionality-1.9", "axiom-extensionality", "eta"]),
                 "opentheory.axiom_extensionality.eta")
    # Each collision the dry runs and the statement-tier article found, as (session, overridden, other) full names.
    var pairs: List[Tuple[String, String, String]] = [
        ("HOL", "arity.Int.int.GCD.Gcd", "arity.Int.int.GCD.gcd"),
        ("HOL", "arity.Int.int.GCD.semiring_Gcd", "arity.Int.int.GCD.semiring_gcd"),
        ("HOL", "arity.Nat.nat.GCD.Gcd", "arity.Nat.nat.GCD.gcd"),
        ("HOL", "arity.Nat.nat.GCD.semiring_Gcd", "arity.Nat.nat.GCD.semiring_gcd"),
        ("HOL", "classrel.GCD.Gcd.Groups.times", "classrel.GCD.gcd.Groups.times"),
        ("HOL", "classrel.GCD.Gcd.Rings.dvd", "classrel.GCD.gcd.Rings.dvd"),
        ("HOL-Computational_Algebra", "arity.Formal_Power_Series.fps.GCD.Gcd",
         "arity.Formal_Power_Series.fps.GCD.gcd"),
        ("HOL-Computational_Algebra", "arity.Formal_Power_Series.fps.GCD.semiring_Gcd",
         "arity.Formal_Power_Series.fps.GCD.semiring_gcd"),
        ("HOL", "Nat.Nat.induct", "Nat.nat.induct"),
        ("HOL", "Nat.Nat.inducts", "Nat.nat.inducts"),
        ("HOL", "Nat.Suc_leD", "Nat.Suc_le_D"),
    ]
    var names = List[String]()
    for p in pairs:
        var a = String(p[0], ".", p[1])
        var b = String(p[0], ".", p[2])
        assert_equal(_normalized_name(a).value(), _normalized_name(b).value(), String(a, " collides with ", b))
        var x = table.name_of(source(p[0], p[1]))
        var y = table.name_of(source(p[0], p[2]))
        assert_true(x != y, String(a, " and ", b, " get distinct names"))
        assert_equal(y, _normalized_name(b).value(), String(b, " keeps its normalized name"))
        names.append(x)
        names.append(y)
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            assert_true(names[i] != names[j], String("one name for two long names: ", names[i]))


def main() raises:
    run()
    print("isabelle names table: parses, and separates the collisions it settles")
