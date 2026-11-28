"""Header names and the visible declarations: a header premise may take the name of a theorem this session proved,
which names a fact rather than a declaration, while a constant's, an axiom's or a type's name is refused."""
from std.testing import TestSuite, assert_equal

from judgment_shell import LibErrorKind, Session


def test_premise_named_like_declarations() raises:
    var s = Session()
    var P = s.symbol("P", s.prop_type())
    _ = s.declare_type("T")
    _ = s.axiom("ax", P == P)
    var done = s.theorem("thm", P == P)
    done.rfl()
    _ = done.finish()
    var proof = s.theorem("uses")
    _ = proof.given("thm", P)
    for name in ["P", "ax", "T"]:
        var refused = String()
        try:
            _ = proof.given(String(name), P)
        except e:
            refused = String(e.kind, ": ", e.message)
        assert_equal(refused, "SHAPE: header name shadows a visible declaration", String("a premise named ", name))
    proof.goal(P == P)
    proof.rfl()
    _ = proof.finish()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
