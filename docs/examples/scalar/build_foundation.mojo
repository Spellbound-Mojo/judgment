"""Build the basic Scalar profile and give a session symbol its default finiteness assumption."""
from scalar import ProfileLevel, build_scalar, default_context, session
from std.testing import assert_equal, assert_false
from termbank import Budget


def main() raises:
    var budget = Budget(10_000_000)
    var profile = build_scalar(budget, ProfileLevel.FOUNDATION)
    assert_false(profile.has_literal_kind())
    var s = session(profile, ["x"], work=1_000_000)
    _ = default_context(s)
    assert_equal(len(profile.definitions()), 8)
    assert_equal(len(profile.theorems()), 8)
    print("Foundation: 8 definitions, 8 proofs, 1 finite session symbol")
