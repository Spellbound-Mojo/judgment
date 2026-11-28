"""`judgment_nat` profile groundwork and internal step helpers over a session."""
from std.testing import assert_equal, assert_true

from judgment_shell import arrow
from judgment_nat._dag_syntax import _Fresh, _discharge, _generalize, _inst, _mp

from nat.support.dag_profile import dag_session, decl_count, declare_profile


def test_profiles() raises:
    for choice in [True, False]:
        for infinity in range(4):
            var s = dag_session()
            var before = decl_count(s)
            declare_profile(s, choice, infinity, True, False)
            var expected = 2 + (1 if choice else 0) + 1 + 1 + (1 if infinity != 3 else 0)
            assert_equal(decl_count(s) - before, expected)
    var s1 = dag_session()
    var b1 = decl_count(s1)
    declare_profile(s1, True, 0, False, False)
    assert_equal(decl_count(s1) - b1, 5)
    var s2 = dag_session()
    var b2 = decl_count(s2)
    declare_profile(s2, True, 0, True, True)
    assert_equal(decl_count(s2) - b2, 6)


def test_helpers() raises:
    var s = dag_session()
    declare_profile(s)
    var fresh = _Fresh("test")
    var na = s.type_var("profile.a")
    var np = fresh.fix(s, s.base(), arrow(na, s.prop_type()), "P")
    var nx = fresh.fix(s, np[0], na, "x")
    var nh = s.assume(nx[0], np[1](nx[1]))
    var nq = _mp(s, _inst(s, s.use(nh, s.fact("profile.choice"), [], [na]), [np[1], nx[1]]), [s.hypothesis(nh, nh)])
    nq = _discharge(s, nq, nh)
    nq = _generalize(s, nq, nx[0])
    nq = _generalize(s, nq, np[0])
    assert_true(nq.statement().same_as(s.fact("profile.choice").statement()), "it is profile.choice again")


def test_fresh_names() raises:
    # D10: a `_Fresh` keeps its own locals apart over one frame (its H(F)), two objects of one prefix share a fixed
    # local and its frame, and holes (`var_`) are new locals through the engine's cache, kit after kit.
    var s = dag_session()
    declare_profile(s)
    var na = s.type_var("profile.a")
    var one = _Fresh("kit")
    var x = one.fix(s, s.base(), na, "x")
    var y = one.fix(s, s.base(), na, "x")
    assert_true(x[1].node() != y[1].node(), "one object's two fixes over one frame")
    var other = _Fresh("kit")
    var z = other.fix(s, s.base(), na, "x")
    assert_equal(z[1].node(), x[1].node(), "another object's first fix shares the first")
    assert_equal(z[0].context(), x[0].context(), "and its frame")
    assert_true(z[1].format() != x[1].format(), "under its own label")
    var kit = _Fresh("kit")
    var another = _Fresh("kit")
    var hole = kit.var_(s, na, "h")
    var again = another.var_(s, na, "h")
    assert_true(hole.node() != again.node(), "two kits' holes are distinct")


def run() raises:
    """Run the test's checks."""
    test_profiles()
    test_helpers()
    test_fresh_names()
    print("dag profile: ok")


def main() raises:
    run()
