"""The 36 rows of NR1.3 built family by family over a session."""
from std.testing import assert_equal

from termbank import Budget
from judgment_nat import ClassicalInputs
from judgment_nat._dag_build import _DagBuild
from judgment_nat._dag_least import _least_rows
from judgment_nat._dag_graph import _graph_rows
from judgment_nat._dag_recursor import _recursor_rows
from judgment_nat._dag_nat import _type_rows
from judgment_nat._dag_rec import _rec_rows

from nat.support.dag_profile import dag_session, decl_count, declare_profile


def test_rows() raises:
    var budget = Budget(1000000000)
    var s = dag_session()
    declare_profile(s)
    var dinputs = ClassicalInputs("profile.epsilon", s.fact("profile.choice"), s.fact("profile.funext"),
                                  "profile.ind", s.fact("profile.infinity"), None)
    var nb = _DagBuild(s, dinputs)
    var first = decl_count(s)
    _least_rows(s, nb, budget)
    assert_equal(len(nb.rows), 5, "least rows")
    _graph_rows(s, nb, budget)
    assert_equal(len(nb.rows), 11, "graph rows")
    _recursor_rows(s, nb, budget)
    assert_equal(len(nb.rows), 15, "recursor rows")
    _type_rows(s, nb, budget)
    assert_equal(len(nb.rows), 29, "type & Peano rows")
    _rec_rows(s, nb, budget)
    assert_equal(len(nb.rows), 36, "all 36 rows")
    assert_equal(decl_count(s) - first, 36, "one declaration per row")


def run() raises:
    """Run the test's checks."""
    test_rows()
    print("dag rows: ok")


def main() raises:
    run()
