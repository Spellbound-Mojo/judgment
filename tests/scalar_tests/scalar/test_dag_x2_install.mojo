"""Full X2 installation over a proof-DAG `Session`: theorems, ACU, domains, literal laws, rational kind."""
from std.testing import assert_equal, assert_true

from apn_mojo import Rational
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_DEFINITION, DECL_LITERAL_KIND, DECL_PROVEN, NONE, T_DECL, DeclId as DagDecl
from judgment_core import LiteralValue
from judgment_shell import Session
from judgment_shell._ws_state import _pool_string
from scalar._dag_classical import _dag_build_classical
from scalar._dag_domains import _domain_definition_names, _domain_names
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _acu_law_names, _dag_build_x2, _literal_law_names, _x2_theorem_names


def _decl_count(d: Session) raises -> Int:
    var v = d._state[].ws[][].view()
    return Int(v.counts_at(v.top())[T_DECL])


def test_x2_install() raises:
    var d = Session(work=1_000_000_000)
    var x1 = _dag_build_x1(d, _dag_build_classical(d))
    var skip = len(x1.order)
    var first = _decl_count(d)
    var profile = _dag_build_x2(d, x1^)
    var added = _decl_count(d) - first

    var expected_roles = List[String]()
    for n in _x2_theorem_names():
        expected_roles.append(String("scalar.", n))
    for n in _acu_law_names():
        expected_roles.append(String("scalar.", n))
    for n in _domain_definition_names():
        expected_roles.append(String("scalar.", n))
    for n in _domain_names():
        expected_roles.append(String("scalar.", n))
    for n in _literal_law_names():
        expected_roles.append(String("scalar.", n))

    # 8 theorems + 6 ACU laws + 2 ACU ops + 6 domain defs + 12 domain theorems + 24 literal laws + 1 literal kind = 59
    assert_equal(len(expected_roles), 56)
    assert_equal(added, 59, "56 named roles + 2 ACU operators + 1 rational literal kind")
    assert_equal(len(profile.order) - skip, 56, "56 X2 roles recorded")

    var v = d._state[].ws[][].view()
    var role = 0
    var acu_seen = 0
    var kind_seen = 0
    var defs_seen = 0
    var proven_seen = 0
    for i in range(added):
        var row = v.decl(DagDecl(UInt32(first + i)))
        if row.kind == DECL_ACU_OPERATOR:
            acu_seen += 1
            continue
        if row.kind == DECL_LITERAL_KIND:
            assert_equal(_pool_string(v, row.name), "scalar.rationals")
            kind_seen += 1
            continue
        assert_true(row.name.index != NONE)
        var name = _pool_string(v, row.name)
        assert_equal(name, expected_roles[role], String("X2 role ", role))
        assert_equal(profile.order[skip + role], name)
        if row.kind == DECL_DEFINITION:
            defs_seen += 1
        else:
            assert_equal(row.kind, DECL_PROVEN)
            proven_seen += 1
        role += 1
    assert_equal(role, len(expected_roles), "every X2 role checked")
    assert_equal(acu_seen, 2, "both ACU operators declared")
    assert_equal(kind_seen, 1, "rational literal kind declared")
    assert_equal(defs_seen, 6, "six domain definitions")
    assert_equal(proven_seen, 50, "50 proven theorems (8 + 6 + 12 + 24)")

    # Verify ACU and rational literal folding work on the installed session.
    var kind = d.literal_kind_named("scalar.rationals")
    var half = d.literal(kind, LiteralValue(Rational(1, 2)))
    var third = d.literal(kind, LiteralValue(Rational(1, 3)))
    var five_sixths = d.literal(kind, LiteralValue(Rational(5, 6)))
    var plus = d.import_symbol("scalar.plus")
    assert_equal(plus(half, third).node(), five_sixths.node())
    assert_equal(plus(third, half).node(), five_sixths.node())


def main() raises:
    test_x2_install()
    print("dag x2 install: ok")
