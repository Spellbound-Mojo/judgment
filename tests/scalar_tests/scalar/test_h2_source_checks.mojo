"""Source-stage audits on a small checked classical fixture, without a production-library load."""
from std.testing import assert_equal, assert_true, TestSuite
from judgment_shell import LibErrorKind, Session
from scalar import build_classical
from scalar._dag_x2 import _acu_law_names
from scalar_tests.support.h2_full_stages import (
    h2_profile_facts, h2_register_acu, h2_source_acu_laws, h2_source_rational_laws,
)
from scalar_tests.support.h2_source_checks import (
    check_powers_refusals, check_source_inventory, check_source_retained, check_source_unit,
    expected_source_names, source_prefix,
)
from termbank import Budget


def test_source_stage_audits_and_session_isolation() raises:
    var budget = Budget(UInt64.MAX)
    var base = build_classical(budget)
    var source = Session.open(base, work=UInt64.MAX)
    var names = expected_source_names()
    check_source_inventory(names)
    var profile = h2_source_acu_laws(source, budget)
    check_source_unit(source, profile)
    var first = source_prefix(source, profile, names, 14)
    var laws = h2_profile_facts(source, profile, _acu_law_names(), budget)
    _ = h2_register_acu(source, source.import_symbol(profile.name("plus")),
                        source.import_symbol(profile.name("zero")), source.import_symbol(profile.name("times")),
                        source.import_symbol(profile.name("one")), laws, budget)
    profile = h2_source_rational_laws(source, profile^)
    check_source_retained(source, profile, names, first)
    var fifty = source_prefix(source, profile, names, 50)
    check_powers_refusals(source, profile, names, fifty)
    assert_equal(len(fifty), 50)
    var other = Session.open(base, work=UInt64.MAX)
    var absent = False
    try:
        _ = other.fact("scalar.G1")
    except error:
        absent = error.kind == LibErrorKind.NO_MATCH
    assert_true(absent, "a source case cannot add declarations to another session over the shared base")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
