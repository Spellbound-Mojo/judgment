"""Theorem names (Definitions L-3a and L-3b, ST9.9): long names, normalization and the override table.

The library theory's examples normalize as its table says; components that
have no normalized form (a leading digit, another character, an empty one)
and the reserved first component `judgment` are refused; the override table
parses, refuses a long name listed twice, a line without one tab and a
name that is not a library name, and takes precedence over normalization.
"""
from std.testing import assert_equal, assert_false, assert_true
from judgment_store.errors import StoreErrorKind
from judgment_store._theorem_names import _NameOverrides, _is_library_name, _long_name, _normalized_name


def source(session: String, full: String) -> List[String]:
    return ["Isabelle", "Isabelle2025-2", session, "T", full]


def normalized(session: String, full: String) raises -> String:
    var n = _normalized_name(_long_name(source(session, full)))
    assert_true(Bool(n), String(session, " ", full, " normalizes"))
    return n.value()


def none(long: String) raises:
    assert_false(Bool(_normalized_name(long)), String(long, " has no normalized name"))


def refused_table(text: String, what: String) raises:
    var caught = False
    try:
        _ = _NameOverrides.parse(text)
    except e:
        caught = True
        assert_equal(e.kind, StoreErrorKind.FORMAT, String(what, ": ", e))
    assert_true(caught, String("accepted: ", what))


def run() raises:
    """Run the test's checks."""
    # The library theory's examples: the session is always prepended.
    assert_equal(normalized("HOL-Probability", "Martingale.martingale_convergence"),
                 "hol_probability.martingale.martingale_convergence")
    assert_equal(normalized("HOL", "List.sum_list_append"), "hol.list.sum_list_append")
    assert_equal(normalized("HOL", "Real.isCont_add"), "hol.real.is_cont_add")
    assert_equal(normalized("HOL-Library", "XMLParser.parse"), "hol_library.xml_parser.parse")
    assert_equal(normalized("HOL", "Groups.add_0'"), "hol.groups.add_0_prime")
    assert_equal(normalized("HOL", "HOL.conjI(2)"), "hol.hol.conj_i_2")
    assert_equal(normalized("Pure", "Pure.equal_elim"), "pure.pure.equal_elim")
    # Each rule on its own.
    assert_equal(normalized("S", "T.f''"), "s.t.f_prime_prime")
    assert_equal(normalized("S", "T.log2Base"), "s.t.log2_base")
    assert_equal(normalized("S", "T.a__b"), "s.t.a_b")
    assert_equal(normalized("S", "T.HTTPServerError"), "s.t.http_server_error")
    assert_equal(normalized("S", "T.f(12)"), "s.t.f_12")
    # No normalized name.
    none("HOL.List.2nd")
    none("HOL.List._hidden")
    none("HOL.List.a+b")
    none("HOL..x")
    none("HOL.List.f(x)")
    none("Judgment.T.x")
    none("HOL.List.αβ")
    # Library names (Definition L-3a).
    assert_true(_is_library_name("hol.list.sum_list_append"))
    assert_true(_is_library_name("x"))
    assert_false(_is_library_name("judgment.stmt.ab"))
    assert_false(_is_library_name("Hol.list"))
    assert_false(_is_library_name("hol..list"))
    assert_false(_is_library_name(""))
    # The override table.
    var table = _NameOverrides.parse("# overrides\n\nHOL.List.2nd\thol.list.second\nHOL.List.sum_list_append\thol.list.sum_append\n")
    assert_equal(table.name_of(source("HOL", "List.2nd")), "hol.list.second", "an override")
    assert_equal(table.name_of(source("HOL", "List.sum_list_append")), "hol.list.sum_append", "an override wins")
    assert_equal(table.name_of(source("HOL", "List.map_append")), "hol.list.map_append", "normalized otherwise")
    var missing = False
    try:
        _ = table.name_of(source("HOL", "List.3rd"))
    except e:
        missing = e.kind == StoreErrorKind.LIBRARY and "HOL.List.3rd" in e.message
    assert_true(missing, "no normalized name and no override is refused, naming the long name")
    refused_table("a\tb\na\tc\n", "a long name listed twice")
    refused_table("a b\n", "a line without a tab")
    refused_table("a\tB.c\n", "an override that is not a library name")
    refused_table("a\tjudgment.x\n", "an override in the reserved namespace")


def main() raises:
    run()
    print("theorem names: normalization, library names and the override table passed")
