"""The statements of judgment_mathlib in a session over the bank: the helper X8's ported tests use (support/judgment_mathlib_dag).

1. **A small library like the real one.** A version-6 article over the
   Isabelle profile, in the bridge's names: the type `Real.real`, the
   constants `Groups.zero_class.zero` and `Transcendental.pi`, and two
   roots of `Judgment_Mathlib.Judgment_Mathlib`, `scalar_x82_T1`
   (`0 = 0`) and `other_root` (`pi = pi`), each named by its source
   (ST9.9). It is published as a format-2.2 library.
2. **The Scalar roots.** `scalar_aliases` finds the one `scalar_x82_*`
   root by its library name; `open_judgment_mathlib_dag` imports it statement-only,
   as a trusted stand-in.
3. **Names.** `full_name` maps `NativeNames` keys to the session's names:
   the root's closure (`Real.real`, `Groups.zero_class.zero`) resolve,
   and `JudgmentMathlibDag.type` and `constant` build them; `Transcendental.pi`, outside the closure, and an unknown name do
   not. The profile's class `HOL.type` resolves and `class_` builds it.
4. **The real library.** With the library present, the 35 Scalar
   roots import from it and Scalar's names resolve; otherwise the step says
   it is skipped.
"""
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_false, assert_true

from judgment_store import Library
from scalar_tests.support.judgment_mathlib_dag import (
    JudgmentMathlibDag, judgment_mathlib_v6_path, open_judgment_mathlib_dag, root_name, scalar_aliases,
)

comptime R = "\"Isabelle.Isabelle2025-2.HOL.type.Real.real\"\n"
comptime ZERO = "\"Isabelle.Isabelle2025-2.HOL.constant.Groups.zero_class.zero\"\n"
comptime PI = "\"Isabelle.Isabelle2025-2.HOL.constant.Transcendental.pi\"\n"


def _source(name: String) -> String:
    return String("\"Isabelle\"\n\"Isabelle2025-2\"\n\"Judgment_Mathlib\"\n\"Judgment_Mathlib.Judgment_Mathlib\"\n\"",
                  name, "\"\nnil\ncons\ncons\ncons\ncons\ncons\nsource\n")


def article() -> String:
    """The small version-6 article: two roots over one type and two constants, each root an assumed statement."""
    return String(
        "6\nversion\n\"judgment.extended.6\"\npragma\n",
        R, "0\ndeclareTypeOp\nnil\nopType\n0\ndef\npop\n",  # 0: real
        "\"bool\"\ntypeOp\nnil\nopType\n1\ndef\npop\n",  # 1: bool
        "\"->\"\ntypeOp\n0\nref\n1\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n",  # 2: real -> bool
        "\"->\"\ntypeOp\n0\nref\n2\nref\nnil\ncons\ncons\nopType\n3\ndef\npop\n",  # 3: real -> real -> bool
        ZERO, "0\nref\ndeclareConst\n0\nref\nconstTerm\n4\ndef\npop\n",  # 4: zero
        PI, "0\nref\ndeclareConst\n0\nref\nconstTerm\n5\ndef\npop\n",  # 5: pi
        "\"=\"\nconst\n3\nref\nconstTerm\n6\ndef\npop\n",  # 6: (=) at real
        "6\nref\n4\nref\nappTerm\n4\nref\nappTerm\n7\ndef\npop\n",  # 7: zero = zero
        "6\nref\n5\nref\nappTerm\n5\nref\nappTerm\n8\ndef\npop\n",  # 8: pi = pi
        _source("Judgment_Mathlib.scalar_x82_T1"), "nil\n7\nref\naxiom\npop\n",
        _source("Judgment_Mathlib.other_root"), "nil\n8\nref\naxiom\npop\n",
    )


def small_library(dir: String) raises -> String:
    var path = String(dir, "/judgment_mathlib")
    var art = String(dir, "/judgment_mathlib.art")
    with open(art, "w") as out:
        out.write(article())
    _ = Library.create(path, "isabelle")
    var change = Library.open(path).change()
    change.add_article(art)
    _ = change.publish()
    return path


def scalar_roots(path: String) raises:
    var library = Library.open(path)
    var wanted = scalar_aliases(library)
    assert_equal(len(wanted), 1, "one scalar_x82_* root")
    assert_equal(wanted[0], root_name("scalar_x82_T1"), "named by its source")
    assert_equal(wanted[0], "judgment_mathlib.judgment_mathlib.scalar_x82_t1", "the normalized long name")
    assert_true(Bool(library.find(root_name("other_root"))), "the other root is in the library too")
    var m = open_judgment_mathlib_dag(path, wanted)
    assert_true(Bool(m.root(wanted[0]).imported()), "imported statement-only, as a stand-in")
    # Names: the closure and the profile resolve, by kind and theory-qualified name.
    assert_equal(m.full_name("type", "Real.real").value(), "Isabelle.Isabelle2025-2.HOL.type.Real.real")
    assert_equal(m.full_name("constant", "Groups.zero_class.zero").value(),
                 "Isabelle.Isabelle2025-2.HOL.constant.Groups.zero_class.zero")
    # The profile's class, adopted by the session, resolves by its name.
    assert_equal(m.full_name("class", "HOL.type").value(), "HOL.type", "the profile's class")
    _ = m.class_("HOL.type")
    _ = m.type("Real.real")
    _ = m.constant("Groups.zero_class.zero")
    # Outside the imported closure, and unknown: nothing.
    assert_false(Bool(m.full_name("constant", "Transcendental.pi")), "pi is only in the other root's closure")
    assert_false(Bool(m.full_name("type", "Complex.complex")), "an unknown type")
    var refused = False
    try:
        _ = m.constant("Transcendental.pi")
    except:
        refused = True
    assert_true(refused, "a constant outside the closure is refused")
    print("judgment_mathlib dag: the scalar root imported; its closure resolves by name, other names do not")


def real_library() raises:
    var path = judgment_mathlib_v6_path()
    if not path:
        print("judgment_mathlib dag: no library at JUDGMENT_MATHLIB or the default directory; the real library's import is skipped")
        return
    var library = Library.open(path.value())
    var wanted = scalar_aliases(library)
    assert_equal(len(wanted), 35, "the 35 scalar_x82_* roots")
    var m = open_judgment_mathlib_dag(path.value(), wanted)
    for kind_name in [("type", "Real.real"), ("type", "Nat.nat"), ("type", "Complex.complex"),
                      ("constant", "Groups.zero_class.zero"), ("constant", "Groups.plus_class.plus"),
                      ("constant", "Transcendental.exp"), ("class", "HOL.type")]:
        assert_true(Bool(m.full_name(kind_name[0], kind_name[1])), String(kind_name[0], " ", kind_name[1], " resolves"))
    print("judgment_mathlib dag: the 35 scalar roots imported from the library; Scalar's names resolve")


def main() raises:
    var dir = mkdtemp()
    scalar_roots(small_library(dir))
    real_library()
