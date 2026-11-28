"""A small proof-DAG library like judgment_mathlib's version-6 conversion, for the judgment_mathlib test support's tests.

The article `dag_judgment_mathlib.art` is in the bridge's names: the type `Real.real`, the constants
`Groups.zero_class.zero` and `Transcendental.pi`, the type `Product_Type.prod` of two arguments and the polymorphic
constant `Product_Type.Pair`, and three roots of `Judgment_Mathlib.Judgment_Mathlib`: `scalar_x82_T1` (`0 = 0`),
`other_root` (`pi = pi`) and `scalar_x82_T2` (`Pair 0 0 = Pair 0 0`), each an assumed statement named by its source
(ST9.9). The
library `dag_judgment_mathlib/` is the article converted over the Isabelle profile by the Store's own path, as `convert_dag
--base` does: `Library.create(path, "isabelle")`, `change().add_article`, `publish()`. No format is changed.

Regenerate both (from the repository root, after `pixi run build-store`; the library directory must not exist):

    rm -rf tests/judgment_mathlib/fixtures/dag_judgment_mathlib
    mojo run -I build -I tests tests/judgment_mathlib/fixtures/dag_judgment_mathlib.mojo

and set `FIXTURE_VERSION` to the version it prints. `test_dag_judgment_mathlib` rebuilds the library in a scratch directory
and checks that it gets the same version, so a stale fixture fails.
"""
from judgment_store import Identity, Library

comptime FIXTURE_DIR = "tests/judgment_mathlib/fixtures"
comptime FIXTURE_ARTICLE = "tests/judgment_mathlib/fixtures/dag_judgment_mathlib.art"
comptime FIXTURE_LIBRARY = "tests/judgment_mathlib/fixtures/dag_judgment_mathlib"
comptime FIXTURE_VERSION = "97b3537f88f74274d6b73b321c19ad7dd5ffa04ec4ff57c9ac2376efbc83eebc"
"""The committed library's `CURRENT` version."""

comptime R = "\"Isabelle.Isabelle2025-2.HOL.type.Real.real\"\n"
comptime ZERO = "\"Isabelle.Isabelle2025-2.HOL.constant.Groups.zero_class.zero\"\n"
comptime PI = "\"Isabelle.Isabelle2025-2.HOL.constant.Transcendental.pi\"\n"
comptime PROD = "\"Isabelle.Isabelle2025-2.HOL.type.Product_Type.prod\"\n"
comptime PAIR = "\"Isabelle.Isabelle2025-2.HOL.constant.Product_Type.Pair\"\n"


def _source(name: String) -> String:
    return String("\"Isabelle\"\n\"Isabelle2025-2\"\n\"Judgment_Mathlib\"\n\"Judgment_Mathlib.Judgment_Mathlib\"\n\"",
                  name, "\"\nnil\ncons\ncons\ncons\ncons\ncons\nsource\n")


def article() -> String:
    """The version-6 article: three roots over two types and three constants, each root an assumed statement."""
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
        PROD, "2\ndeclareTypeOp\n9\ndef\npop\n",  # 9: prod, of two arguments
        "\"a\"\nvarType\n10\ndef\npop\n",  # 10: 'a
        "\"b\"\nvarType\n11\ndef\npop\n",  # 11: 'b
        "9\nref\n10\nref\n11\nref\nnil\ncons\ncons\nopType\n12\ndef\npop\n",  # 12: ('a, 'b) prod
        "\"->\"\ntypeOp\n11\nref\n12\nref\nnil\ncons\ncons\nopType\n13\ndef\npop\n",  # 13: 'b -> ('a, 'b) prod
        "\"->\"\ntypeOp\n10\nref\n13\nref\nnil\ncons\ncons\nopType\n14\ndef\npop\n",  # 14: 'a -> 'b -> ('a, 'b) prod
        PAIR, "14\nref\ndeclareConst\n15\ndef\npop\n",  # 15: Pair, polymorphic
        "9\nref\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n16\ndef\npop\n",  # 16: (real, real) prod
        "\"->\"\ntypeOp\n0\nref\n16\nref\nnil\ncons\ncons\nopType\n17\ndef\npop\n",  # 17: real -> (real, real) prod
        "\"->\"\ntypeOp\n0\nref\n17\nref\nnil\ncons\ncons\nopType\n18\ndef\npop\n",  # 18: real -> real -> ...
        "15\nref\n18\nref\nconstTerm\n19\ndef\npop\n",  # 19: Pair at real, real
        "19\nref\n4\nref\nappTerm\n4\nref\nappTerm\n20\ndef\npop\n",  # 20: Pair zero zero
        "\"->\"\ntypeOp\n16\nref\n1\nref\nnil\ncons\ncons\nopType\n21\ndef\npop\n",  # 21: prod -> bool
        "\"->\"\ntypeOp\n16\nref\n21\nref\nnil\ncons\ncons\nopType\n22\ndef\npop\n",  # 22: prod -> prod -> bool
        "\"=\"\nconst\n22\nref\nconstTerm\n23\ndef\npop\n",  # 23: (=) at (real, real) prod
        "23\nref\n20\nref\nappTerm\n20\nref\nappTerm\n24\ndef\npop\n",  # 24: Pair zero zero = Pair zero zero
        _source("Judgment_Mathlib.scalar_x82_T1"), "nil\n7\nref\naxiom\npop\n",
        _source("Judgment_Mathlib.other_root"), "nil\n8\nref\naxiom\npop\n",
        _source("Judgment_Mathlib.scalar_x82_T2"), "nil\n24\nref\naxiom\npop\n",
    )


def build(article_path: String, library_path: String) raises -> Identity:
    """Write the article to `article_path` and convert it into a new library at `library_path`; its version."""
    with open(article_path, "w") as out:
        out.write(article())
    _ = Library.create(library_path, "isabelle")
    var change = Library.open(library_path).change()
    change.add_article(article_path)
    return change.publish()


def main() raises:
    var version = build(FIXTURE_ARTICLE, FIXTURE_LIBRARY)
    print("dag_judgment_mathlib fixture published at", FIXTURE_LIBRARY, "version", version)
