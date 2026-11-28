"""scripts/store/name_collisions.py: Definition L-3b as the store normalizes, sources read through the dictionary,
overrides applied, and `--check` failing on what a table leaves unsettled.

The normalization examples are test_theorem_names.mojo's, so the pre-pass and
the store agree on them.
"""
import io
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts" / "store"))
import name_collisions as nc  # noqa: E402

HEADER = '6\nversion\n"judgment.extended.6"\npragma\n'


def source(session, full, prover="Isabelle"):
    names = [prover, "Isabelle2025-2", session, "T", full]
    return "".join(f'"{n}"\n' for n in names) + "nil\n" + "cons\n" * 5 + "source\n"


class NameCollisions(unittest.TestCase):
    def test_normalization(self):
        cases = {
            "HOL-Probability.Martingale.martingale_convergence": "hol_probability.martingale.martingale_convergence",
            "HOL.List.sum_list_append": "hol.list.sum_list_append",
            "HOL.Real.isCont_add": "hol.real.is_cont_add",
            "HOL-Library.XMLParser.parse": "hol_library.xml_parser.parse",
            "HOL.Groups.add_0'": "hol.groups.add_0_prime",
            "HOL.HOL.conjI(2)": "hol.hol.conj_i_2",
            "Pure.Pure.equal_elim": "pure.pure.equal_elim",
            "S.T.f''": "s.t.f_prime_prime",
            "S.T.log2Base": "s.t.log2_base",
            "S.T.a__b": "s.t.a_b",
            "S.T.HTTPServerError": "s.t.http_server_error",
            "S.T.f(12)": "s.t.f_12",
        }
        for long_name, expected in cases.items():
            self.assertEqual(nc.normalized_name(long_name), expected, long_name)
        for long_name in ["HOL.List.2nd", "HOL.List._hidden", "HOL.List.a+b", "HOL..x", "HOL.List.f(x)",
                          "Judgment.T.x", "HOL.List.αβ", "axiom-extensionality-1.9.eta"]:
            self.assertIsNone(nc.normalized_name(long_name), long_name)

    def test_sources_through_the_dictionary(self):
        # A source list stored with def and read back with ref, as a shared article writes it, and a term in between.
        article = (HEADER + source("HOL", "Nat.Suc_leD") + source("HOL", "Nat.Suc_le_D")
                   + '"Isabelle"\n"Isabelle2025-2"\n"HOL"\n"T"\n"Nat.nat.induct"\nnil\ncons\ncons\ncons\ncons\ncons\n'
                   + "0\ndef\nsource\n" + '"x"\n"bool"\ntypeOp\nnil\nopType\nvar\nvarTerm\npop\n'
                   + "0\nremove\npop\n" + source("HOL", "Nat.Nat.induct")
                   + source("eta-1.9", "eta", prover="OpenTheory"))
        found = [n[4] for n in nc.sources(io.StringIO(article))]
        self.assertEqual(found, ["Nat.Suc_leD", "Nat.Suc_le_D", "Nat.nat.induct", "Nat.Nat.induct", "eta"])
        with tempfile.TemporaryDirectory() as d:
            path = Path(d, "a.art")
            path.write_text(article)
            missing, collisions = nc.report([str(path)], {})
            self.assertEqual(missing, ["eta-1.9.eta"])
            self.assertEqual(collisions, {"hol.nat.nat.induct": ["HOL.Nat.Nat.induct", "HOL.Nat.nat.induct"],
                                          "hol.nat.suc_le_d": ["HOL.Nat.Suc_leD", "HOL.Nat.Suc_le_D"]})
            table = Path(d, "names.tsv")
            table.write_text("# overrides\nHOL.Nat.Nat.induct\thol.nat.nat_set.induct\neta-1.9.eta\teta.eta\n")
            self.assertEqual(nc.main(["--check", "--names", str(table), str(path)]), 1, "Suc_leD is unsettled")
            table.write_text(table.read_text() + "HOL.Nat.Suc_leD\thol.nat.suc_led\n")
            self.assertEqual(nc.main(["--check", "--names", str(table), str(path)]), 0)
            table.write_text("a\tB.c\n")
            with self.assertRaises(SystemExit):
                nc.overrides(str(table))

    def test_judgment_mathlib_table(self):
        table = nc.overrides(str(ROOT / "scripts/isabelle/isabelle_names.tsv"))
        self.assertEqual(len(set(table.values())), len(table), "one long name per library name")


if __name__ == "__main__":
    unittest.main()
