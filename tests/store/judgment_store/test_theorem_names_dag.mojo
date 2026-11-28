"""Theorem names in convert_dag (ST6.5 version 6, ST9.9): a source names its thm's or axiom's statement.

- A `source` before `thm` gives the theorem's statement a section-4 alias:
  the normalized long name (session, `.`, full name), in format 2.2, which
  does not record the source;
- a statement-tier article's `source … axiom` and a `thm` of the same
  statement name it once;
- the override table (`--names`) gives a long name that has no normalized
  name its library name; without it the article is refused (`LIBRARY`);
- two sources whose names are equal but whose statements differ are
  refused (`CONFLICT`), naming both;
- a source while another is pending, and one pending at the article's end,
  are refused (`FORMAT`);
- a later version keeps its base's aliases;
- a polymorphic definition's equation, named through `source … axiom`,
  gets its type-variable names from the definition;
- a whole load refuses an alias whose type-variable names do not fit its
  statement (`FORMAT`); a statement-only import trusts them.
"""
from std.os import makedirs
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_store._convert_dag import _convert_outcome
from judgment_store._library_dir import _current
from judgment_store._manifest import _Manifest, _decode_manifest, _encode_manifest
from judgment_store._library_dir import _current_bytes
from judgment_store._library_files import _file_hash
from judgment_store._st9_bank import _St9Core
from judgment_store._st9_import import _st9_import_all
from judgment_store._st9_library import _st9_load_into
from std.memory import ArcPointer
from termbank.dag import DECL_DEFINITION, DagBank, DagWriter, DeclId
from judgment_store._construction_types import Constructor
from judgment_core import ScratchLimits


struct Fresh(Movable):
    var bank: DagBank
    var w: ArcPointer[DagWriter]
    var core: _St9Core

    def __init__(out self) raises:
        self.bank = DagBank()
        self.w = ArcPointer(self.bank.writer())
        self.core = _St9Core(self.bank, self.w[])


comptime PRELUDE = String(
    # 0 bool, 1 bool -> bool, 2 bool -> bool -> bool, 3 p : bool, 4 the term p, 5 p = p, 6 (p = p) = (p = p)
    "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n1\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n",
    "\"p\"\n0\nref\nvar\n3\ndef\npop\n3\nref\nvarTerm\n4\ndef\npop\n",
    "\"=\"\nconst\n2\nref\nconstTerm\n4\nref\nappTerm\n4\nref\nappTerm\n5\ndef\npop\n",
    "\"=\"\nconst\n2\nref\nconstTerm\n5\nref\nappTerm\n5\nref\nappTerm\n6\ndef\npop\n",
)

comptime REFL_P = "4\nref\nrefl\nnil\n5\nref\nthm\n"
"""|- p = p."""

comptime REFL_PP = "5\nref\nrefl\nnil\n6\nref\nthm\n"
"""|- (p = p) = (p = p)."""

comptime AXIOM_P = "nil\n5\nref\naxiom\npop\n"
"""Assumes p = p, as a statement tier does."""

comptime IDENTITY = String(
    # 20 'a, 21 ->, 22 a -> a, 23 bool, 24 (a -> a) -> bool, 25 (a -> a) -> (a -> a) -> bool, 26 x : a, 27 λx. x,
    # 28 its defining theorem, 29 the constant I, 30 I at a -> a, 31 I = λx. x
    "\"a\"\nvarType\n20\ndef\npop\n\"->\"\ntypeOp\n21\ndef\npop\n",
    "21\nref\n20\nref\n20\nref\nnil\ncons\ncons\nopType\n22\ndef\npop\n",
    "\"bool\"\ntypeOp\nnil\nopType\n23\ndef\npop\n",
    "21\nref\n22\nref\n23\nref\nnil\ncons\ncons\nopType\n24\ndef\npop\n",
    "21\nref\n22\nref\n24\nref\nnil\ncons\ncons\nopType\n25\ndef\npop\n",
    "\"x\"\n20\nref\nvar\n26\ndef\npop\n26\nref\n26\nref\nvarTerm\nabsTerm\n27\ndef\npop\n",
    "\"I\"\n27\nref\ndefineConst\n28\ndef\npop\n29\ndef\npop\n",
    "29\nref\n22\nref\nconstTerm\n30\ndef\npop\n",
    "\"=\"\nconst\n25\nref\nconstTerm\n30\nref\nappTerm\n27\nref\nappTerm\n31\ndef\npop\n",
)
"""Defines I = λx:'a. x, a polymorphic definition."""


def header() -> String:
    return String("6\nversion\n\"judgment.extended.6\"\npragma\n")


def source(session: String, full: String) -> String:
    return String("\"Isabelle\"\n\"Isabelle2025-2\"\n\"", session, "\"\n\"T\"\n\"", full, "\"\nnil\ncons\ncons\ncons\ncons\ncons\nsource\n")


def convert(dir: String, label: String, text: String, var extra: List[String] = List[String](),
            base: String = String()) raises -> Tuple[Int, String, String]:
    """Convert one article; the exit code, the refusal and the library's directory."""
    var at = String(dir, "/", label)
    makedirs(at)
    var path = String(at, "/a.art")
    with open(path, "w") as f:
        f.write(text)
    var out = base if base.byte_length() > 0 else String(at, "/lib")
    var args: List[String] = ["convert_dag", "--out", out, "--name", "names", "--progress", "1000"]
    if base.byte_length() > 0:
        args.append("--base")
        args.append(base)
    for e in extra:
        args.append(e)
    args.append(path)
    var r = _convert_outcome(args)
    return (r[0], r[1], out)


def manifest(lib: String) raises -> _Manifest:
    var b = Budget(UInt64.MAX)
    var current = _current(lib).value()
    var data: List[UInt8]
    with open(String(lib, "/manifests/", current, ".jlm"), "r") as f:
        data = f.read_bytes()
    return _decode_manifest(data, b)


def refused(dir: String, label: String, text: String, kind: String, var extra: List[String] = List[String]()) raises:
    var r = convert(dir, label, text, extra^)
    assert_equal(r[0], 1, String(label, ": refused"))
    assert_true(kind in r[1], String(label, ": ", kind, " expected, got ", r[1]))


def run() raises:
    """Run the test's checks."""
    var dir = mkdtemp()
    # A source before thm names the theorem's statement.
    var named = convert(dir, "thm", String(header(), PRELUDE, source("HOL", "HOL.refl_p"), REFL_P))
    assert_equal(named[0], 0, String("a named theorem: ", named[1]))
    var m = manifest(named[2])
    assert_equal(len(m.names), 1, "one alias")
    assert_equal(m.names[0].name, "hol.hol.refl_p", "the normalized long name")
    var provider = m.statements[m.names[0].statement].provider.identity
    var proven = False
    for d in m.decls:
        proven = proven or (d.identity == provider and d.kind == 4)
    assert_true(proven, "the alias names the theorem's statement")
    # A source changes no row: the same article without its source writes byte-identical partitions.
    var plain = convert(dir, "plain", String(header(), PRELUDE, REFL_P))
    assert_equal(plain[0], 0, String("the article without a source: ", plain[1]))
    var mq = manifest(plain[2])
    assert_equal(len(mq.names), 0, "no source, no alias")
    assert_equal(len(mq.partitions), len(m.partitions))
    for i in range(len(m.partitions)):
        assert_true(m.partitions[i].file == mq.partitions[i].file, String("partition ", i, " is byte-identical"))
    # A statement tier: source … axiom, then a thm of the same statement, names it once.
    var tier = convert(dir, "tier", String(header(), PRELUDE, source("HOL", "HOL.refl_p"), AXIOM_P, REFL_P))
    assert_equal(tier[0], 0, String("a statement tier: ", tier[1]))
    var mt = manifest(tier[2])
    assert_equal(len(mt.names), 1, "named once, through the axiom")
    assert_equal(mt.names[0].name, "hol.hol.refl_p")
    # Two theorems with their own names; the same name for one statement twice collapses.
    var two = convert(dir, "two", String(header(), PRELUDE, source("HOL", "HOL.refl_p"), REFL_P,
                                         source("HOL", "HOL.refl_pp"), REFL_PP, source("HOL", "HOL.refl_p"), REFL_P))
    assert_equal(two[0], 0, String("two named theorems: ", two[1]))
    var m2 = manifest(two[2])
    assert_equal(len(m2.names), 2, "two aliases")
    assert_equal(m2.names[0].name, "hol.hol.refl_p", "in byte order")
    assert_equal(m2.names[1].name, "hol.hol.refl_pp")
    assert_true(m2.names[0].statement != m2.names[1].statement, "of two statements")
    # The override table.
    refused(dir, "unnamed", String(header(), PRELUDE, source("HOL", "HOL.2nd"), REFL_P), "LIBRARY")
    var table = String(dir, "/names.tsv")
    with open(table, "w") as f:
        f.write("# overrides\nHOL.HOL.2nd\thol.hol.second\nHOL.HOL.refl_pp\thol.hol.refl_p\n")
    var over = convert(dir, "override", String(header(), PRELUDE, source("HOL", "HOL.2nd"), REFL_P), ["--names", table])
    assert_equal(over[0], 0, String("an override: ", over[1]))
    assert_equal(manifest(over[2]).names[0].name, "hol.hol.second")
    # A collision: the table maps refl_pp onto refl_p's name, for another statement.
    refused(dir, "collision", String(header(), PRELUDE, source("HOL", "HOL.refl_p"), REFL_P,
                                     source("HOL", "HOL.refl_pp"), REFL_PP), "CONFLICT", ["--names", table])
    # Extended articles must declare unknown names explicitly.
    refused(dir, "missing_type", String(header(), "\"missing.type\"\ntypeOp\n"), "MISSING_DEPENDENCY")
    refused(dir, "missing_constant", String(header(), "\"missing.const\"\nconst\n"), "MISSING_DEPENDENCY")
    # Stale and pending sources.
    refused(dir, "twice", String(header(), PRELUDE, source("HOL", "HOL.a"), source("HOL", "HOL.b"), REFL_P), "FORMAT")
    refused(dir, "pending", String(header(), PRELUDE, REFL_P, source("HOL", "HOL.a")), "FORMAT")
    # A later version keeps its base's aliases and adds its own.
    var later = convert(dir, "later", String(header(), PRELUDE, source("HOL", "HOL.refl_pp"), REFL_PP), base=named[2])
    assert_equal(later[0], 0, String("a later version: ", later[1]))
    var ml = manifest(named[2])
    assert_equal(len(ml.names), 2, "the base's alias and the new one")
    assert_equal(ml.names[0].name, "hol.hol.refl_p")
    assert_equal(ml.names[1].name, "hol.hol.refl_pp")
    # A polymorphic definition's equation, named through source … axiom: its type variable keeps the article's name.
    var poly = convert(dir, "poly", String(header(), IDENTITY, source("HOL", "HOL.I_def"), "nil\n31\nref\naxiom\npop\n"))
    assert_equal(poly[0], 0, String("a named definition: ", poly[1]))
    var mp = manifest(poly[2])
    assert_equal(len(mp.names), 1, "the definition's equation is named")
    assert_equal(mp.names[0].name, "hol.hol.i_def")
    assert_equal(len(mp.names[0].type_variables), 1, "one type variable")
    assert_equal(mp.names[0].type_variables[0], "a", "the definition's own name")
    var b = Budget(UInt64.MAX)
    var whole = Fresh()
    var loaded = _st9_load_into(poly[2], whole.bank, whole.w, whole.core, 2, b)
    # The names are a read: an engine that has not adopted the definition writes no row and gains no provider.
    var definition = UInt32(0)
    var found = False
    for d in loaded.decls:
        if whole.w[].view().decl_kind(DeclId(d)) == DECL_DEFINITION:
            definition = d
            found = True
    assert_true(found, "the library declares the definition")
    var engine = Constructor(whole.w, ScratchLimits(1 << 16, 1 << 28), b)
    var sequence = whole.w[].sequence()
    var providers = len(engine.providers.d)
    var variables = engine.statement_type_variables(definition, b)
    assert_equal(len(variables), 1, "the definition's statement has one type variable")
    assert_true(whole.w[].sequence() == sequence, "no row is written")
    assert_equal(len(engine.providers.d), providers, "no provider is registered")
    assert_true(Int(definition) not in engine.sequents, "no sequent is recorded")
    # Tampered: no name for its type variable. A whole load refuses it; a statement import trusts it.
    var tampered = mp.copy()
    tampered.names[0].type_variables = List[String]()
    var bytes = _encode_manifest(tampered, b)
    var hash = _file_hash(bytes)
    with open(String(poly[2], "/manifests/", hash, ".jlm"), "w") as f:
        f.write_bytes(Span(bytes))
    with open(String(poly[2], "/CURRENT"), "w") as f:
        f.write_bytes(Span(_current_bytes(hash)))
    var refused_load = False
    try:
        var l = Fresh()
        _ = _st9_load_into(poly[2], l.bank, l.w, l.core, 2, b)
    except e:
        var text = String(e)
        refused_load = "FORMAT" in text and "hol.hol.i_def" in text
        assert_true(refused_load, String("a tampered alias: ", text))
    assert_true(refused_load, "a whole load refuses type-variable names that do not fit")
    var t = Fresh()
    var imported = _st9_import_all(poly[2], None, t.bank, t.w, t.core, b)
    assert_true(imported.current == hash, "a statement import trusts the names")


def main() raises:
    run()
    print("theorem names (convert_dag): named theorems and axioms, overrides, collisions, sources, versions,",
          "a polymorphic definition and the load check passed")
