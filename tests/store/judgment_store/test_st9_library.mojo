"""A proof-DAG library: convert-dag writes it, `_st9_load_library` loads and rechecks it (ST7, ST8.1, ST9).

bool-def, and separately a small core article, run through the conversion
driver into a library directory each: one partition and its version-4
manifest (format 2.2). The loader reads `CURRENT`, the manifest and the partition,
loads it into a fresh bank, checks every row in parallel and recomputes
sections 2, 3, 6, 7, 9 and 10 and the manifest's records. bool-def's ten
theorems restate its definitions, so they are left out (Rule L1); the core
article's five theorems state four statements, so one is left out too.
A partition with one byte changed is refused. Over a stub profile (one axiom
in its own closed segment after the core) the library lists the profile and its
provider, loads over the same profile and is refused over none.

bool-def then bool-int over the classical profile is written and loaded
back over it: its theories extend the profile's. A type definition's two
facts, a specification's fact and an instance definition's equation (built
through the engine, the type and instance definitions) are definitional providers at their parts.
A theorem over the Isabelle profile that cites a profile `Proven` loads
over the rebuilt profile with no row refused. bool-def then bool-int in
small sub-partitions is the same library at 1, 2 and 4 workers, loads whole,
and loads as the prefix one late export needs. Two versions of one library
load by their manifest hashes; a stale base and a version outside the
chain are refused, and collection keeps `CURRENT` and k ancestors.
Publication of a sub-partitioned version that fails or crashes at any
site leaves a complete, loadable version current; bool-int appended to
a bool-def library as its next version keeps the base partition and
states what one run of both states; an engine resumed after another's
declarations and adopting them resolves their restated axiom,
Definition equation and type definition facts, names a new axiom after
theirs, and takes `definitionThm` of their constant; a sub-partition loaded
without the one before it is refused. At every sub-partition size from 8
bytes up, a `LOCAL` row and its fix frame lie in one sub-partition.

bool-def followed by bool-int is one library: the construction engine
declares no restatement and resolves bool-int's assumptions to bool-def's
providers (Rule L1).
"""
from std.os import listdir
from std.os.path import exists
from std.sys import get_defined_string
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_store._convert_dag import _convert_main
from judgment_store._st9_library import _st9_load_library
from judgment_shell import DependencyClass
from judgment_store import StoreError
from judgment_store.sources import Source
from judgment_store._library_dir import _Faults, _collect, _current, _publish, _publish_faults, _unlock
from judgment_store._st9_codec import _st9_decode, _st9_decode_after, _st9_decode_exports, _st9_decode_exports_after
from judgment_store._st9_loader import _st9_load
from judgment_store._library_files import _file_hash, _list_directory, _now, _open_root, _set_mtime_at
from judgment_store._st9_library import _St9Written
from std.ffi import c_int, external_call
from judgment_store._manifest import DEFINITIONAL, PROVEN, _Manifest, _decode_manifest
from judgment_store._identity_types import Identity
from judgment_store._st9_codec import _Digest
from judgment_store._st9_rows import _T_CONTEXT, _T_LOCAL, _T_REF
from judgment_store._st9_partition import _st9_read_partition
from std.collections import Dict
from std.memory import ArcPointer
from termbank.dag import (
    CtxId, DSetId, DagBank, DagWriter, DeclId, HSetId, NONE, NodeId, ProofId, SegId, T_DECL, T_PROOF, TheoryId,
)
from judgment_core.checker_base import RULE_ASSUME, RULE_AXIOM, RULE_DEDUCT_ANTISYM, RULE_THM
from judgment_store._construction_types import Constructor
from judgment_core import Scratch, ScratchLimits, check_theory
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._check_dag import _check_all
from judgment_store._construction_dag import _DagConstruction
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._st9_bank import _St9Core, _st9_decide_theories
from judgment_store._st9_library import (
    _FoundationProfile, _NoProfile, _St9ProfileBuilder, _st9_load_statements, _st9_partitions_for, _st9_publish_library,
    _st9_adopt, _st9_write_library, _st9_write_publish_library,
)
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE, _foundation_engine
from judgment_core.checker import DagCheckView
from store.support.st9_articles import AXIOMS, CORE_ONLY

comptime _WRITE = get_defined_string["ST9_FIXTURES", ""]() == "write"
"""Compile with `-D ST9_FIXTURES=write` to rewrite the chain fixtures that `tests/store/reference/st9_dag.py --check`
re-encodes (`reference_chain`)."""
comptime CHAIN = "tests/store/corpus/st9_chain_"
comptime BOOL_DEF = ".cache/opentheory/bool-def-1.11/bool-def.art"
comptime BOOL_INT = ".cache/opentheory/bool-int-1.18/bool-int.art"
comptime SPECIFICATION = "tests/store/corpus/article_checked_specification.art"
comptime ERASED = "tests/store/corpus/article_checked_type_erased_parameter.art"


def library(target: String, name: String, article: String, providers: Int, exports: Int, source: String = "",
            second: String = "", second_source: String = "") raises:
    var args: List[String] = ["convert_dag", "--out", target, "--name", name, "--progress", "1000"]
    if source.byte_length() > 0:
        args.append("--source")
        args.append(source)
    if second_source.byte_length() > 0:
        args.append("--source")
        args.append(second_source)
    args.append(article)
    if second.byte_length() > 0:
        args.append(second)
    assert_equal(_convert_main(args), 0, "convert-dag publishes the library")
    var b = Budget(UInt64.MAX)
    var lib = _st9_load_library(target, 4, b)
    if providers >= 0:
        assert_equal(lib.providers, providers, "providers")
        assert_equal(lib.exports, exports, "exported theorems")
    assert_true(lib.rows > 0)
    print("st9 library", name + ":", len(lib.decls), "declarations,", lib.providers, "providers,", lib.exports,
          "exports,", lib.rows, "rows verified after loading")


def restated_witness(dir: String) raises:
    # Two type definitions by one predicate: the second's witness ∃x:σ. P x restates the first's. A witness reuses
    # its provider (Constructor.named_witness, Rule L1): before, the engine declared a second Proven, the library
    # left it out as a restatement, and the second type definition cited a declaration with no identity
    # (MISSING_DEPENDENCY at publication, the Isabelle article's P4.2 run).
    var text: String
    with open(ERASED, "r") as f:
        text = f.read()
    var at = text.find('"kept.type"')
    assert_true(at > 0)
    var second = String(text[byte=at:]).replace('"kept.type"', '"kept2.type"').replace('"kept.abs"', '"kept2.abs"')
    second = second.replace('"kept.rep"', '"kept2.rep"')
    var article = dir + "/restated_witness.art"
    with open(article, "w") as f:
        f.write(String(text, "pop\npop\npop\npop\npop\n", second))
    library(dir + "/restated_witness", "restated", article, -1, 0, "Test|restated-1|test|restated")
    var b = Budget(UInt64.MAX)
    var lib = _st9_load_library(dir + "/restated_witness", 4, b)
    # The axiom ⊢ P t, one witness theorem shared by the two type definitions, and the two type definitions.
    assert_equal(len(lib.decls), 4, "four declarations, one witness")


def section(library: String, tag: Int) raises -> List[UInt8]:
    """Section `tag` of a one-partition library's partition, inflated."""
    var names = listdir(library + "/parts")
    var data: List[UInt8]
    with open(library + "/parts/" + names[0], "r") as f:
        data = f.read_bytes()
    var b = Budget(UInt64.MAX)
    var sections = _st9_read_partition(data, b)
    if tag == 5:
        return List[UInt8](sections.directory)
    if tag == 8:
        return List[UInt8](sections.blocks)
    return sections.contents[tag - 1].copy()


def stub(mut engine: Constructor, w: ArcPointer[DagWriter], mut budget: Budget) raises StoreError -> List[UInt32]:
    """A profile of one axiom, `stub.true` stating True, declared through `engine` in one closed segment after the
    core, as `_foundation_engine` declares a foundation."""
    var name = w[].intern_bytes(String("stub.true").as_bytes(), budget)
    var d = engine.axiom_named(UInt64(name.index), UInt64(w[].view().core().true_), budget)
    engine.close_segment()
    _ = w[].publish()
    return [d.index]


struct StubProfile(_St9ProfileBuilder):
    """The stub profile, for a load."""

    def __init__(out self):
        pass

    def build(self, mut bank: DagBank, w: ArcPointer[DagWriter], mut budget: Budget) raises StoreError -> List[UInt32]:
        var engine = Constructor(w, ScratchLimits(1 << 16, 1 << 28), budget)
        return stub(engine, w, budget)


def profiled(target: String) raises:
    """The core article over the stub profile: written, loaded over the same profile, refused over none."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var b = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), b)
    var stub_decls = stub(engine.engine, w, b)
    _st9_decide_theories(bank)
    core.add_profile(w[].view(), stub_decls, b)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 24, 1 << 24, 4096))
    var chunk = _decode_article_chunk(CORE_ONLY, 4096, 1 << 22, b)
    _produce_chunk(producer, chunk.text, chunk.lines, b)
    producer.finish(b)
    _ = w[].publish()
    var view = bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts the profile and the article")
    _ = bank.submit(tv^.take())
    var report = _check_all(bank, 4)
    assert_equal(len(report.refused), 0, "every row checks")
    var written = _st9_write_library(bank, w, producer.engine.engine, core, "profiled", Dict[UInt32, Tuple[String, String]](), b)
    _ = _st9_publish_library(target, written, b)
    # The manifest lists the profile's one identity and its axiom as a kind-4 provider.
    var current = _current(target).value()
    var data: List[UInt8]
    with open(String(target, "/manifests/", current, ".jlm"), "r") as f:
        data = f.read_bytes()
    var m = _decode_manifest(data, b)
    assert_equal(len(m.profile), 1, "one profile declaration")
    var kind4 = 0
    for st in m.statements:
        if st.kind == 4:
            kind4 += 1
            assert_true(not st.partition, "a profile provider has no partition")
    assert_equal(kind4, 1, "the profile's axiom is a kind-4 provider")
    var lib = _st9_load_library(target, 4, StubProfile(), b)
    assert_equal(lib.providers, written.providers, "the partition's providers")
    print("st9 library over a profile:", len(lib.decls), "declarations,", lib.providers, "providers,", lib.rows, "rows verified")
    var refused = False
    try:
        _ = _st9_load_library(target, 4, _NoProfile(), b)
    except e:
        refused = True
        print("loading over another profile is refused:", e)
    assert_true(refused, "a library is loaded only over its own profile")


def definitional_parts(target: String) raises -> List[Int]:
    """The parts of a library's own definitional (kind-3) providers, from its manifest."""
    var current = _current(target).value()
    var data: List[UInt8]
    with open(String(target, "/manifests/", current, ".jlm"), "r") as f:
        data = f.read_bytes()
    var b = Budget(UInt64.MAX)
    var m = _decode_manifest(data, b)
    var out = List[Int]()
    for st in m.statements:
        if st.kind == DEFINITIONAL and st.partition:
            out.append(Int(st.provider.part))
    return out^


def isabelle_citation(target: String) raises:
    """A theorem over the Isabelle profile that cites a profile `Proven` through a `thm` row, written and loaded.

    `⊢ P = P` by `deductAntisym` from `⊢ P` (the profile's
    `judgment_store.isabelle.universal_type`, cited) and `P ⊢ P`. The
    partition copies the cited proof's rows; loaded over the rebuilt profile
    in the writer's serial range, they map to the profile's own rows, and no
    row is refused.
    """
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var b = Budget(UInt64.MAX)
    var first = Int(w[].view().count[T_DECL]())
    var engine = _foundation_engine(w, ScratchLimits(1 << 16, 1 << 28), PROFILE_ISABELLE, b)
    _st9_decide_theories(bank)
    var decls = List[UInt32]()
    var cited = UInt32.MAX
    for d in range(first, Int(w[].view().count[T_DECL]())):
        decls.append(UInt32(d))
        var pool = w[].view().decl(DeclId(UInt32(d))).name
        if pool.index == NONE:
            continue  # an unnamed declaration, such as an instance
        var name = List[UInt8]()
        w[].view().append_bytes(pool, name)
        if String(unsafe_from_utf8=name) == "judgment_store.isabelle.universal_type":
            cited = UInt32(d)
    assert_true(cited != UInt32.MAX, "the profile declares universal_type")
    core.add_profile(w[].view(), decls, b)
    var rule: UInt8 = 0
    var ops = List[UInt64]()
    assert_true(engine.cite(UInt64(cited), rule, ops), "a Proven is cited by a thm row")
    assert_equal(rule, RULE_THM, "the citation is a thm row")
    var thm = commit(engine.engine, w, rule, ops)
    var p = UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(thm)))
    var assumed = commit(engine.engine, w, RULE_ASSUME, [p])
    var antisym = commit(engine.engine, w, RULE_DEDUCT_ANTISYM, [thm, assumed])
    var conclusion = UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(antisym)))
    _ = engine.engine.theorem(antisym, List[UInt64](), conclusion, b)
    _ = w[].publish()
    var view = bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts the profile and the theorem")
    _ = bank.submit(tv^.take())
    var report = _check_all(bank, 4)
    assert_equal(len(report.refused), 0, "every row checks")
    var written = _st9_write_library(bank, w, engine.engine, core, "isabelle", Dict[UInt32, Tuple[String, String]](), b)
    _ = _st9_publish_library(target, written, b)
    var lib = _st9_load_library(target, 4, _FoundationProfile(PROFILE_ISABELLE), b)
    assert_equal(lib.exports, 1, "the one theorem")
    print("st9 library over the Isabelle profile, citing a profile Proven:", written.rows, "partition rows,", lib.rows,
          "rows verified after loading")


def instance(target: String) raises:
    """An instance definition `k[nat] := zero` of an overloaded `k : A`, built through the engine: its equation is a
    kind-3 provider at part 0, written and loaded."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var b = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), b)
    ref c = engine.engine
    var a = c.type_variable(UInt64(w[].intern_bytes(String("A").as_bytes(), b).index), b)
    var nat = c.type_application(c.type_operator(UInt64(w[].intern_bytes(String("nat").as_bytes(), b).index), b),
                                 List[UInt64](), b)
    var zero = c.constant_term(c.constant(UInt64(w[].intern_bytes(String("zero").as_bytes(), b).index), b), nat, b)
    var k = c.overloaded_constant(UInt64(w[].intern_bytes(String("k").as_bytes(), b).index), a, b)
    var types: List[UInt64] = [nat]
    _ = c.define_instance(k, Span(types), zero, b)
    _ = w[].publish()
    var view = bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts the instance definition")
    _ = bank.submit(tv^.take())
    var report = _check_all(bank, 4)
    assert_equal(len(report.refused), 0, "every row checks")
    var written = _st9_write_library(bank, w, engine.engine, core, "instance", Dict[UInt32, Tuple[String, String]](), b)
    _ = _st9_publish_library(target, written, b)
    var parts = definitional_parts(target)
    assert_true(0 in parts, "the instance definition's equation is a provider at part 0")
    var lib = _st9_load_library(target, 4, b)
    assert_equal(lib.providers, written.providers, "the loaded partition's providers")
    print("st9 library: an instance definition's equation is a provider,", lib.rows, "rows verified after loading")


def commit(mut c: Constructor, w: ArcPointer[DagWriter], rule: UInt8, ops: List[UInt64]) raises -> UInt64:
    """Commit the proof row `rule(ops)` with the engine's conclusion."""
    var b = Budget(UInt64.MAX)
    var f = c.conclusion(rule, Span(ops), b)
    var narrow = List[UInt32]()
    for o in ops:
        narrow.append(UInt32(o))
    return UInt64(w[].intern_proof(rule, Span(narrow), NodeId(f.conclusion), HSetId(f.hyps), DSetId(f.deps),
                                   CtxId(f.context), TheoryId(f.signature), TheoryId(f.home), b).index)


def typedef(target: String) raises:
    """A type definition `Z` of `isz : nat → bool` from the axiom `⊢ isz zero`, built through the engine: its two facts
    are kind-3 providers at parts 3 and 4, written and loaded."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var b = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), b)
    ref c = engine.engine
    var arrow = c.type_operator(UInt64(w[].intern_bytes(String("->").as_bytes(), b).index), b)
    var bool_ = c.type_application(c.type_operator(UInt64(w[].intern_bytes(String("bool").as_bytes(), b).index), b),
                                   List[UInt64](), b)
    var nat = c.type_application(c.type_operator(UInt64(w[].intern_bytes(String("nat").as_bytes(), b).index), b),
                                 List[UInt64](), b)
    var zero = c.constant_term(c.constant(UInt64(w[].intern_bytes(String("zero").as_bytes(), b).index), b), nat, b)
    var isz = c.constant_term(c.constant(UInt64(w[].intern_bytes(String("isz").as_bytes(), b).index), b),
                              c.type_application(arrow, [nat, bool_], b), b)
    var ax = c.axiom(List[UInt64](), c.application(isz, zero, b), b)
    var axr = commit(c, w, RULE_AXIOM, [UInt64(ax.index), 0])
    var name = UInt64(w[].intern_bytes(String("Z").as_bytes(), b).index)
    var abs_ = UInt64(w[].intern_bytes(String("absZ").as_bytes(), b).index)
    var rep_ = UInt64(w[].intern_bytes(String("repZ").as_bytes(), b).index)
    _ = c.define_type_operator(name, abs_, rep_, List[UInt64](), axr, b)
    _ = w[].publish()
    var view = bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts the type definition")
    _ = bank.submit(tv^.take())
    var report = _check_all(bank, 4)
    assert_equal(len(report.refused), 0, "every row checks")
    var provenance = Dict[UInt32, Tuple[String, String]]()
    provenance[ax.index] = (String(DependencyClass.IMPORTED_STATEMENT), Source("HOL Light", "typedef-1.0", "test",
                                                                                "typedef", "axiom.0")._key())
    var written = _st9_write_library(bank, w, engine.engine, core, "typedef", provenance, b)
    _ = _st9_publish_library(target, written, b)
    var parts = definitional_parts(target)
    assert_true(3 in parts and 4 in parts, "a type definition provides its two facts, parts 3 and 4")
    var lib = _st9_load_library(target, 4, b)
    assert_equal(lib.providers, written.providers, "the loaded partition's providers")
    print("st9 library: a type definition's two facts are providers,", lib.rows, "rows verified after loading")


def later_providers() raises:
    """A second engine resumed after a first one's declarations, as `--base` resumes a loaded library's, and adopting
    them: a restated axiom, Definition equation and type definition fact resolve to the first engine's providers with
    no new declaration; a new article axiom's synthetic name follows the first's; `definitionThm` of the first's
    constant gives its Definition; and the theory pass and every row check."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var b = Budget(UInt64.MAX)
    var first = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), b)
    ref c = first.engine
    var arrow = c.type_operator(UInt64(w[].intern_bytes(String("->").as_bytes(), b).index), b)
    var bool_ = c.type_application(c.type_operator(UInt64(w[].intern_bytes(String("bool").as_bytes(), b).index), b),
                                   List[UInt64](), b)
    var nat = c.type_application(c.type_operator(UInt64(w[].intern_bytes(String("nat").as_bytes(), b).index), b),
                                 List[UInt64](), b)
    var zero = c.constant_term(c.constant(UInt64(w[].intern_bytes(String("zero").as_bytes(), b).index), b), nat, b)
    var isz = c.constant_term(c.constant(UInt64(w[].intern_bytes(String("isz").as_bytes(), b).index), b),
                              c.type_application(arrow, [nat, bool_], b), b)
    var stated = c.application(isz, zero, b)
    var ax = c.axiom(List[UInt64](), stated, b)
    var axr = commit(c, w, RULE_AXIOM, [UInt64(ax.index), 0])
    var one_name = UInt64(w[].intern_bytes(String("one").as_bytes(), b).index)
    var one = c.define_constant(one_name, zero, b)
    var td = c.define_type_operator(UInt64(w[].intern_bytes(String("Z").as_bytes(), b).index),
                                    UInt64(w[].intern_bytes(String("absZ").as_bytes(), b).index),
                                    UInt64(w[].intern_bytes(String("repZ").as_bytes(), b).index), List[UInt64](), axr,
                                    b)[0]
    var one_eq = UInt64(c.sequents[Int(one.index)].conclusion)
    # The facts as closed statements (no type variables: each is its own key).
    var fact3 = UInt64(c.provided_statement(td.index, b, part=3).index)
    var fact4 = UInt64(c.provided_statement(td.index, b, part=4).index)
    var segment = c.segment
    var count = c.count
    _ = w[].publish()
    var decls = List[UInt32]()
    var view = bank.check_view()
    for k in range(1, Int(count) + 1):
        decls.append(view.decl_at(SegId(segment), UInt32(k)).value().index)
    var second = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), b)
    ref e = second.engine
    e.resume(segment, count, b)
    _st9_adopt(e, decls, b)
    assert_equal(Int(e.axiom(List[UInt64](), stated, b).index), Int(ax.index), "the restated axiom is the first's")
    assert_true(e.resolve_axiom(List[UInt64](), one_eq, b) != UInt64.MAX, "the Definition's equation resolves")
    assert_true(e.resolve_axiom(List[UInt64](), fact3, b) != UInt64.MAX, "the type definition's first fact resolves")
    assert_true(e.resolve_axiom(List[UInt64](), fact4, b) != UInt64.MAX, "the type definition's second fact resolves")
    assert_equal(Int(e.count), Int(count), "no restatement is declared")
    var one_c = e.constant(one_name, b)
    assert_equal(Int(e.definition_theorem(one_c, b)[0].index), Int(one.index), "definitionThm of the first's constant")
    var fresh = e.axiom(List[UInt64](), e.application(isz, e.constant_term(one_c, nat, b), b), b)
    assert_equal(Int(e.count), Int(count) + 1, "a new axiom is declared after them")
    var names = Dict[String, Bool]()
    _ = w[].publish()
    view = bank.check_view()
    var bytes = List[UInt8]()
    for k in range(1, Int(e.count) + 1):
        bytes.clear()
        view.append_bytes(view.decl(view.decl_at(SegId(segment), UInt32(k)).value()).name, bytes)
        var text = String(unsafe_from_utf8=bytes)
        assert_true(text not in names, String("a declaration name is unique in its segment: ", text))
        names[text] = True
    assert_true(fresh.index != ax.index, "the new axiom is its own declaration")
    _ = w[].publish()
    view = bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts both engines' declarations")
    _ = bank.submit(tv^.take())
    var report = _check_all(bank, 4)
    assert_equal(len(report.refused), 0, "every row checks")
    print("st9 library: a resumed engine resolves restated axiom, Definition and type definition facts;",
          len(names), "unique names")


def definitional(dir: String) raises:
    """A type definition and a specification: their facts are kind-3 providers at their parts, written and loaded."""
    typedef(dir + "/typedef")
    # One constant: its fact is part 2.
    library(dir + "/spec", "spec", SPECIFICATION, -1, 0)
    var parts = definitional_parts(dir + "/spec")
    assert_true(2 in parts, "a specification of one constant provides its fact, part 2")
    print("st9 library: a type definition's facts and a specification's fact are providers, written and loaded")


def chain_rows(target: String) raises -> Tuple[Int, Int]:
    """Decode a library's partitions in chain order, each numbered after the ones before it (ST9.1): the rows other
    than `REF` rows, which a chain stores once, and the `REF` rows, which each partition has its own of."""
    var b = Budget(UInt64.MAX)
    var data: List[UInt8]
    with open(String(target, "/manifests/", _current(target).value(), ".jlm"), "r") as f:
        data = f.read_bytes()
    var m = _decode_manifest(data, b)
    var prior = List[UInt8]()
    var stored = 0
    var refs = 0
    for p in m.partitions:
        var file: List[UInt8]
        with open(String(target, "/parts/", p.file, ".jlp"), "r") as f:
            file = f.read_bytes()
        var sections = _st9_read_partition(file, b)
        var rows = _st9_decode_after(sections.directory, sections.blocks, None, Span(prior),
                                     (len(sections.contents[0]) - 4) // 32, p.declarations, b)
        for r in range(rows.base, rows.end()):
            if rows.tag(r) == _T_REF:
                refs += 1
            else:
                stored += 1
            prior.append(rows.tag(r))
    return (stored, refs)


def bool_split(dir: String, tag: String, sub_bytes: Int, container: Int) raises -> String:
    """Write bool-def then bool-int at 1 and 4 workers with the given sub-partition and container limits: the same
    bytes at both; the library's directory."""
    var currents = List[String]()
    for workers in [1, 4]:
        var target = String(dir, "/", tag, workers)
        var args: List[String] = ["convert_dag", "--out", target, "--name", "bool", "--progress", "1000", "--workers",
                                  String(workers), "--sub-bytes", String(sub_bytes), "--source",
                                  "HOL Light|bool-def-1.11|bool-1.37|bool-def", "--source",
                                  "HOL Light|bool-int-1.18|bool-1.37|bool-int", BOOL_DEF, BOOL_INT]
        if container > 0:
            args.append("--container-bytes")
            args.append(String(container))
        assert_equal(_convert_main(args), 0, "convert-dag publishes the sub-partitions")
        currents.append(String(_current(target).value()))
    assert_equal(currents[0], currents[1], "the same library at 1 and 4 workers")
    return String(dir, "/", tag, "1")


def manifest_of(target: String) raises -> _Manifest:
    var b = Budget(UInt64.MAX)
    var data: List[UInt8]
    with open(String(target, "/manifests/", _current(target).value(), ".jlm"), "r") as f:
        data = f.read_bytes()
    return _decode_manifest(data, b)


def rows_only(dir: String) raises:
    """One declaration's rows cut into rows-only sub-partitions (ST9.1): at a 512-byte estimate, some theorem of
    bool-int needs three or more sub-partitions with no declaration before the one holding its DECL row. The library
    is the same at 1 and 4 workers, stores each row once, loads and rechecks whole and as a prefix, and a rows-only
    sub-partition read without the ones before it is refused."""
    var target = bool_split(dir, "rows", 512, 0)
    var m = manifest_of(target)
    var longest = 0
    var at = -1
    var run = 0
    for k in range(len(m.partitions)):
        if m.partitions[k].declarations == 0:
            run += 1
        else:
            if run > longest:
                longest = run
                at = k
            run = 0
    assert_true(longest >= 3, String("three or more rows-only sub-partitions before a declaration's: ", longest))
    var b = Budget(UInt64.MAX)
    var lib = _st9_load_library(target, 4, b)
    assert_equal(lib.providers, 92, "every provider")
    # Out of core: each sub-partition checked once loaded and its verified rows spilled; the same library.
    var spilled = _st9_load_library(target, 4, _NoProfile(), b, spill=dir, hot_rows=256, cache_mib=1)
    assert_equal(spilled.rows, lib.rows, "the same rows verified out of core")
    assert_equal(spilled.providers, lib.providers, "the same providers out of core")
    var chained = chain_rows(target)
    var whole = chain_rows(String(dir, "/bool"))
    assert_equal(chained[0], whole[0], "each row stored once")
    # A prefix load up to the declaration after the rows-only sub-partitions.
    var late = List[Identity]()
    for st in m.statements:
        if st.partition and st.partition.value() == at:
            late.append(st.identity)
            break
    assert_equal(len(late), 1, "a statement of that sub-partition")
    var prefix = _st9_load_statements(target, late, 4, _NoProfile(), b)
    assert_true(len(prefix.decls) <= len(lib.decls), "a prefix load")
    # The second rows-only sub-partition of that stretch, read alone, references the rows before it: refused.
    ref p = m.partitions[at - 2]
    var file: List[UInt8]
    with open(String(target, "/parts/", p.file, ".jlp"), "r") as f:
        file = f.read_bytes()
    var sections = _st9_read_partition(file, b)
    var alone = String()
    try:
        _ = _st9_decode(sections.directory, sections.blocks, None, (len(sections.contents[0]) - 4) // 32,
                        p.declarations, b)
    except e:
        alone = String(e)
    assert_true(alone.find("outside the rows loaded before it") >= 0,
                String("a rows-only sub-partition without the one before it is refused: ", alone))
    print("st9 library: rows-only sub-partitions:", len(m.partitions), "sub-partitions,", longest,
          "rows-only before one declaration's;", lib.rows, "rows verified; a prefix of", prefix.rows, "rows; alone:",
          alone)


def container_cut(dir: String) raises:
    """A container smaller than the run limit makes (16 KiB against bool-def and bool-int's 2²⁴ run): each
    sub-partition whose container would exceed it is cut again, before a declaration or within one's rows, so every
    file fits. The same bytes at 1 and 4 workers; the library loads and rechecks."""
    var target = bool_split(dir, "small", 1 << 24, 16384)
    var m = manifest_of(target)
    assert_true(len(m.partitions) >= 2, "cut into several sub-partitions")
    var largest = 0
    var declaring = 0
    for p in m.partitions:
        assert_true(p.length <= 16384, String("a file within the container: ", p.length))
        largest = max(largest, p.length)
        if p.declarations > 0:
            declaring += 1
    # One run of 2²⁴ estimate held every declaration: two or more sub-partitions with declarations mean the run was
    # split by declaration after its pieces were taken back (`_st9_unemit_run`).
    assert_true(declaring >= 2, String("the run split by declaration: ", declaring))
    var b = Budget(UInt64.MAX)
    var lib = _st9_load_library(target, 4, b)
    assert_equal(lib.providers, 92, "every provider")
    print("st9 library: a 16 KiB container:", len(m.partitions), "sub-partitions,", declaring, "with declarations, the",
          "largest", largest, "bytes;", lib.rows, "rows verified")


def sub_partitions(dir: String) raises:
    """Write bool-def then bool-int in sub-partitions of at most 16 KiB of raw streams: identical bytes at 1, 2 and 4
    workers, a whole load, and a prefix load that holds one late export's needs (ST9.1)."""
    var currents = List[String]()
    for workers in [1, 2, 4]:
        var target = String(dir, "/subs", workers)
        var args: List[String] = ["convert_dag", "--out", target, "--name", "bool", "--progress", "1000", "--workers",
                                  String(workers), "--sub-bytes", "16384", "--source",
                                  "HOL Light|bool-def-1.11|bool-1.37|bool-def", "--source",
                                  "HOL Light|bool-int-1.18|bool-1.37|bool-int", BOOL_DEF, BOOL_INT]
        assert_equal(_convert_main(args), 0, "convert-dag publishes the sub-partitions")
        currents.append(String(_current(target).value()))
    assert_equal(currents[0], currents[1], "the same library at 1 and 2 workers")
    assert_equal(currents[0], currents[2], "the same library at 1 and 4 workers")
    var target = String(dir, "/subs1")
    var b = Budget(UInt64.MAX)
    var data: List[UInt8]
    with open(String(target, "/manifests/", currents[0], ".jlm"), "r") as f:
        data = f.read_bytes()
    var m = _decode_manifest(data, b)
    var n = len(m.partitions)
    assert_true(n >= 3, "several sub-partitions")
    var lib = _st9_load_library(target, 4, b)
    assert_equal(lib.providers, 92, "every provider")
    # A late export: one provided by the second-to-last partition; the prefix up to it is enough.
    var late = List[Identity]()
    for st in m.statements:
        if st.partition and st.partition.value() == n - 2 and st.kind == PROVEN:
            late.append(st.identity)
            break
    assert_equal(len(late), 1, "a late export")
    var need = _st9_partitions_for(target, late, b)
    assert_equal(need, n - 1, "the prefix up to its partition")
    var prefix = _st9_load_statements(target, late, 4, _NoProfile(), b)
    assert_true(len(prefix.decls) < len(lib.decls), "a prefix load declares less")
    # A statement the library does not provide is refused.
    var unknown: List[Identity] = [Identity(_Digest(fill=7))]
    var missing = False
    try:
        _ = _st9_load_statements(target, unknown, 4, _NoProfile(), b)
    except e:
        missing = String(e).find("MISSING_DEPENDENCY") >= 0
    assert_true(missing, "a statement the library does not provide is refused")
    # Sub-partitions share rows by reference (ST9.1): the chain stores each row once, as the one partition of the same
    # articles does (`bool`), and only the REF rows repeat.
    var chained = chain_rows(target)
    var whole = chain_rows(String(dir, "/bool"))
    assert_equal(chained[0], whole[0], "each row stored once across the sub-partitions")
    print("st9 library in", n, "sub-partitions: identical at 1, 2 and 4 workers;", lib.rows, "rows verified;",
          "a prefix of", need, "partitions:", prefix.rows, "rows verified;", chained[0], "rows stored once, as in one",
          "partition, and", chained[1], "REF rows against", whole[1])


def write_core(name: String, parent: Optional[Identity], sub_bytes: Int = 1 << 30,
               queried: Bool = False) raises -> _St9Written:
    """The core article, written as the theory `name`, extending `parent`. With `queried`, Rule L1 lookups run first
    (`rule_l1_queries`)."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var b = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), b)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 24, 1 << 24, 4096))
    var chunk = _decode_article_chunk(CORE_ONLY, 4096, 1 << 22, b)
    _produce_chunk(producer, chunk.text, chunk.lines, b)
    producer.finish(b)
    _ = w[].publish()
    var view = bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts the article")
    _ = bank.submit(tv^.take())
    assert_equal(len(_check_all(bank, 4).refused), 0, "every row checks")
    if queried:
        rule_l1_queries(w, producer.engine.engine, b)
    return _st9_write_library(bank, w, producer.engine.engine, core, name, Dict[UInt32, Tuple[String, String]](), b,
                              sub_bytes=sub_bytes, parent=parent)


def rule_l1_queries(w: ArcPointer[DagWriter], mut engine: Constructor, mut b: Budget) raises:
    """`statement_provided` and `statement_provider` (Rule L1) of every proof row's sequent: closed theorems, which
    hit, sequents with locals or hypotheses, and each theorem's statement under another's as a hypothesis, which
    miss. They write no row."""
    var view = w[].view()
    var top = view.top()
    var hits = 0
    var misses = 0
    var refused = 0
    var sequents = List[List[UInt64]]()
    var conclusions = List[UInt64]()
    for p in range(Int(view.count[T_PROOF]())):
        var row = view.proof(ProofId(UInt32(p)))
        var hyps = List[UInt64]()
        for i in range(view.hset_count(row.hyps)):
            hyps.append(UInt64(view.hset_item(row.hyps, i).index))
        sequents.append(hyps^)
        conclusions.append(UInt64(row.conclusion.index))
    # Two provided statements, one as the other's hypothesis: a closed sequent of another shape that nothing provides.
    var closed = List[UInt64]()
    for i in range(len(sequents)):
        if len(sequents[i]) == 0:
            try:
                if engine.statement_provided(Span(sequents[i]), conclusions[i], b):
                    closed.append(conclusions[i])
            except:
                pass
    for i in range(len(closed)):
        for j in range(len(closed)):
            if closed[i] != closed[j]:
                sequents.append([closed[i]])
                conclusions.append(closed[j])
    for i in range(len(sequents)):
        var provided: Bool
        var has_provider: Bool
        try:
            provided = engine.statement_provided(Span(sequents[i]), conclusions[i], b)
            var provider = engine.statement_provider(Span(sequents[i]), conclusions[i], b)
            has_provider = Bool(provider)
        except:
            refused += 1
            continue
        assert_equal(provided, has_provider, "the two lookups agree")
        if provided:
            hits += 1
        else:
            misses += 1
    assert_true(hits > 0 and misses > 0, String("hits, misses and refusals: ", hits, ", ", misses, ", ", refused))
    assert_equal(Int(w[].view().top()), Int(top), "the lookups write no row")
    print("st9 library: Rule L1 lookups of", hits + misses + refused, "sequents:", hits, "provided,", misses, "not,",
          refused, "refused; no row written")


def queries_write_nothing() raises:
    """A library written after Rule L1 lookups (`rule_l1_queries`) is byte for byte the one written without them:
    its partitions, in sub-partitions of 128 bytes and in one, and its manifest."""
    for sub_bytes in [128, 1 << 30]:
        var plain = write_core("core", None, sub_bytes=sub_bytes)
        var queried = write_core("core", None, sub_bytes=sub_bytes, queried=True)
        assert_equal(len(queried.partitions), len(plain.partitions), "the same partitions")
        for k in range(len(plain.partitions)):
            assert_equal(len(queried.partitions[k]), len(plain.partitions[k]), String("partition ", k, ": length"))
            for i in range(len(plain.partitions[k])):
                assert_equal(queried.partitions[k][i], plain.partitions[k][i], String("partition ", k, ": bytes"))
        assert_equal(len(queried.manifest), len(plain.manifest), "the manifest's length")
        for i in range(len(plain.manifest)):
            assert_equal(queried.manifest[i], plain.manifest[i], "the manifest's bytes")
    print("st9 library: Rule L1 lookups before writing leave the library byte for byte")


def local_frames(dir: String) raises:
    """A `LOCAL` row and its fix frame lie in one sub-partition at every partition size (D3, ST9.1): the core article,
    whose variables are locals with fix frames, written with sub-partition limits from 4 to 1024 bytes and
    without one. No sub-partition ends with a `LOCAL` row, each `LOCAL` row is followed by its fix frame, and the
    library is published and loaded at each size (the loader refuses a partition that ends with a `LOCAL` row).
    Two sub-partitions can have the same bytes, since a partition records its rows relative to the chain before it
    (ST9.1): the publication stores one file, named at both positions, and counts the second as reused."""
    var b = Budget(UInt64.MAX)
    var cut = 0
    var repeated = 0
    var first = -1
    var sizes = List[Int]()
    for s in range(4, 1025, 4):
        sizes.append(s)
    sizes.append(1 << 30)
    for k in range(len(sizes)):
        var written = write_core("core", None, sub_bytes=sizes[k])
        var m = _decode_manifest(written.manifest, b)
        var prior = List[UInt8]()
        var locals = 0
        for i in range(len(m.partitions)):
            var sections = _st9_read_partition(written.partitions[i], b)
            var rows = _st9_decode_after(sections.directory, sections.blocks, None, Span(prior),
                                         (len(sections.contents[0]) - 4) // 32, m.partitions[i].declarations, b)
            for r in range(rows.base, rows.end()):
                if rows.tag(r) == _T_LOCAL:
                    locals += 1
                    assert_true(r + 1 < rows.end(), String("size ", sizes[k], ": partition ", i, " ends with a LOCAL row"))
                    assert_true(rows.tag(r + 1) == _T_CONTEXT and rows.op(r + 1, 1) == 1
                                and rows.op(r + 1, 3) == UInt64(r),
                                String("size ", sizes[k], ": LOCAL row ", r, " is followed by its fix frame"))
                prior.append(rows.tag(r))
        if first < 0:
            first = locals
        assert_equal(locals, first, String("size ", sizes[k], ": the same LOCAL rows at every size"))
        if len(m.partitions) > 1:
            cut += 1
        var files = Dict[Identity, Bool]()
        for i in range(len(written.partitions)):
            files[_file_hash(written.partitions[i])] = True
        var repeated_here = len(written.partitions) - len(files)
        repeated += repeated_here
        var target = String(dir, "/frames", sizes[k])
        var published = _publish(target, written.partitions, written.manifest, written.parent, b)
        assert_equal(published.written, len(files) + 1, String("size ", sizes[k], ": each file written once"))
        assert_equal(published.reused, repeated_here, String("size ", sizes[k], ": a repeated partition is reused"))
        assert_equal(len(listdir(String(target, "/parts"))), len(files), String("size ", sizes[k], ": one file each"))
        _ = _st9_load_library(target, 4, b)
    assert_true(first >= 1, "the article's variables are published as LOCAL rows")
    assert_true(cut >= 16, String("sizes that cut the article: ", cut))
    assert_true(repeated >= 1, "some size gives two sub-partitions the same bytes")
    print("st9 library:", first, "LOCAL rows, each with its fix frame in one sub-partition at", len(sizes), "sizes,",
          cut, "of them cut; each published and loaded,", repeated, "repeated sub-partitions stored once")


def reference_chain() raises:
    """The core article in sub-partitions of 128 bytes, a chain of several, is the fixture `st9_chain_<k>.jlp` byte
    for byte, which `tests/store/reference/st9_dag.py --check` decodes in chain order and encodes again from the
    rows, each sub-partition numbered after the ones before it (ST9.1, G16)."""
    var written = write_core("core", None, sub_bytes=128)
    assert_true(len(written.partitions) >= 2, "a chain of several sub-partitions")
    for k in range(len(written.partitions)):
        var path = String(CHAIN, k, ".jlp")
        comptime if _WRITE:
            with open(path, "w") as f:
                f.write_bytes(Span(written.partitions[k]))
        else:
            var fixture: List[UInt8]
            with open(path, "r") as f:
                fixture = f.read_bytes()
            assert_equal(len(fixture), len(written.partitions[k]), String(path, ": the writer's bytes"))
            for i in range(len(fixture)):
                assert_equal(fixture[i], written.partitions[k][i], String(path, ": the writer's bytes"))
    assert_true(not exists(String(CHAIN, len(written.partitions), ".jlp")), "no other chain fixture")
    print("st9 library: the core article's", len(written.partitions), "sub-partitions are the reference chain fixture")


def streamed(dir: String) raises:
    """Publication that installs each sub-partition as it is encoded (`_st9_write_publish_library`) writes the same
    files as writing every partition and then publishing (`_st9_write_library`, `_st9_publish_library`)."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var b = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), b)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 24, 1 << 24, 4096))
    var chunk = _decode_article_chunk(CORE_ONLY, 4096, 1 << 22, b)
    _produce_chunk(producer, chunk.text, chunk.lines, b)
    producer.finish(b)
    _ = w[].publish()
    var view = bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts the article")
    _ = bank.submit(tv^.take())
    assert_equal(len(_check_all(bank, 4).refused), 0, "every row checks")
    var none = Dict[UInt32, Tuple[String, String]]()
    var kept = _st9_write_library(bank, w, producer.engine.engine, core, "core", none, b, sub_bytes=256)
    assert_true(len(kept.partitions) >= 2, "several sub-partitions")
    var whole = _st9_publish_library(dir + "/kept", kept, b)
    var result = _st9_write_publish_library(dir + "/streamed", bank, w, producer.engine.engine, core, "core", none, b,
                                            sub_bytes=256)
    assert_equal(String(result[1]), String(whole), "the same CURRENT")
    assert_equal(result[0].count, len(kept.partitions), "the same partitions")
    for sub in ["parts", "manifests"]:
        var names = listdir(String(dir, "/kept/", sub))
        assert_equal(len(names), len(listdir(String(dir, "/streamed/", sub))), "the same files")
        for n in names:
            var x: List[UInt8]
            var y: List[UInt8]
            with open(String(dir, "/kept/", sub, "/", n), "r") as f:
                x = f.read_bytes()
            with open(String(dir, "/streamed/", sub, "/", n), "r") as f:
                y = f.read_bytes()
            assert_equal(len(x), len(y), "the same file length")
            for i in range(len(x)):
                assert_equal(x[i], y[i], "the same file bytes")
    _ = _st9_load_library(dir + "/streamed", 4, b)
    # In sub-partitions of 4 bytes two have the same bytes (ST9.1): streamed publication installs the file once and
    # names it at both positions, as publishing the written library does, and the library loads.
    var small = _st9_write_library(bank, w, producer.engine.engine, core, "core", none, b, sub_bytes=4)
    var distinct = Dict[Identity, Bool]()
    for i in range(len(small.partitions)):
        distinct[_file_hash(small.partitions[i])] = True
    assert_true(len(distinct) < len(small.partitions), "two sub-partitions of 4 bytes have the same bytes")
    var small_whole = _st9_publish_library(dir + "/kept4", small, b)
    var small_streamed = _st9_write_publish_library(dir + "/streamed4", bank, w, producer.engine.engine, core, "core",
                                                    none, b, sub_bytes=4)
    assert_equal(String(small_streamed[1]), String(small_whole), "the same CURRENT in sub-partitions of 4 bytes")
    assert_equal(len(listdir(dir + "/streamed4/parts")), len(distinct), "a repeated sub-partition is one file")
    _ = _st9_load_library(dir + "/streamed4", 4, b)
    print("st9 library streamed:", len(kept.partitions), "sub-partitions, the same files as written whole")


def pinned(dir: String) raises:
    """Pin format-2.2 library bytes. The partitions' sections 5 and 8 re-encode byte for byte
    through the independent `st9_dag.py` reference in chain order (`reference_chain`)."""
    var expected: List[Tuple[String, String]] = [
        ("bool-def", "549cca4088f438af13bbf932af4dc9d6a0afeeeb93f5b1830dd9abb7c6c153dc"),
        ("bool", "cf24761bb901f556ffd5e31ac36762bb734329c12d35dc9684ff805342bcc32f"),
        ("axioms", "7b4c9a60f6a0c5ed8c8817fe5f58dd2e2832d6d1c6ff80e317489d20ca17c306"),
        ("core", "26f2fac17b4e5464cfea559cb78b1b874675a74ab7e83b67b3ce311d6dd77ad4"),
        ("classical", "4083da03add4268901c4e8acd28cdacac0322363c7bf36a15954ed8b629b8569"),
        ("subs1", "fa98aae8f9c8fec96be655ef4577295d5fd5b36cf514ea69730e859a19ef9119"),
        ("subs2", "fa98aae8f9c8fec96be655ef4577295d5fd5b36cf514ea69730e859a19ef9119"),
        ("subs4", "fa98aae8f9c8fec96be655ef4577295d5fd5b36cf514ea69730e859a19ef9119"),
        ("appended", "4a6d0fdb62b66f0f780d69a4295714d14007ebb7ce28ecefb31414166c489145"),
        ("restated_witness", "e1e06e63bc59fb3297fe98f8c702b0198a0a54d72fe8d44c0a05ed502ee2f511"),
        ("spec", "c0edcca9a6e805e729803ffac8eb09037b4a66a38459d46d9fa55962108af519"),
    ]
    for e in expected:
        assert_equal(String(_current(String(dir, "/", e[0])).value()), e[1], String("the version of ", e[0]))
    print("st9 library pinned:", len(expected), "libraries keep their versions")


def age_all(library: String, seconds: Int64) raises:
    """Set every manifest's and partition's modification time to `seconds`."""
    for sub in ["manifests", "parts"]:
        var path = String(library, "/", sub)
        var fd = _open_root(path, False)
        var entries = _list_directory(fd, 1 << 20)
        for e in entries:
            _set_mtime_at(fd, e.name, Optional(seconds))
        _ = external_call["close", c_int](fd)


def versions(dir: String) raises:
    """Two versions of one library (ST7.2): each loads by its manifest hash, a stale base and a version outside the
    chain are refused, and collection keeps `CURRENT` and k ancestors."""
    var target = dir + "/versions"
    var b = Budget(UInt64.MAX)
    var v1 = _st9_publish_library(target, write_core("core.v1", None), b)
    var v2 = _st9_publish_library(target, write_core("core.v2", Optional(v1)), b)
    assert_true(_current(target).value() == v2, "the second version is current")
    var first = _st9_load_library(target, 4, _NoProfile(), b, version=Optional(v1))
    var second = _st9_load_library(target, 4, _NoProfile(), b)
    assert_equal(first.providers, second.providers, "both versions provide the article's statements")
    # A writer whose base is no longer CURRENT is refused.
    var stale = False
    try:
        _ = _st9_publish_library(target, write_core("core.v3", Optional(v1)), b)
    except e:
        stale = String(e).find("CONFLICT") >= 0
    assert_true(stale, "a stale base is refused")
    # A hash that is not CURRENT or an ancestor is refused.
    var outside = False
    try:
        _ = _st9_load_library(target, 4, _NoProfile(), b, version=Optional(Identity(_Digest(fill=9))))
    except e:
        outside = String(e).find("not CURRENT or an ancestor") >= 0
    assert_true(outside, "a version outside the chain is refused")
    # Collection: with every file old, k = 1 keeps both versions and k = 0 removes the first one's files.
    age_all(target, _now() - 7200)
    var kept = _collect(target, 1, b)
    assert_equal(kept.manifests_kept, 2, "CURRENT and one ancestor")
    _ = _st9_load_library(target, 4, _NoProfile(), b, version=Optional(v1))
    var collected = _collect(target, 0, b)
    assert_equal(collected.manifests_kept, 1, "CURRENT alone")
    assert_true(collected.removed >= 2, "the first version's manifest and partition")
    var gone = False
    try:
        _ = _st9_load_library(target, 4, _NoProfile(), b, version=Optional(v1))
    except:
        gone = True
    assert_true(gone, "a collected version no longer loads")
    _ = _st9_load_library(target, 4, _NoProfile(), b)
    print("st9 library versions: two versions load by hash; stale base and outside version refused; collection kept",
          kept.manifests_kept, "then", collected.manifests_kept, "manifests")


def statement_set(target: String, version: String) raises -> Dict[String, Bool]:
    """A version's statement identities, from its manifest."""
    var b = Budget(UInt64.MAX)
    var data: List[UInt8]
    with open(String(target, "/manifests/", version, ".jlm"), "r") as f:
        data = f.read_bytes()
    var out = Dict[String, Bool]()
    for st in _decode_manifest(data, b).statements:
        out[String(st.identity)] = True
    return out^


def appended(dir: String) raises:
    """bool-int appended to a bool-def library as its next version (`convert_dag --base`, ST7.2): the base's
    statements are imported, the base partition is kept, the new one is detached, both versions load, and the second
    states what bool-def then bool-int in one run states."""
    var target = dir + "/appended"
    var first: List[String] = ["convert_dag", "--out", target, "--name", "bool", "--progress", "1000", "--source",
                               "HOL Light|bool-def-1.11|bool-1.37|bool-def", BOOL_DEF]
    assert_equal(_convert_main(first), 0, "the first version")
    var v1 = String(_current(target).value())
    var second: List[String] = ["convert_dag", "--out", target, "--base", target, "--progress", "1000", "--source",
                                "HOL Light|bool-int-1.18|bool-1.37|bool-int", BOOL_INT]
    assert_equal(_convert_main(second), 0, "the appended version")
    var v2 = String(_current(target).value())
    assert_true(v1 != v2, "a new version is current")
    var b = Budget(UInt64.MAX)
    var d1: List[UInt8]
    with open(String(target, "/manifests/", v1, ".jlm"), "r") as f:
        d1 = f.read_bytes()
    var d2: List[UInt8]
    with open(String(target, "/manifests/", v2, ".jlm"), "r") as f:
        d2 = f.read_bytes()
    var m1 = _decode_manifest(d1, b)
    var m2 = _decode_manifest(d2, b)
    assert_true(String(m2.parent.value()) == v1, "the second version's parent is the first")
    assert_equal(len(m2.partitions), len(m1.partitions) + 1, "one partition appended")
    assert_true(m2.partitions[0].file == m1.partitions[0].file, "the base partition is kept by hash")
    assert_equal(m2.partitions[1].sub, 1, "the next sub-partition of the theory")
    # The appended partition is detached (ST9.1): written over the base's imported statements, its rows are numbered
    # from 0 and decode alone, and it depends on no partition.
    assert_true(m2.partitions[1].detached, "the appended partition starts a detached chain")
    assert_equal(len(m2.partitions[1].dependencies), 0, "a detached partition depends on none")
    var file: List[UInt8]
    with open(String(target, "/parts/", m2.partitions[1].file, ".jlp"), "r") as f:
        file = f.read_bytes()
    var sections = _st9_read_partition(file, b)
    var rows = _st9_decode(sections.directory, sections.blocks, None, (len(sections.contents[0]) - 4) // 32,
                           m2.partitions[1].declarations, b)
    assert_equal(rows.base, 0, "a detached partition's rows are numbered from 0")
    var whole = _st9_load_library(target, 4, b)
    assert_equal(whole.providers, 92, "bool-def's and bool-int's providers")
    assert_equal(whole.exports, 82, "bool-int's theorems")
    var old = _st9_load_library(target, 4, _NoProfile(), b, version=Optional(m2.parent.value()))
    assert_equal(old.providers, 10, "the first version alone")
    # The same statements as bool-def then bool-int in one run.
    var appended_set = statement_set(target, v2)
    var together = String(dir, "/bool")
    var together_set = statement_set(together, String(_current(together).value()))
    assert_equal(len(appended_set), len(together_set), "as many statements as in one run")
    for item in together_set.items():
        assert_true(item.key in appended_set, String("a statement of the one run: ", item.key))
    print("st9 library: bool-int appended to bool-def as a second version:", whole.providers, "providers,",
          whole.rows, "rows verified; the same statements as one run")


def atomic(dir: String) raises:
    """Publication of a sub-partitioned version fails, or crashes, at every site, each over a fresh copy of the base:
    before `CURRENT`'s rename the base stays current, after it the new version is current, and either loads (ST7.2)."""
    var b = Budget(UInt64.MAX)
    var base = write_core("core.v1", None)
    var v1 = _file_hash(base.manifest)
    var next = write_core("core.v2", Optional(v1), sub_bytes=256)
    assert_true(len(next.partitions) >= 2, "several partitions to stage")
    var v2 = _file_hash(next.manifest)
    var site = 1
    var before = 0
    var after = 0
    while True:
        for crash in [False, True]:
            var target = String(dir, "/atomic", site, "c" if crash else "f")
            _ = _st9_publish_library(target, base, b)
            var faults = _Faults(at=site, crash=crash)
            var failed = False
            try:
                _ = _publish_faults(target, next.partitions, next.manifest, next.parent, b, faults)
            except:
                failed = True
            if not failed:
                assert_true(not crash, "a crash site exists for every failure site")
                assert_true(_current(target).value() == v2, "the publication without a fault succeeds")
                var loaded = _st9_load_library(target, 4, _NoProfile(), b)
                print("st9 library publication over fresh bases:", site - 1, "sites, each failing and crashing:",
                      before, "left the base current,", after, "the new version;", loaded.rows, "rows verified")
                return
            if crash:
                _ = _unlock(target)  # a crash leaves LOCK, as a killed writer would
            # Before CURRENT's rename the base stays current; after it the new version is current and complete.
            var now = _current(target).value()
            assert_true(now == v1 or now == v2, "the base or the complete new version is current")
            if now == v1:
                before += 1
            else:
                after += 1
            _ = _st9_load_library(target, 4, _NoProfile(), b)
        site += 1


def missing_import(dir: String) raises:
    """Sub-partition 1 loaded without sub-partition 0 is refused: its rows reference rows of sub-partition 0, which are
    outside the rows loaded before it (ST9.1), and its REF rows name declarations the bank lacks."""
    var target = dir + "/subs1"
    var b = Budget(UInt64.MAX)
    var data: List[UInt8]
    with open(String(target, "/manifests/", _current(target).value(), ".jlm"), "r") as f:
        data = f.read_bytes()
    var m = _decode_manifest(data, b)
    ref p = m.partitions[1]
    var file: List[UInt8]
    with open(String(target, "/parts/", p.file, ".jlp"), "r") as f:
        file = f.read_bytes()
    var sections = _st9_read_partition(file, b)
    var bank = DagBank()
    var w = bank.writer()
    var core = _St9Core(bank, w)
    var imports = len(core.decls) + m.partitions[0].declarations
    # Numbered from 0, as a first partition: its references to sub-partition 0's rows fall before row 0.
    var outside = String()
    try:
        _ = _st9_decode(sections.directory, sections.blocks, None, imports, p.declarations, b)
    except e:
        outside = String(e)
    assert_true(outside.startswith("FORMAT") and outside.find("outside the rows loaded before it") >= 0,
                String("a reference outside the loaded prefix is refused: ", outside))
    # Numbered after sub-partition 0's rows, with their tags but not their rows: the load refuses it.
    var zero = m.partitions[0].copy()
    var file0: List[UInt8]
    with open(String(target, "/parts/", zero.file, ".jlp"), "r") as f:
        file0 = f.read_bytes()
    var sections0 = _st9_read_partition(file0, b)
    var rows0 = _st9_decode(sections0.directory, sections0.blocks, None, len(core.decls), zero.declarations, b)
    var prior = rows0.tags.copy()
    var rows = _st9_decode_after(sections.directory, sections.blocks, None, Span(prior), imports, p.declarations, b)
    var exports = _st9_decode_exports_after(sections.contents[9], rows, Span(prior), p.declarations, b)
    var refused = String()
    try:
        _ = _st9_load(rows, sections.contents[0], sections.contents[1], exports, core.refs, core.base.copy(), bank, w, b)
    except e:
        refused = String(e)
    assert_true(refused.startswith("FORMAT") or refused.startswith("MISSING_DEPENDENCY"),
                String("a sub-partition loaded without the one before it is refused: ", refused))
    print("st9 library: a sub-partition without the one before it is refused:", outside, "|", refused)


def classical(target: String) raises:
    """Write bool-def then bool-int over the classical profile with convert-dag, and load them over the same profile.

    The articles' theories extend the profile's: each THEORY row lists the
    profile's last declaration as a generator, an extension of two or more.
    """
    var args: List[String] = ["convert_dag", "--out", target, "--name", "bool", "--progress", "1000", "--profile",
                              "classical", "--source", "HOL Light|bool-def-1.11|bool-1.37|bool-def", "--source",
                              "HOL Light|bool-int-1.18|bool-1.37|bool-int", BOOL_DEF, BOOL_INT]
    assert_equal(_convert_main(args), 0, "convert-dag publishes the library over the classical profile")
    var b = Budget(UInt64.MAX)
    var lib = _st9_load_library(target, 4, _FoundationProfile(PROFILE_CLASSICAL), b)
    assert_true(lib.providers > 0 and lib.rows > 0)
    print("st9 library over the classical profile:", len(lib.decls), "declarations,", lib.providers, "providers,",
          lib.exports, "exports,", lib.rows, "rows verified after loading")
    var refused = False
    try:
        _ = _st9_load_library(target, 4, _NoProfile(), b)
    except:
        refused = True
    assert_true(refused, "the classical library is refused over no profile")


def main() raises:
    var dir = mkdtemp()
    var core = dir + "/core.art"
    with open(core, "w") as f:
        f.write(CORE_ONLY)
    # bool-def: ten definitions; its ten theorems restate them.
    library(dir + "/bool-def", "bool.def", BOOL_DEF, 10, 0)
    # bool-def then bool-int: bool-int's nine assumptions are bool-def's definitional statements, so neither its
    # axioms nor bool-def's restating theorems declare anything (Rule L1).
    library(dir + "/bool", "bool", BOOL_DEF, 92, 82, "HOL Light|bool-def-1.11|bool-1.37|bool-def", BOOL_INT,
            "HOL Light|bool-int-1.18|bool-1.37|bool-int")
    # An axiom, stated twice: one Axiom provider, one provenance record as the old reader writes it.
    var axioms = dir + "/axioms.art"
    with open(axioms, "w") as f:
        f.write(AXIOMS)
    library(dir + "/axioms", "axioms", axioms, 1, 0, "HOL Light|axioms-1.0|test|axioms")
    var section4 = section(dir + "/axioms", 4)
    var expected_source = Source("HOL Light", "axioms-1.0", "test", "axioms", "axiom.0")._key()
    var class_name = String(DependencyClass.IMPORTED_STATEMENT)
    # u32 1, the identity, the class name and the source key, each string a u32 length and its bytes.
    assert_equal(len(section4), 4 + 32 + 4 + class_name.byte_length() + 4 + expected_source.byte_length(), "one record")
    var tail = String(unsafe_from_utf8=Span(section4)[len(section4) - expected_source.byte_length():])
    assert_equal(tail, expected_source, "the old reader's source key")
    # Without a source the axiom has no provenance, and the library is refused.
    var args: List[String] = ["convert_dag", "--out", dir + "/unsourced", "--progress", "1000", axioms]
    assert_equal(_convert_main(args), 1, "an axiom without provenance is refused")
    # The core article: id's definition and four theorem statements, one of them citing the definition.
    var out = dir + "/core"
    library(out, "core", core, 5, 4)
    # Section 7 names the keyed theorems' type variables as the article does (A), not as the key does (?0).
    var section7 = section(out, 7)
    var text = String(unsafe_from_utf8=Span(section7))
    assert_true(text.find("\x01\x00\x00\x00A") >= 0, "the article's type-variable name")
    assert_true(text.find("?0") < 0, "no key variable name")
    profiled(dir + "/profiled")
    classical(dir + "/classical")
    sub_partitions(dir)
    versions(dir)
    atomic(dir)
    appended(dir)
    later_providers()
    restated_witness(dir)
    streamed(dir)
    queries_write_nothing()
    reference_chain()
    local_frames(dir)
    rows_only(dir)
    container_cut(dir)
    missing_import(dir)
    definitional(dir)
    instance(dir + "/instance")
    isabelle_citation(dir + "/isabelle")
    var b = Budget(UInt64.MAX)
    # One byte of the partition changed: its file hash no longer matches the manifest's.
    var names = listdir(out + "/parts")
    assert_equal(len(names), 1)
    var path = out + "/parts/" + names[0]
    var data: List[UInt8]
    with open(path, "r") as f:
        data = f.read_bytes()
    data[len(data) // 2] ^= 1
    with open(path, "w") as f:
        f.write_bytes(Span(data))
    var refused = False
    try:
        _ = _st9_load_library(out, 4, b)
    except e:
        refused = True
        print("a changed partition is refused:", e)
    assert_true(refused, "a changed partition is refused")
    # Keep the byte pins after behavioral checks, so stale pins do not conceal other failures.
    pinned(dir)
