"""The article vertical slice: article → producer → bank → parallel check → ST9 library → a fresh bank → parallel recheck.

`slice_roundtrip` runs one article through a construction engine and the
bank's writer, checks the bank with the chunk driver, publishes a
partition of every declaration after the core with the proofs of the
producer's `thm` results as exports, loads it into a fresh bank,
rechecks that in parallel and publishes again. It requires every row
verified both times, the same exports, and byte-identical declarations
and blocks.

It is generic over the engine (`_Construction`); the article test runs
S2's `_DagConstruction`, and both banks go through S2's theory pass
(`check_theory`) before the parallel row check. Export names are positional (`article.` and ten digits): names by statement identity
belong to the library layer.
"""
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DeclId, ProofId, T_DECL
from judgment_core import Scratch, ScratchLimits
from judgment_core.checker.theory import check_theory
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._check_dag import _check_all
from judgment_store._producer import _Construction, _Producer, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from store.support.st9_bank import Core, Library, Loaded, load_all, publish


@fieldwise_init
struct SliceReport(Copyable, Movable):
    """What one slice run produced and checked."""

    var declarations: Int
    """Declarations after the core."""
    var exports: Int
    """`thm` results published."""
    var rows: UInt64
    """Rows the source bank committed and verified."""
    var reloaded: UInt64
    """Rows the fresh bank committed and verified."""
    var bytes: Int
    """The partition file's size."""


def export_name(i: Int) -> String:
    """The export name `article.` and its position in ten digits: the export table is sorted by name, so names sort as positions."""
    var digits = String(i)
    var out = String("article.")
    for _ in range(10 - digits.byte_length()):
        out += "0"
    return out + digits


def publish_sink[E: _Construction](mut producer: _Producer[E, _DagWriterSink]) raises:
    """Publish what the producer committed through its sink's writer."""
    _ = producer.sink.writer[].publish()


def verify(mut bank: DagBank, workers: Int, what: String) raises -> UInt64:
    """Decide the declarations and theories with S2's theory pass, check every row in parallel and require no refusal."""
    var view = bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    if tv.stop:
        print(what, "theory pass stopped:", tv.stop.value())
    assert_true(not tv.stop, String(what, ": the theory pass accepts every declaration"))
    _ = bank.submit(tv^.take())
    var report = _check_all(bank, workers)
    for i in range(len(report.refused)):
        var at = bank.check_view().locate(report.refused[i])
        print(what, "refused row", report.refused[i], "code", report.codes[i], "table", at.table, "index", at.index)
    assert_equal(len(report.refused), 0, String(what, ": nothing refused"))
    assert_equal(report.watermark, bank.committed(), String(what, ": every row verified"))
    return report.watermark


def slice_roundtrip[E: _Construction](article: String, mut bank: DagBank, core: Core,
                                      mut producer: _Producer[E, _DagWriterSink], workers: Int) raises -> SliceReport:
    """Run an article into `bank` through `producer`, and the bank through a library into a fresh bank.

    Args:
        article: The OpenTheory article text (a prefix of one is fine).
        bank: The bank `core` bootstrapped; the producer's sink holds its writer.
        core: Its logic core.
        producer: The producer over the engine and the bank's writer.
        workers: Parallel check workers.

    Returns:
        The counts.
    """
    var b = Budget(UInt64.MAX)
    var chunk = _decode_article_chunk(article, 4096, 1 << 22, b)
    _produce_chunk(producer, chunk.text, chunk.lines, b)
    producer.finish(b)
    publish_sink(producer)
    var rows = verify(bank, workers, "source bank")
    # Every declaration after the core is the partition's own; each thm result is an export.
    var own = List[UInt32]()
    var view = bank.check_view()
    for d in range(len(core.decls), Int(view.count[T_DECL]())):
        own.append(UInt32(d))
    var proofs = List[UInt32]()
    var decls = List[UInt32]()
    var names = List[String]()
    for i in range(len(producer.exports)):
        # The export table names the proof concluding the declaration: the Proven's own proof operand,
        # not the producer's thm row, which cites the declaration and is not published.
        var d = DeclId(UInt32(producer.exports[i].declaration))
        proofs.append(view.decl_operand(d, Int(view.decl(d).ops_count) - 1))
        decls.append(d.index)
        names.append(export_name(i))
    var lib = publish(bank, core, own, proofs, names, export_decls=decls)
    # A fresh bank: load, recheck, publish again.
    var loaded = load_all(lib, len(own))
    assert_equal(len(loaded.decls), len(own), "declarations loaded")
    assert_equal(len(loaded.names), len(names), "exports loaded")
    for i in range(len(names)):
        assert_equal(loaded.names[i], names[i], "export names")
    var reloaded = verify(loaded.bank, workers, "fresh bank")
    var again = publish(loaded.bank, loaded.core, loaded.decls, loaded.proofs, loaded.names, export_decls=_exported(loaded, decls, own))
    assert_equal(len(again.decl_bytes), len(lib.decl_bytes), "declarations republished")
    for i in range(len(lib.decl_bytes)):
        assert_equal(len(again.decl_bytes[i]), len(lib.decl_bytes[i]), "declaration bytes")
        for j in range(len(lib.decl_bytes[i])):
            assert_equal(again.decl_bytes[i][j], lib.decl_bytes[i][j], "declaration bytes")
    assert_equal(len(again.blocks), len(lib.blocks), "blocks")
    for j in range(len(lib.blocks)):
        assert_equal(again.blocks[j], lib.blocks[j], "blocks")
    return SliceReport(len(own), len(names), rows, reloaded, len(lib.file))


def _exported(loaded: Loaded, decls: List[UInt32], own: List[UInt32]) -> List[UInt32]:
    """Each export's declaration in the fresh bank: the loaded declaration at its source position."""
    var out = List[UInt32]()
    for d in decls:
        for j in range(len(own)):
            if own[j] == d:
                out.append(loaded.decls[j])
    return out^
