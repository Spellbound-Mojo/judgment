"""Convert OpenTheory articles through `termbank.dag` into one ST9 partition.

`_convert_main` streams each article, in the order given, in line-aligned
chunks of at most 4 MiB through `_Producer[_DagConstruction,
_DagWriterSink]` into one bank, which spills its cold rows to a private
file when asked. Two threads share the bank. The producer's thread
publishes after every chunk, spills, and every few chunks reclaims what
readers no longer hold. The checker's thread meanwhile runs the theory
pass over the newly published rows and checks them in parallel with the
chunk driver behind `_TheoryGate` on its own pool of `--workers`, and
submits the verdicts. The rows, and so the partition's bytes, depend on
the articles alone, not on the timing or the worker count (SG6). At the end it
publishes a library directory at `OUT` (ST7.1, ST7.2): one ST9 partition of
every declaration after the core and its manifest (library format 2.2)
(`_st9_library`), which `_st9_load_library` loads and rechecks.

The articles share one construction engine, so a later article sees the
constants and types an earlier one defined; each article starts with an
empty stack and dictionary. The first refusal, of the producer, the theory
pass or a chunk, ends the run with exit code 1. A producer refusal names
the article line of the failing step, which the producer's look-ahead
window carries per slot; a checker refusal names the row and the line
during which it was committed.

Progress lines report committed rows, rows per second, the resident set,
the spill file's bytes and the watermark's lag behind the committed rows.
Rows the checker has not verified stay resident, so the producer waits
after a chunk while that lag exceeds `--max-lag` (backpressure): a slow
checker slows the run instead of exhausting memory.
"""
from ._profiles import _profiled
from std.atomic import Atomic, Ordering
from std.memory import ArcPointer
from std.os import stat
from std.time import perf_counter_ns, sleep
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile
from fp.effects.async_runtime import run as run_io
from termbank import Budget
from std.collections import Array as InlineArray, Dict
from termbank.dag import DagBank, DagLimits, DagWriter, DeclId, PoolId, T_DECL
from judgment_shell import DependencyClass
from judgment_core import DagCheckView, RefusalKind, Scratch, ScratchLimits, check_theory
from ._opentheory_decode import _decode_article_chunk
from ._check_dag import _CheckReport, _DagChunkCheck, _TheoryGate, _check_rows
from ._check_driver import _CheckDriver
from ._construction_dag import _DagConstruction
from ._producer import _Hoist, _Producer, _ProducerLimits
from ._producer_dag import _DagWriterSink
from ._library_files import _Staged, _close, _file_hash, _open_root, _open_subdirectory, _rename_at, _sync, _write_temporary
from ._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE, PROFILE_NONE
from ._st9_bank import _St9Core, _st9_decide_theories, _st9_publish_bank
from .sources import Source
from ._theorem_names import _NameOverrides
from ._st9_library import (
    _St9Alias, _St9Base, _st9_adopt, _st9_base_aliases,
    _st9_write_publish_library,
)
from ._st9_import import _st9_import_all
from ._identity_types import Identity
from ._manifest import PROVEN
from .errors import StoreError, StoreErrorKind
from ._effects import _run_store_io

comptime _CHUNK_BYTES = 4194304
"""The decoder's largest chunk."""
comptime _LAG_ROW_BYTES: UInt64 = 128
"""Resident bytes per committed row awaiting the checker, as measured on the Isabelle article (RSS 4.8 → 11 GB over a
lag of 0.1M → 50M rows): `--memory-mib`'s default `--max-lag` budgets a quarter of the target at this rate."""
comptime _DEFAULT_MAX_LAG: UInt64 = 1 << 23
"""`--max-lag` without `--memory-mib`: 8M rows, about 1 GiB at `_LAG_ROW_BYTES`."""


comptime _USAGE = (
    "convert_dag --out DIR [--spill DIR] [--spill-every ROWS] [--hot-rows ROWS] [--memory-mib N] [--cache-mib N] [--workers N]"
    " [--reclaim-every ROUNDS] [--progress SECONDS] [--chunk-bytes N] [--name NAME] [--source P|R|S|T]... [--profile none|classical|isabelle] [--sub-bytes N] [--container-bytes N] [--base DIR [--base-version HASH] [--supersede SID]... [--withdraw SID]...] [--hoist FILE] [--names FILE] [--max-lag ROWS] [--table-bytes] [--partition-only] ARTICLE..."
)


struct _ConversionRequest(Movable):
    """One typed request shared by article import, library publication and the CLI."""

    var articles: List[String]
    var out: String
    var spill: String
    var spill_every: UInt64
    var hot_rows: UInt64
    """`--hot-rows`: the rows of the last this many sequence numbers stay resident when spilling (0: none)."""
    var cache_mib: UInt64
    var memory_mib: UInt64
    """`--memory-mib`: a memory target for the bank. The frame cache gets a quarter of it (at least `--cache-mib`),
    and the hot window adapts at each spill so that resident row columns stay within three eighths of it. The target
    is soft: columns grow between spills (`--spill-every`), and indexes, scratch and the producer are outside it."""
    var workers: Int
    var reclaim_every: Int
    var progress_ns: UInt64
    var max_lag: UInt64
    """`--max-lag ROWS`: after each chunk the producer waits while more committed rows than this await the checker, so
    that a lagging checker slows the run instead of growing the resident rows without bound (unverified rows are not
    spilled). 0, the default: a quarter of `--memory-mib` at 128 bytes a row, else `_DEFAULT_MAX_LAG`."""
    var chunk_bytes: Int
    """The largest chunk, at most 4 MiB; smaller chunks overlap production and checking more finely."""
    var name: String
    """The partition's and its theory's name."""
    var sources: List[String]
    """`--source PROVER|RELEASE|SESSION|THEORY` per article, in order: the provenance of its axioms."""
    var profile: Int
    """The library's profile, built after the core and before the articles (`_foundation_engine`)."""
    var sub_bytes: Int
    """The sub-partition limit (ST9.1's 2²⁴ unless lowered, as tests do to make several sub-partitions)."""
    var container_bytes: Int
    """A container limit below ST1.3's, for tests of cutting a sub-partition again; 0 for ST1.3's."""
    var base: String
    """`--base DIR`: a library whose current version this run extends (ST7.2): its statement layer is imported first
    and the new declarations are written as detached additions (ST9.1); empty for none."""
    var base_version: Optional[Identity]
    """`--base-version HASH`: the base's version to extend, `CURRENT` or an ancestor; publication is refused
    (`CONFLICT`) unless it is still `CURRENT`. None for `CURRENT`."""
    var supersede: List[Identity]
    """`--supersede SID`, repeatable: base statements this version provides anew (Rule L1)."""
    var withdraw: List[Identity]
    """`--withdraw SID`, repeatable: base statements this version withdraws (Rule L1)."""
    var names: String
    """`--names FILE`: the override table for theorem names (ST9.9); empty for none."""
    var hoist: String
    """`--hoist FILE`: the class relations to declare where the article completes their proofs (the pre-pass
    `scripts/store/hoist_relations.py`, one article only); empty for none."""
    var table_bytes: Bool
    """`--table-bytes`: report the bank's resident bytes per table and index at the end."""
    var quiet: Bool
    """No progress or publication report: for `LibraryChange.publish`, whose caller reports."""
    var partition_only: Bool
    """Write only the raw partition of every declaration into `OUT/parts`, without the library's provider rules or
    a manifest: for comparing runs (SG6) while those rules refuse a source."""

    def __init__(out self):
        self.articles = List[String]()
        self.out = String()
        self.spill = String()
        self.spill_every = 1 << 20
        self.hot_rows = 0
        self.cache_mib = 64
        self.memory_mib = 0
        self.workers = 4
        self.reclaim_every = 16
        self.progress_ns = 10_000_000_000
        self.max_lag = 0
        self.chunk_bytes = _CHUNK_BYTES
        self.name = String("article")
        self.partition_only = False
        self.profile = PROFILE_NONE
        self.sub_bytes = 1 << 24
        self.container_bytes = 0
        self.base = String()
        self.base_version = None
        self.supersede = List[Identity]()
        self.withdraw = List[Identity]()
        self.hoist = String()
        self.names = String()
        self.table_bytes = False
        self.quiet = False
        self.sources = List[String]()


def _parse(args: List[String]) raises -> _ConversionRequest:
    var o = _ConversionRequest()
    var i = 1
    while i < len(args):
        var a = args[i]
        if a == "--table-bytes":
            o.table_bytes = True
            i += 1
            continue
        if a == "--partition-only":
            o.partition_only = True
            i += 1
            continue
        if a.startswith("--"):
            if i + 1 >= len(args):
                raise Error(String("a value for ", a, "; usage: ", _USAGE))
            var v = args[i + 1]
            if a == "--out":
                o.out = v
            elif a == "--spill":
                o.spill = v
            elif a == "--spill-every":
                o.spill_every = UInt64(Int(v))
            elif a == "--hot-rows":
                o.hot_rows = UInt64(Int(v))
            elif a == "--cache-mib":
                o.cache_mib = UInt64(Int(v))
            elif a == "--memory-mib":
                o.memory_mib = UInt64(Int(v))
            elif a == "--workers":
                o.workers = Int(v)
            elif a == "--reclaim-every":
                o.reclaim_every = Int(v)
            elif a == "--source":
                o.sources.append(v)
            elif a == "--profile":
                if v == "none":
                    o.profile = PROFILE_NONE
                elif v == "classical":
                    o.profile = PROFILE_CLASSICAL
                elif v == "isabelle":
                    o.profile = PROFILE_ISABELLE
                else:
                    raise Error(String("unknown profile ", v, "; usage: ", _USAGE))
            elif a == "--base":
                o.base = v
            elif a == "--base-version":
                o.base_version = Optional(Identity.from_hex(v))
            elif a == "--supersede":
                o.supersede.append(Identity.from_hex(v))
            elif a == "--withdraw":
                o.withdraw.append(Identity.from_hex(v))
            elif a == "--hoist":
                o.hoist = v
            elif a == "--names":
                o.names = v
            elif a == "--sub-bytes":
                o.sub_bytes = Int(v)
            elif a == "--container-bytes":
                o.container_bytes = max(1, Int(v))
            elif a == "--name":
                o.name = v
            elif a == "--chunk-bytes":
                o.chunk_bytes = Int(v)
            elif a == "--max-lag":
                o.max_lag = UInt64(max(Int(v), 1))
            elif a == "--progress":
                o.progress_ns = UInt64(Int(v)) * 1_000_000_000
            else:
                raise Error(String("unknown flag ", a, "; usage: ", _USAGE))
            i += 2
        else:
            o.articles.append(a)
            i += 1
    _prepare_request(o)
    return o^


def _prepare_request(mut o: _ConversionRequest) raises:
    # Normalize before a bank, a worker or an output file is created, on every entry path.
    o.reclaim_every = max(1, o.reclaim_every)
    o.sub_bytes = max(1, o.sub_bytes)
    o.chunk_bytes = min(max(o.chunk_bytes, 1 << 10), _CHUNK_BYTES)
    if o.profile != PROFILE_NONE and o.profile != PROFILE_CLASSICAL and o.profile != PROFILE_ISABELLE:
        raise Error("unknown conversion profile")
    if not o.out or len(o.articles) == 0:
        raise Error("conversion requires an output directory and at least one article")


def _status_kib(field: StaticString) -> Int:
    """A `/proc/self/status` field in KiB; 0 when unavailable."""
    try:
        var text: String
        with open("/proc/self/status", "r") as f:
            text = f.read()
        for line in text.split("\n"):
            if line.startswith(field):
                var digits = String()
                for c in line.as_bytes():
                    if c >= 48 and c <= 57:
                        digits += chr(Int(c))
                return Int(digits)
    except:
        pass
    return 0


def _file_bytes(path: String) -> Int:
    if not path:
        return 0
    try:
        return Int(stat(path).st_size)
    except:
        return 0


struct _LineMap(Copyable, Movable):
    """One chunk's lines: the bank's sequence after each line, to name the line that committed a row."""

    var article: Int
    var first_line: Int
    var after: List[UInt64]

    def __init__(out self, article: Int, first_line: Int):
        self.article = article
        self.first_line = first_line
        self.after = List[UInt64]()


comptime _RUNNING = 0
comptime _PRODUCED = 1
"""The producer has published its last row, or refused (`producer_refusal`) and publishes no more."""
comptime _REFUSED = 2
"""A refusal: both threads stop."""


struct _Run(Movable):
    """The bank, its producer and the bookkeeping of one conversion, shared by the producer's and the checker's threads.

    The producer's thread alone uses the writer, the producer, the line maps,
    `spill` and `reclaim`; the checker's thread alone submits verdicts. The
    state word and the bank's atomics are all they read of each other while
    both run; the refusal fields are read only after both have finished.
    """

    var o: _ConversionRequest
    var bank: DagBank
    var w: ArcPointer[DagWriter]
    var core: _St9Core
    var producer: _Producer[_DagConstruction, _DagWriterSink]
    var maps: List[_LineMap]
    var spill_file: String
    var hot: UInt64
    """The hot window the next spill keeps: `--hot-rows`, or adapted to `--memory-mib`."""
    var max_lag: UInt64
    """The committed rows that may await the checker before the producer waits (`--max-lag`, resolved)."""
    var next_spill: UInt64
    var rounds: Int
    var t0: UInt64
    var last_progress: UInt64
    var state: ArcPointer[Atomic[Int]]
    var refusal: String
    """The first refusal's message, without its line."""
    var provenance: Dict[UInt32, Tuple[String, String]]
    """Each axiom's class name and source key, as the old reader records an article's assumption (section 4)."""
    var base: Optional[_St9Base]
    """`--base`'s loaded version: the new declarations are written as its next version."""
    var aliases: List[_St9Alias]
    """`--base`'s aliases (section 4), kept by the next version, then the names the articles' sources give their
    statements (ST6.5 version 6)."""
    var name_table: _NameOverrides
    """`--names`'s override table."""
    var ns: InlineArray[UInt64, 8]
    """Time per phase, in ns: decode, produce, publish (with spill and reclaim), theory pass, chunk checks, the
    checker's idle waits, the final publication, and the producer's waits for the checker (`--max-lag`)."""
    var refused_row: Optional[UInt64]
    """The refused row, when a check refused one: its line is found after both threads finish."""
    var producer_refusal: String
    """The producer's refusal, set before `PRODUCED`: reported only when no committed row is refused (G1)."""

    def __init__(out self, var o: _ConversionRequest) raises:
        var limits = DagLimits()
        limits.cache_bytes = max(o.cache_mib, o.memory_mib // 4) << 20
        self.spill_file = String(o.spill, "/convert_dag.spill") if o.spill else String()
        self.hot = UInt64.MAX if o.memory_mib > 0 else o.hot_rows
        if o.max_lag > 0:
            self.max_lag = o.max_lag
        elif o.memory_mib > 0:
            self.max_lag = max((o.memory_mib << 20) // 4 // _LAG_ROW_BYTES, UInt64(1 << 16))
        else:
            self.max_lag = _DEFAULT_MAX_LAG
        self.bank = DagBank(limits, self.spill_file)
        self.w = ArcPointer(self.bank.writer())
        self.core = _St9Core(self.bank, self.w[])
        var budget = Budget(UInt64.MAX)
        var engine = _profiled(self.bank, self.w, self.core, o.profile, budget)
        engine.conclusion_config.max_blocking_threads = o.workers
        self.base = None
        self.aliases = List[_St9Alias]()
        self.name_table = _NameOverrides()
        if o.names.byte_length() > 0:
            var data: List[UInt8]
            with open(o.names, "r") as f:
                data = f.read_bytes()
            var text: String
            try:
                text = String(from_utf8=Span(data))
            except:
                raise StoreError(StoreErrorKind.FORMAT, String("--names ", o.names, ": not UTF-8"))
            self.name_table = _NameOverrides.parse(text)
        if o.base.byte_length() > 0:
            # A later version: the base's statement layer is imported (trusted, no proof rows), after the profile; the
            # engine declares in a fresh segment over it and knows its names and providers. The new declarations
            # are written as detached additions (ST9.1).
            var imported = _st9_import_all(o.base, o.base_version, self.bank, self.w, self.core, budget)
            self.aliases = _st9_base_aliases(imported.manifest[])
            if imported.segment:
                engine.engine.resume(imported.segment.value()[0], UInt32(imported.segment.value()[1]), budget)
                engine.engine.close_segment()
            # A superseded statement's base provider is not adopted, so the article's proof of it is declared: a new
            # provider of a superseded axiom, or a theorem declared again with a new proof, with its provider's identity
            # and name (Rule L1 as amended, I4b).
            var superseded = List[UInt32]()
            for sid in o.supersede:
                for st in imported.manifest[].statements:
                    if st.identity == sid:
                        for i in range(len(imported.identities)):
                            if imported.identities[i] == st.provider.identity:
                                superseded.append(imported.decls[i])
            _st9_adopt(engine.engine, imported.decls, budget, superseded=superseded)
            self.base = Optional(_St9Base(imported.current, imported.manifest.copy(), [], [], imported=True))
        elif len(o.supersede) > 0 or len(o.withdraw) > 0 or o.base_version:
            raise Error("--base-version, --supersede and --withdraw edit a base: they need --base")
        var producer = _Producer[_DagConstruction, _DagWriterSink](
            engine^, _DagWriterSink(self.w), _ProducerLimits(1 << 16, 1 << 24, 1 << 24, 1 << 16)
        )
        if o.hoist:
            if len(o.articles) != 1:
                raise Error("--hoist needs exactly one article")
            producer.hoists = _read_hoists(o.hoist)
        self.producer = producer^
        self.next_spill = o.spill_every
        self.o = o^
        self.maps = List[_LineMap]()
        self.rounds = 0
        self.t0 = UInt64(perf_counter_ns())
        self.last_progress = self.t0
        self.ns = InlineArray[UInt64, 8](fill=0)
        self.state = ArcPointer(Atomic[Int](_RUNNING))
        self.refusal = String()
        self.refused_row = None
        self.producer_refusal = String()
        self.provenance = Dict[UInt32, Tuple[String, String]]()

    def stop(mut self, message: String, row: Optional[UInt64] = None):
        """Record the first refusal and stop both threads."""
        var expected = _RUNNING
        if self.state[].compare_exchange(expected, _REFUSED) or expected == _PRODUCED:
            self.state[].store[ordering=Ordering.RELEASE](_REFUSED)
            self.refusal = message
            self.refused_row = row

    def producer_failed(mut self, message: String):
        """The producer refuses: it publishes no more rows, and the checker checks every committed row first.

        The reported refusal is the one with the smallest article position, whichever thread finds it (G1): a row
        the producer committed precedes the command it refused, so a refused row wins over this refusal.
        """
        self.producer_refusal = message
        var expected = _RUNNING
        _ = self.state[].compare_exchange(expected, _PRODUCED)

    def stopped(self) -> Bool:
        return self.state[].load[ordering=Ordering.ACQUIRE]() == _REFUSED

    def where(self, row: UInt64) -> String:
        """The article line whose command committed `row`."""
        for m in self.maps:
            if len(m.after) == 0 or m.after[len(m.after) - 1] <= row:
                continue
            var lo = 0
            var hi = len(m.after) - 1
            while lo < hi:
                var mid = (lo + hi) // 2
                if m.after[mid] > row:
                    hi = mid
                else:
                    lo = mid + 1
            return String(self.o.articles[m.article], " line ", m.first_line + lo)
        if len(self.maps) == 0 or len(self.maps[0].after) == 0 or row < self.maps[0].after[0]:
            return String("the core prefix or the first line")
        return String("the end of the last article")

    def progress(mut self, force: Bool):
        if self.o.quiet:
            return
        var now = UInt64(perf_counter_ns())
        if not force and now - self.last_progress < self.o.progress_ns:
            return
        self.last_progress = now
        var rows = self.bank.committed()
        var seconds = Float64(now - self.t0) / 1e9
        print("rows", rows, "| rows/s", Int(Float64(rows) / max(seconds, 1e-9)), "| RSS", _status_kib("VmRSS:") // 1024, "MiB",
              "| spill", _file_bytes(self.spill_file) // 1048576, "MiB | watermark lag", rows - self.bank.watermark(),
              "| held", len(self.producer.instances), "| hoisted", self.hoisted_count(), "of",
              len(self.producer.hoist_outcomes))

    def hoisted_count(self) -> Int:
        """The hoist list entries reached so far that were declared there."""
        var n = 0
        for o in self.producer.hoist_outcomes:
            if o[1] == 0:
                n += 1
        return n

    # --- The producer's thread ------------------------------------------------

    def published(mut self) raises:
        """After a chunk: publish and tidy up, timed; report progress; wait while the checker lags more than
        `max_lag` rows; stop on a refusal."""
        var t = UInt64(perf_counter_ns())
        self.publish_rows()
        self.ns[2] += UInt64(perf_counter_ns()) - t
        self.progress(False)
        self.wait_for_checker()
        if self.stopped():
            raise Error("stopped")

    def wait_for_checker(mut self):
        """Backpressure: while more than `max_lag` committed rows await the checker, wait for it.

        Every committed row is published by now, and the checker needs no
        more from this thread to verify them (the theory pass and the chunk
        checks read only published rows; spilling and reclaiming are this
        thread's and done), so the wait ends when the checker catches up or
        stops the run. Only the timing changes: the rows, and so the bytes,
        are the same whatever the bound.
        """
        var t = UInt64(perf_counter_ns())
        while not self.stopped() and self.bank.committed() > self.bank.watermark() + self.max_lag:
            sleep(0.001)
            self.progress(False)
        self.ns[7] += UInt64(perf_counter_ns()) - t

    def publish_rows(mut self) raises:
        """Publish, drop line maps below the watermark, spill, reclaim."""
        _ = self.w[].publish()
        # Line maps wholly below the watermark name no row that can still be refused.
        var wm = self.bank.watermark()
        var keep = 0
        while keep < len(self.maps) - 1 and len(self.maps[keep].after) > 0 and self.maps[keep].after[len(self.maps[keep].after) - 1] <= wm:
            keep += 1
        if keep > 0:
            var rest = List[_LineMap]()
            for i in range(keep, len(self.maps)):
                rest.append(self.maps[i].copy())
            self.maps = rest^
        if self.spill_file and self.w[].sequence() >= self.next_spill:
            _ = self.w[].spill(self.hot)
            if self.o.memory_mib > 0:
                self.adapt_hot_window()
            self.next_spill = self.w[].sequence() + self.o.spill_every
        self.rounds += 1
        if self.rounds % self.o.reclaim_every == 0:
            self.bank.reclaim()  # on the writer's side (TD1.10)

    def adapt_hot_window(mut self) raises:
        """Scale the hot window so that the resident row columns fit three eighths of `--memory-mib`: down, and
        spill again at once, when they exceed it; up when they have room. The window never drops below 65,536 rows."""
        var by = self.bank.bytes_by_table()
        var cols: UInt64 = 0
        for t in range(13):
            cols += by[t]
        var target = (self.o.memory_mib << 20) * 3 // 8
        var h = min(self.hot, self.w[].sequence())
        if cols > target:
            self.hot = max(h * (target // 1024) // max(cols // 1024, 1), 65536)
            _ = self.w[].spill(self.hot)
        elif cols > 0 and h < self.w[].sequence():
            self.hot = min(h * (target // 1024) // max(cols // 1024, 1), self.w[].sequence())

    def failed_line(self, current: Int) -> Int:
        """The line of the step a producer refusal is about: a window slot's own line when a flush failed, else the current line."""
        return self.producer.failed_line if self.producer.failed_line > 0 else current

    def chunk(mut self, article: Int, first_line: Int, var text: String) raises -> Int:
        """Decode and run one chunk; returns its line count."""
        var b = Budget(UInt64.MAX)
        var t0 = UInt64(perf_counter_ns())
        var decoded = _decode_article_chunk(text^, 4096, _CHUNK_BYTES, b)
        var t1 = UInt64(perf_counter_ns())
        self.ns[0] += t1 - t0
        var bytes = decoded.text.as_bytes()
        var map = _LineMap(article, first_line)
        map.after.reserve(len(decoded.lines))
        for i in range(len(decoded.lines)):
            self.producer.source_line = first_line + i
            try:
                self.producer.line(bytes, decoded.lines[i], b)
            except e:
                self.producer_failed(String("the producer at ", self.o.articles[article], " line ", self.failed_line(first_line + i), ": ", e))
                raise Error("stopped")
            map.after.append(self.w[].sequence())
        self.ns[1] += UInt64(perf_counter_ns()) - t1
        self.maps.append(map^)
        return len(decoded.lines)

    def article(mut self, k: Int) raises:
        """Stream one article in line-aligned chunks of at most 4 MiB."""
        self.producer.begin_article()
        var line = 1
        var carry = List[UInt8]()
        with open(self.o.articles[k], "r") as f:
            while True:
                var more = f.read_bytes(self.o.chunk_bytes - len(carry))
                var eof = len(more) == 0
                var buf = carry^
                buf.extend(Span(more))
                if len(buf) == 0:
                    break
                var cut = len(buf)
                if not eof:
                    while cut > 0 and buf[cut - 1] != 10:
                        cut -= 1
                    if cut == 0:
                        self.producer_failed(String(self.o.articles[k], " line ", line, ": a line longer than the chunk"))
                        raise Error("stopped")
                elif buf[cut - 1] != 10:
                    buf.append(10)
                    cut += 1
                carry = List[UInt8](Span(buf)[cut:])
                line += self.chunk(k, line, String(unsafe_from_utf8=Span(buf)[:cut]))
                self.published()
                if eof:
                    break
        var b = Budget(UInt64.MAX)
        try:
            self.producer.finish(b)
        except e:
            self.producer_failed(String("the producer at ", self.o.articles[k], " line ", self.failed_line(line - 1), ": ", e))
            raise Error("stopped")
        if len(self.maps) > 0:
            self.maps[len(self.maps) - 1].after.append(self.w[].sequence())
        self.axiom_provenance(k)
        self.statement_names()
        self.published()

    def statement_names(mut self) raises:
        """The names the article's version-6 sources give their statements (ST9.9): the override table's, or the
        normalized long names, each an alias of the statement its provider states."""
        var view = self.w[].view()
        for entry in self.producer.named:
            var fields = List[String]()
            for n in entry.names:
                var bytes = List[UInt8]()
                view.append_bytes(PoolId(UInt32(n)), bytes)
                fields.append(String(unsafe_from_utf8=Span(bytes)))
            var name = self.name_table.name_of(fields)
            self.aliases.append(_St9Alias(name, UInt32(entry.declaration), Identity(InlineArray[UInt8, 32](fill=0)),
                                          List[String](), part=UInt32(entry.part), source=fields^))
        self.producer.named.clear()

    def axiom_provenance(mut self, k: Int) raises:
        """Record the provenance of each axiom article `k` declared first, as the old reader does: class `imported
        statement`, and the key of the pending `source` names, or of the article's source with `axiom.<n>`."""
        var base = List[String]()
        if k < len(self.o.sources):
            for field in self.o.sources[k].split("|"):
                base.append(String(field))
        for entry in self.producer.axiom_sources:
            var d = UInt32(entry.declaration)
            if d in self.provenance:
                continue
            var source: Source
            if len(entry.names) == 5:
                var fields = List[String]()
                var view = self.w[].view()
                for n in entry.names:
                    var bytes = List[UInt8]()
                    view.append_bytes(PoolId(UInt32(n)), bytes)
                    fields.append(String(unsafe_from_utf8=bytes))
                source = Source(fields[0], fields[1], fields[2], fields[3], fields[4])
            elif len(base) == 4:
                source = Source(base[0], base[1], base[2], base[3], String("axiom.", entry.count))
            else:
                continue  # no provenance: publishing the library refuses the axiom
            self.provenance[d] = (String(DependencyClass.IMPORTED_STATEMENT), source._key())
        self.producer.axiom_sources.clear()

    def produce(mut self):
        """The producer's thread: every article, then the state `PRODUCED`."""
        try:
            for k in range(len(self.o.articles)):
                self.article(k)
        except e:
            if String(e) != "stopped":
                self.producer_failed(String(e))
            return
        var expected = _RUNNING
        _ = self.state[].compare_exchange(expected, _PRODUCED)

    # --- The checker's thread -------------------------------------------------

    def check(mut self):
        """The checker's thread: the theory pass and the parallel chunk check over every published row, until the producer is done and every row is verified."""
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var idle = 0
        # A theory-pass refusal, submitted so that the gate lets the proof chunks below it run: a proof row refused
        # below it is reported instead (G1).
        var theory_refusal = String()
        var theory_row: Optional[UInt64] = None
        var checker: _CheckDriver[_DagChunkCheck]
        try:
            checker = _CheckDriver[_DagChunkCheck](DagCheckView(self.bank.check_view()), self.o.workers, self.bank.watermark())
        except e:
            self.stop(String("the checker: ", e))
            return
        try:
            while not self.stopped():
                # Read the state before the rows: `PRODUCED` is stored after the last publish.
                var produced = self.state[].load[ordering=Ordering.ACQUIRE]() == _PRODUCED
                var view = self.bank.check_view()
                var progressed = False
                if not theory_row and view.theory_mark() < view.top():
                    var t = UInt64(perf_counter_ns())
                    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
                    if tv.stop:
                        var r = tv.stop.value()
                        if r.kind == RefusalKind.UNREADY:
                            # A failed precondition decides nothing: its verdict is never submitted (KC1.12, item 7).
                            self.stop(String("the theory pass: ", r), r.row)
                            return
                        theory_refusal = String("the theory pass: ", r)
                        theory_row = r.row
                    var before = view.theory_mark()
                    _ = self.bank.submit(tv^.take())
                    self.ns[3] += UInt64(perf_counter_ns()) - t
                    progressed = self.bank.check_view().theory_mark() > before
                var top = self.bank.check_view().top()
                if self.bank.watermark() < top:
                    var before = self.bank.watermark()
                    var gate = _TheoryGate(self.bank.check_view())
                    var report: _CheckReport
                    try:
                        var t = UInt64(perf_counter_ns())
                        report = _check_rows(self.bank, checker, top, gate)
                        self.ns[4] += UInt64(perf_counter_ns()) - t
                    except e:
                        self.stop(String("the checker: ", e))
                        return
                    if len(report.refused) > 0:
                        var first = 0
                        for i in range(len(report.refused)):
                            if report.refused[i] < report.refused[first]:
                                first = i
                        # Every row below the first refused one passed; a theory refusal at or below it comes first.
                        if theory_row and theory_row.value() <= report.refused[first]:
                            self.stop(theory_refusal, theory_row)
                        else:
                            self.stop(String("a chunk: refusal code ", report.codes[first], " (", len(report.refused), " refused)"),
                                      report.refused[first])
                        return
                    progressed = progressed or self.bank.watermark() > before
                if theory_row and self.bank.watermark() >= theory_row.value():
                    self.stop(theory_refusal, theory_row)
                    return
                if produced and self.bank.watermark() == self.bank.committed():
                    if self.producer_refusal:
                        var message = self.producer_refusal.copy()
                        self.stop(message)
                    return
                if progressed:
                    idle = 0
                else:
                    idle += 1
                    if produced and idle > 2:
                        self.stop(String("rows left unverified from ", self.bank.watermark(), " to ", self.bank.committed()))
                        return
                    var t = UInt64(perf_counter_ns())
                    sleep(0.001)
                    self.ns[5] += UInt64(perf_counter_ns()) - t
        except e:
            self.stop(String("the checker: ", e))

    # --- Publication ------------------------------------------------------------

    def publish(mut self) raises -> String:
        """Write the library into `OUT`: its sub-partitions and manifest (ST7.2); returns `CURRENT`."""
        if self.o.partition_only:
            return self.raw_partition()
        # Publication streams: each sub-partition is installed as soon as it is encoded, then freed.
        print("publication: RSS", _status_kib("VmRSS:") // 1024, "MiB, peak so far", _status_kib("VmHWM:") // 1024, "MiB")
        var current = self.publish_library()
        return String(current)

    def publish_library(mut self) raises StoreError -> Identity:
        """Write and publish the library as `publish` does, reporting it; returns the new `CURRENT`."""
        var b = Budget(UInt64.MAX)
        var result = _st9_write_publish_library(self.o.out, self.bank, self.w, self.producer.engine.engine, self.core,
                                                self.o.name, self.provenance, b, sub_bytes=self.o.sub_bytes, base=self.base,
                                                container=self.o.container_bytes, supersede=self.o.supersede.copy(),
                                                withdraw=self.o.withdraw.copy(), aliases=self.aliases)
        var current = result[1]
        ref written = result[0]
        if self.o.quiet:
            return current
        print("library:", self.o.out, "| CURRENT", current, "|", written.count, "partitions,", written.bytes, "bytes,", written.rows,
              "rows |", written.declarations, "declarations,", written.providers, "providers,", written.exports,
              "exported theorems,", written.dropped, "restatements left out")
        if self.o.hoist:
            var declined = InlineArray[Int, 7](fill=0)
            for o in self.producer.hoist_outcomes:
                declined[Int(min(o[1], UInt64(6)))] += 1
            print("hoists:", len(self.producer.hoists), "listed,", len(self.producer.hoist_outcomes), "reached,", declined[0],
                  "declared | declined: class undeclared", declined[1], "| statement", declined[2], "| holds already",
                  declined[3], "| cycle", declined[4], "| coregularity", declined[5], "| key", declined[6])
        return current


    def raw_partition(mut self) raises -> String:
        """`--partition-only`: every declaration after the core, each `thm` result exported, into `OUT/parts`."""
        var view = self.bank.check_view()
        var own = List[UInt32]()
        for d in range(len(self.core.decls), Int(view.count[T_DECL]())):
            own.append(UInt32(d))
        var proofs = List[UInt32]()
        var decls = List[UInt32]()
        var names = List[String]()
        for i in range(len(self.producer.exports)):
            # The export names the proof concluding the declaration: the Proven's last operand.
            var d = DeclId(UInt32(self.producer.exports[i].declaration))
            proofs.append(view.decl_operand(d, Int(view.decl(d).ops_count) - 1))
            decls.append(d.index)
            var digits = String(i)
            var name = String("article.")
            for _ in range(10 - digits.byte_length()):
                name += "0"
            names.append(name + digits)
        var lib = _st9_publish_bank(self.bank, self.core, own, proofs, names, decls)
        var name = String(_file_hash(lib.file), ".jlp")
        var root = _open_root(self.o.out, True)
        var parts = _open_subdirectory(root, "parts", True).value()
        var temporary = String(".", name, ".tmp")
        var staged = _Staged()
        _write_temporary(parts, temporary, lib.file, staged)
        _rename_at(parts, temporary, name)
        _sync(parts, "parts")
        _close(parts, "parts")
        _close(root, self.o.out)
        print("partition:", self.o.out + "/parts/" + name, "|", len(lib.file), "bytes |", len(own), "declarations")
        return name


@fieldwise_init
struct _Finished(ImplicitlyCopyable, ThreadTransferable):
    var role: Int


struct _Job(Movable, OnceThunk, ThreadTransferable):
    """One of the two threads: 0 the producer, 1 the checker."""

    var role: Int
    var run: ArcPointer[_Run]
    comptime Out = _Finished
    comptime Error = Never

    def __init__(out self, role: Int, run: ArcPointer[_Run]):
        self.role = role
        self.run = run

    def call_once(deinit self) -> _Finished:
        if self.role == 0:
            self.run[].produce()
        else:
            self.run[].check()
        return _Finished(self.role)


@fieldwise_init
struct _Spawn(Movable, Unary):
    comptime Arg = _Job
    comptime Out = IO[_Finished, Never]
    comptime Error = Never

    def call(self, var job: _Job) -> IO[_Finished, Never]:
        return IO[_Finished, Never].blocking(job^)


def _print_table_bytes(bank: DagBank):
    """The bank's resident bytes by table group and by index (`bytes_by_table`), in MiB."""
    var names: List[String] = ["pool", "head", "node", "local", "context", "hset", "dset", "segment", "decl",
                               "theory", "proof", "fact", "answer", "log", "watermark", "-"]
    var by = bank.bytes_by_table()
    var total: UInt64 = 0
    var line = String("bytes by table (MiB):")
    for t in range(16):
        total += by[t] + by[16 + t]
        if by[t] + by[16 + t] == 0:
            continue
        line += String(" ", names[t], " ", by[t] >> 20)
        if by[16 + t] > 0:
            line += String("+", by[16 + t] >> 20, "i")
    print(line, "| total", total >> 20, "MiB")


def _run_conversion(var o: _ConversionRequest) raises -> ArcPointer[_Run]:
    """Produce and check the articles on two threads; the run is stopped when a row or the producer is refused."""
    _prepare_request(o)
    var run = ArcPointer(_Run(o^))
    var jobs = List[_Job]()
    jobs.append(_Job(0, run))
    jobs.append(_Job(1, run))
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    config.max_blocking_threads = 2
    config.blocking_pool = BlockingPool(max_workers=2, idle_timeout=config.blocking_idle_timeout)
    var outcome = run_io(par_traverse_n(2, jobs^, _Spawn()), config)
    if not outcome:
        raise Error("conversion workers ended without a result")
    var joined = outcome.take()
    try:
        _ = joined^.raise_on_err()
    except:
        raise Error("conversion workers failed to join")
    run[].progress(True)
    return run^


def _refusal(run: _Run) -> String:
    """A stopped run's refusal, with the refused row's table, index and article line when a row was refused."""
    var at = String()
    if run.refused_row:
        var row = run.refused_row.value()
        try:
            var located = run.bank.check_view().locate(row)
            at = String(" | row ", row, " (table ", located.table, ", index ", located.index, ") at ", run.where(row))
        except:
            at = String(" | row ", row)
    return run.refusal + at


def _convert_into(var request: _ConversionRequest) raises StoreError -> Identity:
    """Synchronous host for the same owned conversion action used by Store APIs."""
    return _run_store_io(_convert_into_io(request^))


def _convert_into_io(var request: _ConversionRequest) -> IO[Identity, StoreError]:
    return IO[Identity, StoreError].blocking(_ConvertLibrary(request^))


@fieldwise_init
struct _ConvertLibrary(OnceThunk):
    var request: _ConversionRequest
    comptime Out = Identity
    comptime Error = StoreError

    def call_once(deinit self) raises StoreError -> Identity:
        return _convert_into_run(self.request^)


def _convert_into_run(var o: _ConversionRequest) raises StoreError -> Identity:
    """Check articles and publish their library from a typed request.

    The CLI parses its arguments separately; library callers never serialize options as argv.

    Raises:
        StoreError: `LIBRARY` for an invalid request or refused setup, `KERNEL` for a refused row or article, and
            publication errors, including `CONFLICT` when the requested base version is no longer current.
    """
    o.quiet = True
    var run: ArcPointer[_Run]
    try:
        run = _run_conversion(o^)
    except e:
        raise StoreError(StoreErrorKind.LIBRARY, String("the conversion: ", e))
    if run[].stopped():
        raise StoreError(StoreErrorKind.KERNEL, _refusal(run[]))
    return run[].publish_library()


def _convert_main(args: List[String]) -> Int:
    """Run the conversion that `args` (argv) describes; returns the exit code: 0, 1 on a refusal, 2 on a usage error."""
    return _convert_outcome(args)[0]


def _convert_outcome(args: List[String]) -> Tuple[Int, String]:
    """Run parsing, input, checking and publication inside one owned IO boundary."""
    try:
        return _run_store_io(IO[Tuple[Int, String], StoreError].blocking(_ConvertCommand(args.copy())))
    except e:
        print("REFUSED:", e)
        return (1, String(e))


@fieldwise_init
struct _ConvertCommand(OnceThunk):
    var args: List[String]
    comptime Out = Tuple[Int, String]
    comptime Error = Never

    def call_once(deinit self) -> Tuple[Int, String]:
        return _convert_outcome_run(self.args)


def _convert_outcome_run(args: List[String]) -> Tuple[Int, String]:
    """`_convert_main`'s exit code, and the refusal's text when it is 1 (its error kind first), for tests."""
    var o: _ConversionRequest
    try:
        o = _parse(args)
    except e:
        print(e)
        return (2, String(e))
    try:
        var run = _run_conversion(o^)
        if run[].stopped():
            var refusal = _refusal(run[])
            print("REFUSED:", refusal)
            return (1, refusal)
        var tp = UInt64(perf_counter_ns())
        _ = run[].publish()
        run[].ns[6] = UInt64(perf_counter_ns()) - tp
        var labels: List[String] = ["decode", "produce", "publish+spill+reclaim", "theory pass", "chunk checks",
                                    "checker idle", "final publication", "producer waited (max lag " + String(run[].max_lag) + ")"]
        var line = String("time (s):")
        for i in range(8):
            line += String(" ", labels[i], " ", Float64(run[].ns[i] // 1_000_000) / 1000.0, ";")
        print(line)
        print("verified", run[].bank.watermark(), "rows; peak RSS", _status_kib("VmHWM:") // 1024, "MiB; spill misses",
              run[].bank.spill_misses())
        if run[].o.memory_mib > 0:
            print("hot window at the end:", run[].hot, "rows")
        if run[].o.table_bytes:
            _print_table_bytes(run[].bank)
        return (0, String())
    except e:
        print("REFUSED:", e)
        return (1, String(e))


def _read_hoists(path: String) raises -> Dict[Int, _Hoist]:
    """Read a hoist list (`scripts/store/hoist_relations.py`): per line the proof's last `def` line, its dictionary key, and
    the subclass and superclass names, tab-separated. The file's hash goes into the run log."""
    var data: List[UInt8]
    with open(path, "r") as f:
        data = f.read_bytes()
    var out = Dict[Int, _Hoist]()
    var text = String(unsafe_from_utf8=Span(data))
    # Split on newlines only: `splitlines` also splits at a tab.
    for line in text.split("\n"):
        if line.byte_length() == 0:
            continue
        var fields = line.split("\t")
        if len(fields) != 4:
            raise Error(String("a hoist list line needs four fields: ", line))
        out[Int(fields[0])] = _Hoist(Int(fields[1]), List[UInt8](String(fields[2]).as_bytes()), List[UInt8](String(fields[3]).as_bytes()))
    print("hoist list:", path, "| hash", _file_hash(Span(data)), "|", len(out), "relations")
    return out^
