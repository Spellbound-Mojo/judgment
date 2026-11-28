"""Expand every row of one article and judge each macro (KC1.14, Obligation BR-O; G16):
`br_rows OUTDIR EMPTY_ARTICLE ARTICLE`.

Two banks are read. `LIBRARY`: the article converted with the classical profile into `OUTDIR/article` and loaded
back, as `reference_rows` does, its rows above the profile's own (whose count `EMPTY_ARTICLE` gives). `PRODUCED`: the
bank the producer writes for the article, every row (as `test_br_expand` builds it), which keeps the rows a library
leaves out. For every sequent and declaration row, `br_expand` writes its macro (sequents page, Definition Q-13) and
`br_verdict` judges it independently: every step, the final `E(s) ⊩ φ`, the records and the bound. One line per
verdict, each prefixed by its bank:

    <BANK> ROWS n        (sequent and declaration rows)
    <BANK> ND n          (natural-deduction rows, which are their own derivations)
    <BANK> ACCEPTED n
    <BANK> STEPS n       (rule instances over the accepted macros)
    <BANK> REFUSED <rule> <proof row> | <reason>
    <BANK> UNSUPPORTED <rule> | <reason>
    PRODUCED SKIPPED | <reason>   (an article the producer cannot write without the classical profile)

`br_rows --library DIR PROFILE [WORKERS [SPILL [HOT_ROWS [CACHE_MIB]]]]` judges a library that is already written (such as the full article's):
it loads `DIR` over `PROFILE` (`none`, `classical` or `isabelle`) with `WORKERS` check workers (default 8), out of core when `SPILL` names a directory (as `st9_recheck --spill`;
hot rows 2,200,000 and a 2,048 MiB cache by default), then
judges every sequent and declaration row, profile rows included, under the bank tag `LIBRARY`, on the same
`WORKERS` threads (`store.support.library_rows`), with the counts first, then the `REFUSED` lines by proof row and the
`UNSUPPORTED` lines sorted, whatever the worker count (a progress line goes to stderr about every 5,000,000 rows and at
least once a minute). The bank's plainness is established once per chunk, not once per row; each verdict keeps its
own arena, since a macro's fresh locals reuse serials from row to row. `--every N` judges only the rows whose proof
index is a multiple of N (`LIBRARY SAMPLE every N`). It reports

    LOAD seconds
    JUDGE seconds rows/s
    PEAK_RSS MiB

A refused macro is followed by its dump. `tests/store/dual_run/test_br_rows.py` runs it over the dual run's accepted
articles. Exit 0 when the article converted and every row was decided or raised, 2 on a usage error, 3 when the
article did not convert.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.sys import argv, exit
from std.time import perf_counter_ns
from termbank import Budget
from termbank.dag import DagBank, DagView, ProofId, T_PROOF
from judgment_core.checker.dag_view import DagCheckView
from judgment_core.checker_scratch import ScratchLimits
from judgment_core.testing.br_expand import br_expand
from judgment_core.testing.br_format import dump
from judgment_core.testing.br_reference import br_verdict
from judgment_core.testing.reference_checker import reference_plain
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._construction_dag import _DagConstruction
from judgment_store._convert_dag import _convert_main, _status_kib
from judgment_store._st9_library import _NoProfile
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._st9_library import _FoundationProfile, _st9_load_library
from store.support.library_rows import RowJudge, RowVerdicts, judge_library
from store.support.st9_bank import Core


def _rule(r: UInt8) -> String:
    var names: List[String] = ["refl", "sym", "trans", "appThm", "absThm", "betaConv", "assume", "eqMp",
                               "deductAntisym", "proveHyp", "inst"]
    if Int(r) < len(names):
        return names[Int(r)]
    var decls: List[String] = ["axiom", "thm", "defineConst", "defineConstList", "defineTypeOp", "defineSortedTypeOp",
                               "defineInstance", "ofClass", "instance", "classRelation"]
    if r >= 0x10 and Int(r) - 0x10 < len(decls):
        return decls[Int(r) - 0x10]
    if r == 0x20:
        return "lift"
    return String("kind", Int(r))


def _proofs(path: String, article: String) raises -> Int:
    var args: List[String] = ["convert_dag", "--out", path, "--profile", "classical", "--source",
                              "br-rows|1|corpus|article", article]
    if _convert_main(args) != 0:
        return -1
    var b = Budget(UInt64.MAX)
    var lib = _st9_load_library(path, 2, _FoundationProfile(PROFILE_CLASSICAL), b)
    return Int(lib.bank.check_view().count[T_PROOF]())


def _judge_all(v: DagView, base: Int, tag: String) raises -> Int:
    # Expand and judge every sequent and declaration row at or above proof row `base`.
    var rows = 0
    var nd = 0
    var accepted = 0
    var steps = 0
    var unsupported = Dict[String, Int]()
    for seq in range(Int(v.top())):
        var where = v.locate(UInt64(seq))
        if where.table != T_PROOF or Int(where.index) < base:
            continue
        var r = v.proof_rule(ProofId(where.index))
        if r >= 0x40:
            nd += 1
            continue
        rows += 1
        try:
            var got = br_expand(DagCheckView(v), UInt64(seq))
            if not got:
                print(tag, "REFUSED", _rule(r), where.index, "| br_expand gave no macro")
                continue
            var m = got.take()
            var why = br_verdict(v, m)
            if why.byte_length() == 0:
                accepted += 1
                steps += len(m.steps)
            else:
                print(tag, "REFUSED", _rule(r), where.index, "|", why)
                print(dump(m))
        except e:
            var key = String(_rule(r), " | ", String(e))
            unsupported[key] = unsupported.get(key, 0) + 1
    print(tag, "ROWS", rows)
    print(tag, "ND", nd)
    print(tag, "ACCEPTED", accepted)
    print(tag, "STEPS", steps)
    for e in unsupported.items():
        for _ in range(e.value):
            print(tag, "UNSUPPORTED", e.key)
    return rows


def _produced(path: String) raises:
    # The bank the producer writes for an article, every row of it.
    var text: String
    with open(path, "r") as f:
        text = f.read()
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    _ = core
    var budget = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w),
                                                               _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
    var chunk = _decode_article_chunk(text, 1 << 20, 1 << 20, budget)
    _produce_chunk(producer, chunk.text, chunk.lines, budget)
    producer.finish(budget)
    _ = _judge_all(w[].view(), 0, "PRODUCED")


struct _Bridge(RowJudge):
    # Proof rows expanded and judged, as `_judge_all` decides them; the bank's plainness is established once per chunk
    # (`reference_plain`), not once per row. A macro's fresh locals reuse serials from row to row, so each verdict
    # keeps its own arena.
    var plain: Bool

    def __init__(out self, view: DagView):
        try:
            reference_plain(view)
            self.plain = True
        except:
            # Not plain: each row raises the same UNSUPPORTED as before.
            self.plain = False

    def judge(mut self, view: DagView, seq: UInt64, row: UInt32, mut out: RowVerdicts):
        var r: UInt8
        try:
            r = view.proof_rule(ProofId(row))
        except e:
            out.unsupported.append(String("proof_rule | ", e))
            return
        if r >= 0x40:
            out.nd += 1
            return
        out.rows += 1
        try:
            var got = br_expand(DagCheckView(view), seq)
            if not got:
                out.refused.append(String("LIBRARY REFUSED ", _rule(r), " ", row, " | br_expand gave no macro"))
                return
            var m = got.take()
            var why = br_verdict(view, m, self.plain)
            if why.byte_length() == 0:
                out.accepted += 1
                out.steps += len(m.steps)
            else:
                out.refused.append(String("LIBRARY REFUSED ", _rule(r), " ", row, " | ", why, "\n", dump(m)))
        except e:
            out.unsupported.append(String(_rule(r), " | ", String(e)))


def _every(mut args: List[String]) raises -> Int:
    # `--every N`, anywhere: removed from `args`.
    var every = 1
    var kept = List[String]()
    var i = 0
    while i < len(args):
        if args[i] == "--every" and i + 1 < len(args):
            every = Int(args[i + 1])
            if every < 1:
                print("--every takes a positive number")
                exit(2)
            i += 2
            continue
        kept.append(args[i])
        i += 1
    args = kept^
    return every


def _library(args: List[String], every: Int) raises:
    # A written library: load it over its profile, judge every row, report time and peak RSS.
    var name = args[3]
    if name != "none" and name != "classical" and name != "isabelle":
        print("usage: br_rows --library DIR none|classical|isabelle [WORKERS [SPILL [HOT_ROWS [CACHE_MIB]]]] [--every N]")
        exit(2)
    var workers = Int(args[4]) if len(args) > 4 else 8
    # Out of core (as st9_recheck --spill): verified rows spill to a private file in SPILL.
    var spill = args[5] if len(args) > 5 else String()
    var hot = UInt64(Int(args[6])) if len(args) > 6 else UInt64(2200000)
    var mib = UInt64(Int(args[7])) if len(args) > 7 else UInt64(2048)
    var b = Budget(UInt64.MAX)
    var t0 = perf_counter_ns()
    if name == "none":
        var lib = _st9_load_library(args[2], workers, _NoProfile(), b, spill=spill, hot_rows=hot, cache_mib=mib)
        _timed(lib.bank.check_view(), t0, workers, every)
    else:
        var profile = PROFILE_CLASSICAL if name == "classical" else PROFILE_ISABELLE
        var lib = _st9_load_library(args[2], workers, _FoundationProfile(profile), b, spill=spill, hot_rows=hot, cache_mib=mib)
        _timed(lib.bank.check_view(), t0, workers, every)


def _timed(v: DagView, t0: Int, workers: Int, every: Int) raises:
    var t1 = perf_counter_ns()
    print("LOAD", Float64(t1 - t0) / 1e9)
    # Every row, in parallel over WORKERS threads; the lines do not depend on the worker count.
    var got = judge_library[_Bridge](v, workers, every)
    if every > 1:
        print("LIBRARY SAMPLE every", every)
    print("LIBRARY ROWS", got.rows)
    print("LIBRARY ND", got.nd)
    print("LIBRARY ACCEPTED", got.accepted)
    print("LIBRARY STEPS", got.steps)
    for line in got.refused:
        print(line)
    for e in got.unsupported_sorted():
        for _ in range(e[1]):
            print("LIBRARY UNSUPPORTED", e[0])
    var rows = got.rows
    var t2 = perf_counter_ns()
    var s = Float64(t2 - t1) / 1e9
    print("JUDGE", s, Float64(rows) / s if s > 0 else 0.0)
    print("PEAK_RSS", _status_kib("VmHWM:") // 1024)


def main() raises:
    var args = List[String]()
    for a in argv():
        args.append(String(a))
    var every = _every(args)
    if len(args) >= 4 and args[1] == "--library":
        _library(args, every)
        return
    if len(args) != 4:
        print("usage: br_rows OUTDIR EMPTY_ARTICLE ARTICLE")
        exit(2)
    var base = _proofs(String(args[1], "/empty"), args[2])
    if base < 0:
        print("NOT CONVERTED", args[2])
        exit(3)
    var out = String(args[1], "/article")
    var argv2: List[String] = ["convert_dag", "--out", out, "--profile", "classical", "--source",
                               "br-rows|1|corpus|article", args[3]]
    if _convert_main(argv2) != 0:
        print("NOT CONVERTED", args[3])
        exit(3)
    var b = Budget(UInt64.MAX)
    var lib = _st9_load_library(out, 2, _FoundationProfile(PROFILE_CLASSICAL), b)
    _ = _judge_all(lib.bank.check_view(), base, "LIBRARY")
    try:
        _produced(args[3])
    except e:
        # The producer alone, without the profile the converter loads, cannot write every article.
        print("PRODUCED SKIPPED |", String(e))
