"""Reference-check every row of one converted article (P3.4, G16): `reference_rows OUTDIR EMPTY_ARTICLE ARTICLE`.

The article is converted with the classical profile (as the dual run's `classical` column) into `OUTDIR/article`,
its library loaded back (`_st9_load_library`), and `reference_check` run on every proof row above the profile's own,
whose count `EMPTY_ARTICLE` (a header-only article, converted into `OUTDIR/empty`) gives. One line per verdict:

    ROWS n        (sequent and declaration rows)
    ND n          (natural-deduction rows the producer emits, not checked)
    ACCEPTED n
    REFUSED <rule> <proof row>
    UNSUPPORTED <rule> | <reason>
    PROVENS n     (Proven declarations above the profile's, checked by `reference_proven`: K and its parameters)
    REFUSED Proven <declaration>
    UNSUPPORTED Proven | <reason>

`reference_rows --library DIR PROFILE [WORKERS [SPILL [HOT_ROWS [CACHE_MIB]]]]` checks a library that is already written (such as the full
article's): it loads `DIR` over `PROFILE` (`none`, `classical` or `isabelle`) with `WORKERS` check workers (default 8), out of core when `SPILL` names a directory (as `st9_recheck --spill`;
hot rows 2,200,000 and a 2,048 MiB cache by default),
reference-checks every sequent and declaration row, profile rows included, on the same `WORKERS` threads
(`store.support.library_rows`: fixed chunks on Store's check driver), and prints the counts, then the `REFUSED`
lines by proof row and the `UNSUPPORTED` lines sorted, whatever the worker count; a progress line goes to stderr
about every 5,000,000 rows and at least once a minute. Each chunk's rows share one `ReferenceChecker` (one arena
and its memos, the bank's plainness established once), whose verdicts are `reference_check`'s. `--every N` judges
only the rows whose proof index is a multiple of N (a deterministic sample, reported as `SAMPLE every N`).
`--compare`, in either mode, runs the batch checker and `reference_check` on each row instead and prints `SAME n` and a
`MISMATCH <rule> <row> | batch: … | row: …` line for any difference, and compares the
batch checker's `proven` on each `Proven` with the kernel's verdict, which is acceptance: loading the library rechecks
it (Algorithm L-5), so every declaration of the view passed the kernel's theory pass
(`MISMATCH Proven <declaration> | reference: … | kernel: accepted`). It adds

    LOAD seconds
    CHECK seconds rows/s
    PEAK_RSS MiB

`--audit` in article mode combines the ordinary verdict report and the batch comparison. It converts and loads
each input once and calls each of the fresh and cached reference checkers once per row. It retains the ordinary
`reference_proven` checks as well as the cached checker's comparison with the kernel for Proven declarations.
`tests/store/dual_run/test_reference_rows.py` runs this audit over the accepted articles and pins the
`UNSUPPORTED` lines. Exit 0 when the article converted and every row was decided or raised, 2 on a usage error, 3
when the article did not convert.
"""
from std.collections import Dict
from std.sys import argv, exit
from std.time import perf_counter_ns
from termbank import Budget
from termbank.dag import DECL_PROVEN, DagView, DeclId, ProofId, T_DECL, T_PROOF
from judgment_core.testing.reference_checker import ReferenceChecker, reference_check, reference_proven
from judgment_store._convert_dag import _convert_main, _status_kib
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE
from judgment_store._st9_library import _FoundationProfile, _NoProfile, _st9_load_library
from store.support.library_rows import RowJudge, RowVerdicts, judge_library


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


def _proofs(path: String, article: String) raises -> Tuple[Int, Int]:
    # Convert `article` into `out` and load it back; its proof and declaration counts.
    var args: List[String] = ["convert_dag", "--out", path, "--profile", "classical", "--source",
                              "reference-rows|1|corpus|article", article]
    if _convert_main(args) != 0:
        return (-1, -1)
    var b = Budget(UInt64.MAX)
    var lib = _st9_load_library(path, 2, _FoundationProfile(PROFILE_CLASSICAL), b)
    var v = lib.bank.check_view()
    return (Int(v.count[T_PROOF]()), Int(v.count[T_DECL]()))


def _check_provens(v: DagView, base: Int, compare: Bool, audit: Bool = False) raises:
    # `reference_proven` on every Proven declaration at or above `base` (7.7, 7.8); with `compare`, the batch
    # checker's `proven` against the kernel's verdict: the loaded library was rechecked, so the kernel accepted each.
    var checker = ReferenceChecker(v)
    var n = 0
    var same = 0
    var unsupported = Dict[String, Int]()
    for i in range(base, Int(v.count[T_DECL]())):
        var d = DeclId(UInt32(i))
        if v.decl_kind(d) != DECL_PROVEN:
            continue
        n += 1
        if compare:
            var mine = _proven_outcome(checker, d)
            if mine == "accepted":
                same += 1
            else:
                print("MISMATCH Proven", i, "| reference:", mine, "| kernel: accepted")
            if not audit:
                continue
        try:
            if not reference_proven(v, d):
                print("REFUSED Proven", i)
        except e:
            var key = String("Proven | ", String(e))
            unsupported[key] = unsupported.get(key, 0) + 1
    print("PROVENS", n)
    if compare:
        print("SAME_PROVENS", same)
    for e in unsupported.items():
        for _ in range(e.value):
            print("UNSUPPORTED", e.key)


def _proven_outcome(mut checker: ReferenceChecker, d: DeclId) -> String:
    try:
        return String("accepted") if checker.proven(d) else String("refused")
    except e:
        return String("raised ", e)


def _check_all(v: DagView, base: Int) raises -> Int:
    # Reference-check every sequent and declaration row at or above proof row `base`; the rows decided or raised.
    var n = Int(v.count[T_PROOF]())
    var accepted = 0
    var nd = 0
    var unsupported = Dict[String, Int]()
    for i in range(base, n):
        var p = ProofId(UInt32(i))
        var r = v.proof_rule(p)
        if r >= 0x40:
            # A natural-deduction row the producer emits (authoring rules): not a sequent row.
            nd += 1
            continue
        try:
            if reference_check(v, p):
                accepted += 1
            else:
                print("REFUSED", _rule(r), i)
        except e:
            var key = String(_rule(r), " | ", String(e))
            unsupported[key] = unsupported.get(key, 0) + 1
    print("ROWS", n - base - nd)
    print("ND", nd)
    print("ACCEPTED", accepted)
    for e in unsupported.items():
        for _ in range(e.value):
            print("UNSUPPORTED", e.key)
    return n - base - nd


def _verdict(r: UInt8, row: UInt32, mut out: RowVerdicts, mut checker: ReferenceChecker):
    try:
        if checker.check(ProofId(row)):
            out.accepted += 1
        else:
            out.refused.append(String("REFUSED ", _rule(r), " ", row))
    except e:
        out.unsupported.append(String(_rule(r), " | ", String(e)))


def _rule_of(view: DagView, row: UInt32, mut out: RowVerdicts) -> Optional[UInt8]:
    # The row's rule, or None for a natural-deduction row (counted) or an unreadable one (unsupported).
    var r: UInt8
    try:
        r = view.proof_rule(ProofId(row))
    except e:
        out.unsupported.append(String("proof_rule | ", e))
        return None
    if r >= 0x40:
        out.nd += 1
        return None
    out.rows += 1
    return r


struct _Reference(RowJudge):
    # Proof rows through one `ReferenceChecker` per chunk: `reference_check`'s verdicts, sharing the arena.
    var checker: ReferenceChecker

    def __init__(out self, view: DagView):
        self.checker = ReferenceChecker(view)

    def judge(mut self, view: DagView, seq: UInt64, row: UInt32, mut out: RowVerdicts):
        var r = _rule_of(view, row, out)
        if r:
            _verdict(r.value(), row, out, self.checker)


def _outcome(view: DagView, row: ProofId) -> String:
    try:
        return String("accepted") if reference_check(view, row) else String("refused")
    except e:
        return String("raised ", e)


def _batch_outcome(mut checker: ReferenceChecker, row: ProofId) -> String:
    try:
        return String("accepted") if checker.check(row) else String("refused")
    except e:
        return String("raised ", e)


struct _Compare(RowJudge):
    # `--compare`: the batch checker against `reference_check`, row by row; a difference is a MISMATCH line.
    var checker: ReferenceChecker
    var audit: Bool
    var reference_accepted: Int

    def __init__(out self, view: DagView):
        self.checker = ReferenceChecker(view)
        self.audit = False
        self.reference_accepted = 0

    def judge(mut self, view: DagView, seq: UInt64, row: UInt32, mut out: RowVerdicts):
        var r = _rule_of(view, row, out)
        if not r:
            return
        var batch = _batch_outcome(self.checker, ProofId(row))
        var single = _outcome(view, ProofId(row))
        if batch == single:
            out.accepted += 1
        else:
            out.refused.append(String("MISMATCH ", _rule(r.value()), " ", row, " | batch: ", batch, " | row: ", single))
        if self.audit:
            if single == "accepted":
                self.reference_accepted += 1
            elif single == "refused":
                out.refused.append(String("REFUSED ", _rule(r.value()), " ", row))
            else:
                out.unsupported.append(String(_rule(r.value()), " | ", single[byte=7:]))


def _flags(mut args: List[String]) raises -> Tuple[Int, Bool, Bool]:
    # Mode switches are removed from the positional arguments.
    var every = 1
    var compare = False
    var audit = False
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
        if args[i] == "--compare":
            compare = True
            i += 1
            continue
        if args[i] == "--audit":
            audit = True
            compare = True
            i += 1
            continue
        kept.append(args[i])
        i += 1
    args = kept^
    return (every, compare, audit)


def _library(args: List[String], every: Int, compare: Bool) raises:
    # A written library: load it over its profile, check every row, report time and peak RSS.
    var name = args[3]
    if name != "none" and name != "classical" and name != "isabelle":
        print("usage: reference_rows --library DIR none|classical|isabelle [WORKERS [SPILL [HOT_ROWS [CACHE_MIB]]]] [--every N] [--compare]")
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
        _timed(lib.bank.check_view(), t0, workers, every, compare)
    else:
        var profile = PROFILE_CLASSICAL if name == "classical" else PROFILE_ISABELLE
        var lib = _st9_load_library(args[2], workers, _FoundationProfile(profile), b, spill=spill, hot_rows=hot, cache_mib=mib)
        _timed(lib.bank.check_view(), t0, workers, every, compare)


def _timed(v: DagView, t0: Int, workers: Int, every: Int, compare: Bool) raises:
    var t1 = perf_counter_ns()
    print("LOAD", Float64(t1 - t0) / 1e9)
    # Every row, in parallel over WORKERS threads; the lines do not depend on the worker count.
    var got = judge_library[_Compare](v, workers, every) if compare else judge_library[_Reference](v, workers, every)
    if every > 1:
        print("SAMPLE every", every)
    if compare:
        print("SAME", got.accepted)
    print("ROWS", got.rows)
    print("ND", got.nd)
    if not compare:
        print("ACCEPTED", got.accepted)
    for line in got.refused:
        print(line)
    for e in got.unsupported_sorted():
        for _ in range(e[1]):
            print("UNSUPPORTED", e[0])
    _check_provens(v, 0, compare)
    var rows = got.rows
    var t2 = perf_counter_ns()
    var s = Float64(t2 - t1) / 1e9
    print("CHECK", s, Float64(rows) / s if s > 0 else 0.0)
    print("PEAK_RSS", _status_kib("VmHWM:") // 1024)


def main() raises:
    var args = List[String]()
    for a in argv():
        args.append(String(a))
    var flags = _flags(args)
    if len(args) >= 4 and args[1] == "--library":
        if flags[2]:
            print("--audit requires article mode")
            exit(2)
        _library(args, flags[0], flags[1])
        return
    if len(args) != 4:
        print("usage: reference_rows OUTDIR EMPTY_ARTICLE ARTICLE")
        exit(2)
    var counts = _proofs(String(args[1], "/empty"), args[2])
    var base = counts[0]
    if base < 0:
        print("NOT CONVERTED", args[2])
        exit(3)
    var out = String(args[1], "/article")
    var argv2: List[String] = ["convert_dag", "--out", out, "--profile", "classical", "--source",
                               "reference-rows|1|corpus|article", args[3]]
    if _convert_main(argv2) != 0:
        print("NOT CONVERTED", args[3])
        exit(3)
    var b = Budget(UInt64.MAX)
    var lib = _st9_load_library(out, 2, _FoundationProfile(PROFILE_CLASSICAL), b)
    if flags[1]:
        _compare_all(lib.bank.check_view(), base, flags[2])
        _check_provens(lib.bank.check_view(), counts[1], True, flags[2])
        return
    _ = _check_all(lib.bank.check_view(), base)
    _check_provens(lib.bank.check_view(), counts[1], False)


def _compare_all(v: DagView, base: Int, audit: Bool = False) raises:
    # `--compare` on a corpus article: one batch checker over its rows, in order, against `reference_check`.
    var j = _Compare(v)
    j.audit = audit
    var out = RowVerdicts()
    for i in range(base, Int(v.count[T_PROOF]())):
        j.judge(v, 0, UInt32(i), out)
    print("ROWS", out.rows)
    print("SAME", out.accepted)
    if audit:
        print("ND", out.nd)
        print("ACCEPTED", j.reference_accepted)
    for line in out.refused:
        print(line)
    for entry in out.unsupported_sorted():
        for _ in range(entry[1]):
            print("UNSUPPORTED", entry[0])
