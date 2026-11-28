"""Load a published ST9 library and recheck it (P4.3): `pixi run st9-recheck -- [--workers N] [--profile P] [--spill DIR] LIBRARY`.

The library's `CURRENT` version is loaded into a fresh bank over the core
prefix and the profile it was written over (`--profile none|classical|isabelle`,
as `convert_dag`'s), and every row is rechecked on `--workers` (default 4)
(`_st9_load_library`, Algorithm L-5 for format 2.2). It prints the verdict, the
version, the declarations, providers and exports loaded, the rows verified
and the wall time. The version is the manifest's file hash, which determines
the partitions' bytes, so it is the loaded result's digest. Exit code 0 when
the library loads and rechecks, 1 when it is refused, 2 on a usage error.

A library too large for memory loads out of core with `--spill DIR`, as
`convert_dag`'s: each partition is checked once loaded and its verified rows
are spilled to a private file in DIR, the last `--hot-rows` sequence
numbers staying resident and `--cache-mib` caching the spill file's reads.
The peak RSS is printed with the verdict.
"""
from std.sys import argv, exit
from std.time import perf_counter_ns
from termbank import Budget
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE, PROFILE_NONE
from judgment_store._library_dir import _current
from judgment_store._st9_library import _FoundationProfile, _NoProfile, _St9Library, _st9_load_library

comptime _USAGE = ("st9_recheck [--workers N] [--profile none|classical|isabelle] [--spill DIR] [--hot-rows ROWS]"
                   + " [--cache-mib N] LIBRARY")


def _load(path: String, workers: Int, profile: Int, spill: String, hot_rows: UInt64,
          cache_mib: UInt64) raises -> _St9Library:
    var b = Budget(UInt64.MAX)
    if profile == PROFILE_NONE:
        return _st9_load_library(path, workers, _NoProfile(), b, spill=spill, hot_rows=hot_rows, cache_mib=cache_mib)
    return _st9_load_library(path, workers, _FoundationProfile(profile), b, spill=spill, hot_rows=hot_rows,
                             cache_mib=cache_mib)


def _peak_mib() -> Int:
    """`VmHWM` of `/proc/self/status`, in MiB; 0 when unavailable."""
    try:
        var text: String
        with open("/proc/self/status", "r") as f:
            text = f.read()
        for line in text.split("\n"):
            if line.startswith("VmHWM:"):
                var digits = String()
                for c in line.as_bytes():
                    if c >= 48 and c <= 57:
                        digits += chr(Int(c))
                return Int(digits) // 1024
    except:
        pass
    return 0


def main():
    var workers = 4
    var profile = PROFILE_NONE
    var spill = String()
    var hot_rows: UInt64 = 0
    var cache_mib: UInt64 = 64
    var path = String()
    var args = List[String]()
    for a in argv():
        args.append(String(a))
    var i = 1
    try:
        while i < len(args):
            if args[i] == "--workers" and i + 1 < len(args):
                workers = max(1, Int(args[i + 1]))
                i += 2
            elif args[i] == "--profile" and i + 1 < len(args):
                var v = args[i + 1]
                if v == "none":
                    profile = PROFILE_NONE
                elif v == "classical":
                    profile = PROFILE_CLASSICAL
                elif v == "isabelle":
                    profile = PROFILE_ISABELLE
                else:
                    raise Error(String("unknown profile ", v))
                i += 2
            elif args[i] == "--spill" and i + 1 < len(args):
                spill = args[i + 1]
                i += 2
            elif args[i] == "--hot-rows" and i + 1 < len(args):
                hot_rows = UInt64(Int(args[i + 1]))
                i += 2
            elif args[i] == "--cache-mib" and i + 1 < len(args):
                cache_mib = UInt64(Int(args[i + 1]))
                i += 2
            elif not path and not args[i].startswith("--"):
                path = args[i]
                i += 1
            else:
                raise Error(String("unknown argument ", args[i]))
        if not path:
            raise Error("a library directory")
    except e:
        print(e, "| usage:", _USAGE)
        exit(2)
    var current = String("none")
    try:
        var c = _current(path)
        if c:
            current = String(c.value())
    except e:
        print("REFUSED:", e)
        exit(1)
    var t0 = UInt64(perf_counter_ns())
    try:
        var lib = _load(path, workers, profile, spill, hot_rows, cache_mib)
        var seconds = Float64(UInt64(perf_counter_ns()) - t0) / 1e9
        print("RECHECKED:", path, "| CURRENT", current, "|", len(lib.decls), "declarations,", lib.providers, "providers,",
              lib.exports, "exports |", lib.rows, "rows verified | workers", workers, "|", seconds, "s | peak RSS",
              _peak_mib(), "MiB")
    except e:
        var seconds = Float64(UInt64(perf_counter_ns()) - t0) / 1e9
        print("REFUSED:", path, "| CURRENT", current, "| workers", workers, "|", seconds, "s |", e)
        exit(1)
