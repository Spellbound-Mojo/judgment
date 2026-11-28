"""Checked-native Scalar integration over one pinned, fully rechecked library snapshot.

Each case opens fresh sessions and releases them before the next case. Compile-time
case selection keeps focused builds from generating unrelated case bodies.
"""
from std.sys import get_defined_string
from std.time import perf_counter_ns
from judgment_shell import Session, Snapshot
from judgment_store import Library
from scalar_tests.support.judgment_mathlib import (
    _require_isabelle, judgment_mathlib_path, judgment_mathlib_version,
)
from scalar_tests.support.model_sum_swap_check import check as check_sum_swap
from scalar_tests.support.native_families_check import check as check_native_families
from scalar_tests.support.h2_positive_check import check as check_h2_positive
from scalar_tests.support.h2_conversion_check import check as check_h2_conversion
from scalar_tests.support.h2_full_check import check as check_h2_full
from termbank import Budget

comptime SUM_SWAP = get_defined_string["SCALAR_CHECK_SUM_SWAP", "1"]() == "1"
comptime NATIVE_FAMILIES = get_defined_string["SCALAR_CHECK_NATIVE_FAMILIES", "1"]() == "1"
comptime H2_POSITIVE = get_defined_string["SCALAR_CHECK_H2_POSITIVE", "1"]() == "1"
comptime H2_CONVERSION = get_defined_string["SCALAR_CHECK_H2_CONVERSION", "1"]() == "1"
comptime H2_FULL = get_defined_string["SCALAR_CHECK_H2_FULL", "1"]() == "1"


def _begin(name: String) -> Int:
    print("CHECKED CASE START", name, flush=True)
    return perf_counter_ns()


def _passed(name: String, start: Int):
    print("CHECKED CASE PASS", name, perf_counter_ns() - start, flush=True)


def _profile(base: Snapshot, path: String) raises:
    var probe = Session.open(base, work=UInt64.MAX)
    _require_isabelle(probe, path)


def main() raises:
    comptime if not (SUM_SWAP or NATIVE_FAMILIES or H2_POSITIVE or H2_CONVERSION or H2_FULL):
        raise Error("no checked library cases selected")
    var path = judgment_mathlib_path()
    if not path:
        raise Error("checked Scalar integration requires the pinned JUDGMENT_MATHLIB or the default directory")
    var budget = Budget(UInt64.MAX)
    var started = _begin("library_snapshot")
    var library = Library.open(path.value(), Optional(judgment_mathlib_version()))
    var base = library.snapshot(budget, workers=2)
    _profile(base, path.value())
    _passed("library_snapshot", started)

    comptime if SUM_SWAP:
        started = _begin("sum_swap")
        check_sum_swap(base)
        _passed("sum_swap", started)
    comptime if NATIVE_FAMILIES:
        started = _begin("native_families")
        check_native_families(base)
        _passed("native_families", started)
    comptime if H2_POSITIVE:
        started = _begin("h2_positive")
        check_h2_positive(base)
        _passed("h2_positive", started)
    comptime if H2_CONVERSION:
        started = _begin("h2_conversion")
        check_h2_conversion(base)
        _passed("h2_conversion", started)
    comptime if H2_FULL:
        started = _begin("h2_full")
        check_h2_full(base)
        _passed("h2_full", started)
