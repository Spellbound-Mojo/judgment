"""The numeric filter's kernel-free parts (Algorithm N-4): its configuration and verdict tags, the outcome of checking one
sample of a compiled program, and the structured product of the variables' samples. `_dag_filter` searches with them.
"""
from apn_mojo import Rational
from fp.adt import Cases, Choice, Data, Value
from apn_mojo.complex_ball import overlaps
from judgment_shell import LibError, LibErrorKind
from std.collections import Dict
from ._numeric_types import ExactValue, NumericValue
from ._numeric_values import _public
from ._numeric_program import _Program
from ._numeric_run import _run
from ._numeric_predicates import _equal
from ._numeric_precision import _next_precision


struct FilterConfig(Copyable):
    """Reproducible sampling and precision limits for Algorithm N-4."""
    var seed: UInt64
    """Initial SplitMix64 state."""
    var random_points: Int
    """Number of random samples and cap on a multivariable structured product."""
    var scales: List[Rational]
    """Positive box half-widths, visited cyclically by random sampling."""
    var precision: Int
    """Initial working precision in bits."""
    var max_precision: Int
    """Largest adaptive retry precision."""
    var max_undecided_fraction: Float64
    """Largest tolerated fraction of attempted points remaining undecided."""

    var workers: Int
    """Concurrent numeric workers; zero uses the available logical cores, up to 64."""

    def __init__(out self, seed: UInt64 = 0x5CA1A7, random_points: Int = 256, var scales: List[Rational] = [Rational(1), Rational(4), Rational(16)], precision: Int = 80, max_precision: Int = 320, max_undecided_fraction: Float64 = 0.1, workers: Int = 0):
        """Record a filter configuration, validated by refute.

        Args:
            seed: SplitMix64 seed.
            random_points: Random sample count and multivariable product cap.
            scales: Positive rational box sizes.
            precision: Initial bit precision.
            max_precision: Maximum bit precision.
            max_undecided_fraction: Allowed unresolved fraction, from zero to one.
            workers: Concurrent sample workers, 1 to 64; zero selects automatically.
        """
        self.seed = seed
        self.random_points = random_points
        self.scales = scales^
        self.precision = precision
        self.max_precision = max_precision
        self.max_undecided_fraction = max_undecided_fraction
        self.workers = workers


# The verdict tags; `_dag_numeric_api.FilterVerdict` carries them.
comptime _PASSED = UInt8(0)
"""No counterexample within the configured sampling limits."""
comptime _REFUTED = UInt8(1)
"""A certified numeric counterexample."""
comptime _INCONCLUSIVE = UInt8(2)
"""Too much numeric uncertainty, or no guard-satisfying conclusive sample."""


# ------------------------------------------------------------- sample outcomes


@fieldwise_init
struct _Discarded(ImplicitlyCopyable):
    """The guard is false at the sample."""

    pass


@fieldwise_init
struct _Checked(ImplicitlyCopyable):
    """The guard holds and both sides agree."""

    pass


@fieldwise_init
struct _Undecided(ImplicitlyCopyable):
    """The sample stays unresolved at the largest precision."""

    pass


@fieldwise_init
struct _Refuted(Copyable):
    """The guard holds and the two sides certainly differ."""

    var lhs: NumericValue
    """Left-side evidence."""
    var rhs: NumericValue
    """Right-side evidence."""


struct _SampleForms(Data):
    """The outcomes of checking one sample; none is recursive."""

    comptime Layer[R: Value] = Cases[_Discarded, _Checked, _Undecided, _Refuted]
    """The constructors.

    Parameters:
        R: The layer's recursive positions; no constructor has one.
    """


comptime _Sample = Choice[_SampleForms]
"""The outcome of checking one sample."""


def _check(program: _Program, assigned: List[ExactValue], config: FilterConfig) raises LibError -> _Sample:
    var bits = config.precision
    while True:
        try:
            var result = _run(program, assigned, bits)
            var guard = result[1][program.roots[2]]
            if guard == 0:
                return _Sample(_Discarded())
            if guard == 1:
                var left = _public(result[0][program.roots[0]], bits)
                var right = _public(result[0][program.roots[1]], bits)
                if left.kind != NumericValue.INCONCLUSIVE and right.kind != NumericValue.INCONCLUSIVE:
                    if left.kind != right.kind:
                        return _Sample(_Refuted(left^, right^))
                    if left.kind == NumericValue.BALL and not overlaps(left.ball.value(), right.ball.value()):
                        return _Sample(_Refuted(left^, right^))
                    if left.kind == NumericValue.INFINITE:
                        var left_number = result[0][program.roots[0]]
                        var right_number = result[0][program.roots[1]]
                        var equality = _equal(left_number, right_number, bits)
                        if equality == 0:
                            return _Sample(_Refuted(left^, right^))
                        if equality == 1:
                            return _Sample(_Checked())
                    else:
                        return _Sample(_Checked())
        except e:
            raise LibError(LibErrorKind.LIMIT, String(e))
        if bits == config.max_precision:
            return _Sample(_Undecided())
        bits = _next_precision(bits, config.max_precision)


def _key(indices: List[Int]) -> String:
    var key = String()
    for index in indices:
        key += String(index, ",")
    return key^


def _product(samples: List[List[ExactValue]], limit: Int) -> List[List[Int]]:
    var result = List[List[Int]]()
    if len(samples) < 2:
        for i in range(len(samples[0]) if len(samples) else 1):
            var point = List[Int]()
            if len(samples):
                point.append(i)
            result.append(point^)
        return result^
    var first = List[Int]()
    var diagonal_limit = Int.MAX
    for points in samples:
        first.append(0)
        diagonal_limit = min(diagonal_limit, len(points))
    var queue = List[List[Int]]()
    queue.append(first.copy())
    var queued = Dict[String, Bool]()
    queued[_key(first)] = True
    var visited = Dict[String, Bool]()
    var cursor = 0
    var diagonal = 0
    # Interleave equal-rank points with the breadth-first product. This lets
    # narrow real/cut guards receive samples before their full product shell.
    while len(result) < limit and (cursor < len(queue) or diagonal < diagonal_limit):
        for lane in range(2):
            var point = List[Int]()
            if lane == 0:
                if diagonal == diagonal_limit:
                    continue
                for _ in samples:
                    point.append(diagonal)
                diagonal += 1
            else:
                if cursor == len(queue):
                    continue
                point = queue[cursor].copy()
                cursor += 1
                for i in range(len(samples)):
                    if point[i] + 1 < len(samples[i]) and len(queue) < limit:
                        var next = point.copy()
                        next[i] += 1
                        var key = _key(next)
                        if key not in queued:
                            queued[key] = True
                            queue.append(next^)
            var key = _key(point)
            if key not in visited:
                visited[key] = True
                result.append(point^)
                if len(result) == limit:
                    break
    return result^
