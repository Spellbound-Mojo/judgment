"""Structured and seeded numeric refutation over a proof-DAG session's terms (Algorithm N-4).

The guard is its proposition, the variables are session constants, and the verdict's witness is the variables'
values; `_dag_numeric_api` pairs them with the variables for the public `FilterVerdict`. Sampling, checking and the
product order are `_filter_core`'s and `_numeric_sampling`'s.
"""
from std.memory import Pointer
from apn_mojo import Rational
from fp.matching import `match` as _match
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Session as _DagSession
from ._dag_numeric import _dag_compile, _precision, _scalar_terms
from ._dag_proofs import _DagProofs
from ._numeric_parallel import _SamplePool
from ._numeric_sampling import _samples, _splitmix
from ._numeric_types import ExactValue, NumericValue
from ._filter_core import (
    FilterConfig, _Checked, _Discarded, _INCONCLUSIVE, _PASSED, _REFUTED, _Refuted, _Sample, _Undecided, _check,
    _product,
)


@fieldwise_init
struct _SampleCountCtx[co: MutOrigin, uo: MutOrigin, vo: ImmOrigin](ImplicitlyCopyable):
    var checked: Pointer[Int, Self.co]
    var undecided: Pointer[Int, Self.uo]
    var values: Pointer[List[ExactValue], Self.vo]
    var total: Int


def _on_discarded[co: MutOrigin, uo: MutOrigin, vo: ImmOrigin](
    d: _Discarded, ctx: _SampleCountCtx[co, uo, vo]
) -> Optional[_DagVerdict]:
    return None


def _on_checked[co: MutOrigin, uo: MutOrigin, vo: ImmOrigin](
    c: _Checked, ctx: _SampleCountCtx[co, uo, vo]
) -> Optional[_DagVerdict]:
    ctx.checked[] += 1
    return None


def _on_undecided[co: MutOrigin, uo: MutOrigin, vo: ImmOrigin](
    u: _Undecided, ctx: _SampleCountCtx[co, uo, vo]
) -> Optional[_DagVerdict]:
    ctx.undecided[] += 1
    return None


def _on_refuted[co: MutOrigin, uo: MutOrigin, vo: ImmOrigin](
    r: _Refuted, ctx: _SampleCountCtx[co, uo, vo]
) -> Optional[_DagVerdict]:
    return Optional(
        _DagVerdict(
            _REFUTED,
            ctx.checked[],
            Optional(ctx.values[].copy()),
            Optional(r.lhs.copy()),
            Optional(r.rhs.copy()),
            ctx.undecided[],
            ctx.total,
        )
    )


@fieldwise_init
struct _DagVerdict(Copyable):
    var kind: UInt8
    """`FilterVerdict`'s PASSED, REFUTED or INCONCLUSIVE."""
    var points: Int
    var witness: Optional[List[ExactValue]]
    """The variables' values at the first refutation."""
    var lhs: Optional[NumericValue]
    var rhs: Optional[NumericValue]
    var undecided: Int
    var total: Int


def _dag_refute(d: _DagSession, mut p: _DagProofs, lhs: DagExpr, rhs: DagExpr, guard: DagExpr,
                variables: List[DagExpr], config: FilterConfig) raises LibError -> _DagVerdict:
    """`refute`: the first refuting sample, PASSED with the checked count, or INCONCLUSIVE."""
    _precision(config.precision, config.max_precision)
    if config.workers < 0 or config.workers > 64 or config.random_points < 0 or not len(config.scales) or not (
            config.max_undecided_fraction >= 0 and config.max_undecided_fraction <= 1):
        raise LibError(LibErrorKind.SHAPE, "invalid numeric filter configuration")
    for scale in config.scales:
        if scale.sign() <= 0:
            raise LibError(LibErrorKind.SHAPE, "numeric filter scales must be positive")
    _scalar_terms(d, p, [lhs, rhs])
    var values = List[ExactValue]()
    for _ in variables:
        values.append(ExactValue())
    var program = _dag_compile(d, p, [lhs, rhs, guard], variables)
    var samples = List[List[ExactValue]]()
    try:
        for i in range(len(variables)):
            samples.append(_samples(program, i, values, config.precision, config.max_precision))
    except e:
        raise LibError(LibErrorKind.LIMIT, String(e))
    var pool = _SamplePool(program^, config)
    var assignments = List[List[ExactValue]]()
    var total = 0
    var checked = 0
    var undecided = 0
    var state = config.seed
    var points = _product(samples, config.random_points)
    var random = config.random_points if len(variables) else 0
    var count = len(points) + random
    for n in range(count):
        if n < len(points):
            for i in range(len(variables)):
                values[i] = samples[i][points[n][i]].copy()
        else:
            var m = n - len(points)
            for i in range(len(variables)):
                var scale = config.scales[m % len(config.scales)]
                try:
                    var re = Rational(Int(_splitmix(state) % 2_097_153) - 1_048_576, 1_048_576) * scale
                    var im = Rational(Int(_splitmix(state) % 2_097_153) - 1_048_576, 1_048_576) * scale
                    values[i] = ExactValue(re, im)
                except e:
                    raise LibError(LibErrorKind.LIMIT, String(e))
        assignments.append(values.copy())
        if len(assignments) < pool.window() and n + 1 < count:
            continue
        var batch = List[List[ExactValue]]()
        swap(batch, assignments)
        var outcomes = pool.check(batch^)
        outcomes.reverse()
        while len(outcomes):
            var unpacked = outcomes.pop().unpack()
            ref point_values = unpacked[0]
            ref sample = unpacked[1]
            total += 1
            var ctx = _SampleCountCtx(Pointer(to=checked), Pointer(to=undecided), Pointer(to=point_values), total)
            var verdict = _match(
                sample,
                _on_discarded[origin_of(checked), origin_of(undecided), origin_of(point_values)],
                _on_checked[origin_of(checked), origin_of(undecided), origin_of(point_values)],
                _on_undecided[origin_of(checked), origin_of(undecided), origin_of(point_values)],
                _on_refuted[origin_of(checked), origin_of(undecided), origin_of(point_values)],
                context=ctx,
            )
            if verdict:
                return verdict.take()
    var inconclusive = checked == 0 or Float64(undecided) > config.max_undecided_fraction * Float64(total)
    return _DagVerdict(_INCONCLUSIVE if inconclusive else _PASSED, checked, None, None, None,
                       undecided, total)
