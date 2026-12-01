"""Bounded parallel evaluation of independent numeric sample assignments."""
from std.memory import ArcPointer
from std.sys import num_logical_cores
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.data import Err, Ok, Result
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile, run
from judgment_shell import LibError, LibErrorKind
from ._filter_core import FilterConfig, _Sample, _Refuted, _check
from ._numeric_program import _Program
from ._numeric_types import ExactValue


comptime _SAMPLES_PER_JOB = 8


@fieldwise_init
struct _SampleResult(Movable):
    var values: List[ExactValue]
    var outcome: Result[_Sample, LibError]

    def unpack(deinit self) raises LibError -> Tuple[List[ExactValue], _Sample]:
        var values = self.values^
        var sample = self.outcome^.raise_on_err()
        return (values^, sample^)


@fieldwise_init
struct _SampleJob(OnceThunk, Movable, ThreadTransferable):
    # The compiled program is immutable for the entire joined operation.
    var program: ArcPointer[_Program]
    var values: List[List[ExactValue]]
    var config: FilterConfig
    comptime Out = List[_SampleResult]
    comptime Error = Never

    @no_inline
    def call_once(deinit self) -> Self.Out:
        var out = List[_SampleResult]()
        var values = List[List[ExactValue]]()
        swap(values, self.values)
        values.reverse()
        while len(values):
            var point = values.pop()
            try:
                var sample = _check(self.program[], point, self.config)
                var refuted = sample.isa[_Refuted]()
                out.append(_SampleResult(point^, Ok(sample^)))
                if refuted:
                    break
            except e:
                out.append(_SampleResult(point^, Err(e^)))
                break
        return out^


@fieldwise_init
struct _SpawnSamples(Unary, Movable):
    comptime Arg = _SampleJob
    comptime Out = IO[List[_SampleResult], Never]
    comptime Error = Never

    def call(self, var job: _SampleJob) -> Self.Out:
        return Self.Out.blocking(job^)


struct _SamplePool(Movable):
    var program: ArcPointer[_Program]
    var settings: FilterConfig
    var runtime: IORuntimeConfig
    var workers: Int

    def __init__(out self, var program: _Program, config: FilterConfig) raises LibError:
        if config.workers < 0 or config.workers > 64:
            raise LibError(LibErrorKind.SHAPE, "numeric workers must be 0 (automatic) to 64")
        self.workers = max(1, min(64, num_logical_cores())) if config.workers == 0 else config.workers
        self.program = ArcPointer(program^)
        self.settings = config.copy()
        self.runtime = IORuntimeConfig()
        self.runtime.profile = Profile.current_thread()
        self.runtime.max_blocking_threads = self.workers

    def window(self) -> Int:
        return self.workers * _SAMPLES_PER_JOB

    def check(mut self, var values: List[List[ExactValue]]) raises LibError -> List[_SampleResult]:
        var jobs = List[_SampleJob]()
        values.reverse()
        while len(values):
            var group = List[List[ExactValue]]()
            while len(group) < _SAMPLES_PER_JOB and len(values):
                group.append(values.pop())
            jobs.append(_SampleJob(self.program.copy(), group^, self.settings.copy()))
        var out = List[_SampleResult]()
        if self.workers == 1 or len(jobs) == 1:
            jobs.reverse()
            while len(jobs):
                var part = jobs.pop().call_once()
                part.reverse()
                while len(part):
                    out.append(part.pop())
            return out^
        if not self.runtime.blocking_pool:
            try:
                self.runtime.blocking_pool = BlockingPool(max_workers=self.workers,
                    idle_timeout=self.runtime.blocking_idle_timeout)
            except e:
                raise LibError(LibErrorKind.LIMIT, String("numeric workers: ", e))
        var outcome = run(par_traverse_n(self.workers, jobs^, _SpawnSamples()), self.runtime)
        if not outcome:
            raise LibError(LibErrorKind.LIMIT, "numeric sample evaluation was cancelled")
        var result = outcome.take()
        var groups: List[List[_SampleResult]]
        try:
            groups = result^.raise_on_err()
        except:
            raise LibError(LibErrorKind.LIMIT, "numeric sample evaluation failed")
        groups.reverse()
        while len(groups):
            var part = groups.pop()
            part.reverse()
            while len(part):
                out.append(part.pop())
        return out^
