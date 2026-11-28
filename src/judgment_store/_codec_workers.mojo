"""Bounded codec jobs with owned inputs and ordered results."""
from std.sys import num_logical_cores
from std.builtin.rebind import rebind_var
from fp.callables import OnceThunk
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IORuntimeConfig, Profile
from .errors import StoreError, StoreErrorKind
from ._worker_host import _run_owned_workers
from ._effects import _SpentResult


comptime _CODEC_WINDOW_BYTES = 32 << 20


def _codec_width(workers: Int) raises StoreError -> Int:
    if workers < 0 or workers > 64:
        raise StoreError(StoreErrorKind.LIMIT, "codec workers must be 0 (automatic) to 64")
    return max(1, min(64, num_logical_cores())) if workers == 0 else workers


struct _CodecPool(Movable):
    var width: Int
    var config: IORuntimeConfig

    def __init__(out self, workers: Int) raises StoreError:
        self.width = _codec_width(workers)
        self.config = IORuntimeConfig()
        self.config.profile = Profile.current_thread()
        self.config.max_blocking_threads = self.width
        self.config.report_unhandled_fiber_errors = False

    def run[J: OnceThunk & ThreadTransferable, T: Movable & Deinitable](
            mut self, var jobs: List[J]) raises StoreError -> List[_SpentResult[T]]:
        comptime assert J.Out == _SpentResult[T] and J.Error == Never
        if len(jobs) == 0:
            return List[_SpentResult[T]]()
        if self.width == 1 or len(jobs) == 1:
            var results = List[_SpentResult[T]]()
            jobs.reverse()
            while len(jobs):
                try:
                    var result = jobs.pop().call_once()
                    results.append(rebind_var[_SpentResult[T]](result^))
                except:
                    raise StoreError(StoreErrorKind.IO, "codec job unexpectedly raised")
            return results^
        if not self.config.blocking_pool:
            try:
                self.config.blocking_pool = BlockingPool(max_workers=self.width,
                    idle_timeout=self.config.blocking_idle_timeout)
            except e:
                raise StoreError(StoreErrorKind.IO, String("codec pool: ", e))
        var results = _run_owned_workers[J, _SpentResult[T]](jobs^, self.config)
        if not results:
            raise StoreError(StoreErrorKind.IO, "codec workers ended without results")
        return results.take()
