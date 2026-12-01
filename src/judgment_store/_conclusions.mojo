"""Owned inference jobs: private kernel scratch, immutable premises, no shared writer."""
from fp.callables import OnceThunk
from fp.data import Err, Ok, Result
from fp.effects import ThreadTransferable
from judgment_core import ConclusionWork
from .errors import StoreError, StoreErrorKind


@fieldwise_init
struct _Conclusion(Movable, ThreadTransferable):
    var outcome: Result[ConclusionWork, StoreError]
    var preparation_cost: UInt64
    var compute_cost: UInt64

    def into_outcome(deinit self) -> Result[ConclusionWork, StoreError]:
        return self.outcome^


@fieldwise_init
struct _ConclusionJob(OnceThunk, Movable, ThreadTransferable):
    var prepared: _Conclusion
    comptime Out = _Conclusion
    comptime Error = Never

    @no_inline
    def call_once(deinit self) -> _Conclusion:
        var prep = self.prepared.preparation_cost
        var comp = self.prepared.compute_cost
        var outcome = self.prepared^.into_outcome()
        try:
            var work = outcome^.raise_on_err()
            try:
                work.compute()
                return _Conclusion(Ok(work^), prep, comp)
            except e:
                return _Conclusion(Err(StoreError(e)), prep, work.scratch.charged)
        except err:
            return _Conclusion(Err(err^), prep, comp)
