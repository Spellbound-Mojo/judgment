"""Owned inference jobs: private kernel scratch, immutable premises, no shared writer."""
from fp.callables import OnceThunk
from fp.effects import ThreadTransferable
from judgment_core import ConclusionWork
from .errors import StoreError, StoreErrorKind


@fieldwise_init
struct _Conclusion(Movable, ThreadTransferable):
    var work: Optional[ConclusionWork]
    var error: Optional[StoreError]
    var preparation_cost: UInt64


@fieldwise_init
struct _ConclusionJob(OnceThunk, Movable, ThreadTransferable):
    var prepared: _Conclusion
    comptime Out = _Conclusion
    comptime Error = Never

    @no_inline
    def call_once(deinit self) -> _Conclusion:
        var result = self.prepared^
        if result.work and not result.error:
            try:
                result.work.value().compute()
            except e:
                result.error = StoreError(e)
        return result^
