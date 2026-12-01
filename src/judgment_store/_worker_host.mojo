"""One finite owned-worker host for Store decoding, checking and encoding.

The leaf is a bounded synchronous OnceThunk. All concurrent orchestration is
fp_mojo's existing finite traversal and Store's joined decode runtime. A leaf
must not reenter its executing pool, share mutable kernels or retain borrowed
data. Paged kernels may issue storage through a distinct retained, bounded fp
I/O pool. The host retains that pool until all checking leaves have joined;
storage callbacks must not recursively enter their owning page-session Ref.
Its owned result carries business failure explicitly; runtime loss is None.
"""
from std.builtin.rebind import rebind_var
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.effects import Outcome, ThreadTransferable, assert_thread_transferable
from fp.effects.async_runtime import Async, BlockingPool, IO, IORuntimeConfig, run
from ._worker_fp_bounds import _fp_config_eligible
from .errors import StoreError, StoreErrorKind


@fieldwise_init
struct _OwnedWorkerSpawn[Job: OnceThunk & ThreadTransferable,
                        Result: Movable & Deinitable & ThreadTransferable](Unary, Movable):
    comptime Arg = Self.Job
    comptime Out = IO[Self.Result, Never]
    comptime Error = Never

    def call(self, var job: Self.Job) -> IO[Self.Result, Never]:
        comptime assert Self.Job.Out == Self.Result and Self.Job.Error == Never
        # Async uses the same IO.blocking implementation with generic family
        # admission. The asserted type equality justifies this representation.
        comptime assert Async[Never].Blocked[Self.Job] == Self.Out
        return rebind_var[Self.Out](Async[Never].blocking(job^))


def _owned_worker_program[Job: OnceThunk & ThreadTransferable,
                          Result: Movable & Deinitable & ThreadTransferable](
        var jobs: List[Job]) raises StoreError -> IO[List[Result], Never]:
    """Build at most64 leaves after admission; results preserve input order.

    Driver callers must poll to completion and consume finish, including after
    cancellation, before releasing owners or reservations. The entry below uses run. The
    traversal is finite in len(jobs); each leaf supplies its own operation limits.
    """
    comptime assert Job.Out == Result and Job.Error == Never
    assert_thread_transferable[Job]()
    assert_thread_transferable[Result]()
    if len(jobs) > 64:
        raise StoreError(StoreErrorKind.LIMIT, "owned worker width")
    return par_traverse_n(max(1, len(jobs)), jobs^, _OwnedWorkerSpawn[Job, Result]())


def _run_wave_program[Result: Movable & Deinitable & ThreadTransferable](var program: IO[List[Result], Never],
                      config: IORuntimeConfig) -> Outcome[List[Result], Never]:
    """Enforce a smaller private pool after the host's complete admission.

    Pinned fp applies max_blocking_threads only to work-stealing hand-offs.
    For current-thread caps1..63 Store owns the configured pool instead.
    The copied config contains scalars/a thin reporter and initially no pool;
    its only heap ownership is the one pool already included in F. Dropping
    it after synchronous run releases the last owner on the calling thread,
    closing/joining all workers before any outcome (including None) returns.
    Cap64 and other private execution configurations run with `config` unchanged.
    """
    if not config.profile.is_work_stealing() and not config.blocking_pool and 1 <= config.max_blocking_threads < 64:
        var owned = config.copy()
        try:
            owned.blocking_pool = BlockingPool(max_workers=config.max_blocking_threads,
                                              idle_timeout=config.blocking_idle_timeout)
        except:
            # No worker starts during construction. Ordinary redo owns errors.
            return None
        var outcome = run(program^, owned)
        _ = owned^
        return outcome^
    return run(program^, config)


@no_inline
def _run_owned_workers[Job: OnceThunk & ThreadTransferable,
                       Result: Movable & Deinitable & ThreadTransferable](
        var jobs: List[Job], config: IORuntimeConfig) -> Optional[List[Result]]:
    """Drain every call in the wave before returning any outcome.

    The caller controls job count, work quotas and any heap policy. This entry
    enforces the finite runtime shape, not allocation coverage of a new leaf.
    None retires the attempt; it is not an authoritative semantic error.
    A caller-owned fp blocking pool may survive between drained waves. The
    caller retains its last owner on the host until the complete session ends.
    Such a pool is outside the per-wave heap certificate below.
    """
    if len(jobs) > 64 or not _owned_worker_config_eligible(config):
        return None
    if len(jobs) == 0:
        return List[Result]()
    try:
        var program = _owned_worker_program[Job, Result](jobs^)
        var outcome = _run_wave_program[Result](program^, config)
        if outcome:
            var result = outcome.take()
            try:
                return result^.raise_on_err()
            except:
                return None
    except:
        pass
    return None


def _owned_worker_config_eligible(config: IORuntimeConfig) -> Bool:
    # Reusing an fp pool changes only its lifetime: run still drains this
    # root's calls before returning.
    var shape = config.copy()
    shape.blocking_pool = None
    return _fp_config_eligible(shape)

