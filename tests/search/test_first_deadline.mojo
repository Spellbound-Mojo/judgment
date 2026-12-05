"""Positive execution timeout drains a queued native candidate before returning.

The shared single-worker pool is held by an independent FIFO-gated root. This
ensures first_io admits a blocking candidate that cannot finish before its
manual deadline. It tests queued native-call draining, not interruption of an
actively executing tactic callback. The FIFO safety timeout is not the oracle.
"""
from std.ffi import c_int, external_call
from std.memory import Pointer
from std.testing import assert_equal, assert_true
from std.os import abort
from fp.effects.async_runtime import BlockingPool, Duration, IO, IORuntimeConfig, TestControl
from judgment_shell import Session, TacticData, implies
from judgment_search import SearchEvidence, SearchLimits, SearchOutcome, commit_first, first_io, prepare_first

@fieldwise_init
struct PollFd(Movable):
    var fd: Int32
    var events: Int16
    var revents: Int16

def name(suffix: String) -> List[UInt8]:
    var text = String("/tmp/judgment-deadline-", external_call["getpid", c_int](), suffix)
    var data = List[UInt8]()
    data.extend(text.as_bytes())
    data.append(0)
    return data^

def open_fifo(suffix: String, flags: c_int) -> c_int:
    var path = name(suffix)
    return external_call["open", c_int, num_fixed_args=2](path.unsafe_ptr(), flags)

@fieldwise_init
struct TestFifo(Movable):
    var path: List[UInt8]
    var fd: c_int

    @staticmethod
    def create(suffix: String) raises -> Self:
        var path = name(suffix)
        if external_call["mkfifo", c_int](path.unsafe_ptr(), UInt32(384)) != 0:
            raise Error("could not create test FIFO")
        var fd = open_fifo(suffix, 2)
        if fd < 0:
            _ = external_call["unlink", c_int](path.unsafe_ptr())
            raise Error("could not open test FIFO")
        return Self(path^, fd)

    def close(mut self):
        if self.fd >= 0:
            _ = external_call["close", c_int](self.fd)
            _ = external_call["unlink", c_int](self.path.unsafe_ptr())
            self.fd = -1

    def __deinit__(deinit self):
        self.close()

def send(fd: c_int) -> Bool:
    var data = UInt8(1)
    return external_call["write", Int](fd, Pointer(to=data), UInt64(1)) == 1

def receive(fd: c_int) -> Bool:
    var data = UInt8(0)
    return external_call["read", Int](fd, Pointer(to=data), UInt64(1)) == 1

def readable(fd: c_int, timeout_ms: c_int = 0) -> Bool:
    var item = PollFd(fd, Int16(1), Int16(0))
    return external_call["poll", c_int](Pointer(to=item), UInt64(1), timeout_ms) == 1

def blocked() -> Int:
    var entered = open_fifo("-entered", 1)
    var release = open_fifo("-release", 0)
    var signaled = send(entered)
    var released = readable(release, 10000) and receive(release)
    _ = external_call["close", c_int](entered)
    _ = external_call["close", c_int](release)
    return 7 if signaled and released else -1

def run() raises:
    # Every raising setup operation precedes either linear control.
    var entered = TestFifo.create("-entered")
    var release = TestFifo.create("-release")
    var session = Session(work=UInt64(1) << 40)
    var P = session.prop("P")
    var proof = session.theorem("deadline_identity", implies(P, P))
    var before = proof.format()
    var candidates: List[TacticData] = [TacticData.intro("h").then(TacticData.assumption())]
    var plan = prepare_first(proof, candidates, 2000, SearchLimits(1, deadline_ns=7))
    var deadline = Duration.nanoseconds(7)
    var pool = BlockingPool(max_workers=1)
    var config = IORuntimeConfig()
    config.blocking_pool = Optional(pool.copy())
    var blocker = TestControl(IO[Int, Never].blocking(blocked), config)
    var search = TestControl(first_io(plan^), config)

    # Observe the sole native worker inside its blocking body before search
    # admission. Neither wall-clock timing nor pool internals decide success.
    var observed = False
    for _ in range(1000):
        blocker.tick()
        if readable(entered.fd, 10):
            observed = receive(entered.fd)
            break
        _ = external_call["sched_yield", c_int]()
    search.tick()
    var waiting_before_deadline = not search.is_completed()
    var next_deadline = search.next_interval()
    var positive_timer_pending = Bool(next_deadline) and next_deadline.value().to_nanoseconds() == 7
    search.advance_and_tick(deadline)
    var draining_after_deadline = not search.is_completed()
    var released = send(release.fd)
    for _ in range(1000000):
        blocker.tick()
        search.tick()
        if blocker.is_completed() and search.is_completed():
            break
        _ = external_call["sched_yield", c_int]()
    if not blocker.is_completed() or not search.is_completed():
        entered.close()
        release.close()
        abort("positive deadline fixture did not drain both roots")
    # Consume both controls before any assertion can raise; pool remains alive.
    var blocker_outcome = blocker^.results()
    var search_outcome = search^.results()
    entered.close()
    release.close()
    assert_true(observed, "the other root entered the sole blocking worker")
    assert_true(waiting_before_deadline)
    assert_true(positive_timer_pending, "the requested positive timeout was pending before advancement")
    assert_true(draining_after_deadline, "positive timeout waits for admitted native work")
    assert_true(released)
    assert_true(Bool(blocker_outcome))
    var blocker_value: Int
    try:
        blocker_value = blocker_outcome.take().raise_on_err()
    except:
        raise Error("infallible blocker returned an error")
    assert_equal(blocker_value, 7)
    assert_true(Bool(search_outcome), "a deadline is a domain outcome, not host cancellation")
    var outcome: SearchOutcome
    try:
        outcome = search_outcome.take().raise_on_err()
    except:
        raise Error("infallible search returned an error")
    var remaining = proof.work_remaining()
    var result = commit_first(proof, outcome^)
    assert_equal(result.status(), "resource_exhausted")
    assert_equal(result.index(), -1)
    assert_equal(result.work(), UInt64(2000))
    assert_true(result.evidence() == SearchEvidence.NONE)
    assert_equal(remaining - proof.work_remaining(), UInt64(2000))
    assert_equal(proof.format(), before, "deadline commits no tactic progress")
    # Public no-op refuses any open fork, proving the child has drained.
    session.set_memory_limit(session.memory_limit())


def main() raises:
    run()
