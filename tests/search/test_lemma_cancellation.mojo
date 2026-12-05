"""Cancellation joins an entered native worker before releasing its staging fork."""
from std.ffi import c_int, external_call
from std.memory import Pointer
from std.testing import assert_true
from std.os import abort
from fp.effects.async_runtime import TestControl
from judgment_shell import Fact, LibError, LibErrorKind, Proof, Session
from judgment_search import LemmaJob, lemmas_io, prepare_lemmas
from search.support.lemma_jobs import st_identity, prove_identity

@fieldwise_init
struct PollFd(Movable):
    var fd: Int32
    var events: Int16
    var revents: Int16

def name(suffix: String) -> List[UInt8]:
    var text = String("/tmp/judgment-lemma-", external_call["getpid", c_int](), suffix)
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

def blocked_lemma(mut proof: Proof, uses: List[Fact]) raises LibError:
    if blocked() != 7:
        raise LibError(LibErrorKind.KERNEL, "cancellation fixture handshake failed")
    prove_identity(proof, uses)

def marker_lemma(mut proof: Proof, uses: List[Fact]) raises LibError:
    var entered = open_fifo("-entered", 1)
    var signaled = send(entered)
    _ = external_call["close", c_int](entered)
    if not signaled:
        abort("could not signal the later lemma wave")
    prove_identity(proof, uses)

def run() raises:
    var entered = TestFifo.create("-entered")
    var release = TestFifo.create("-release")
    var session = Session(work=UInt64(1) << 40)
    _ = session.prop("P")
    var jobs: List[LemmaJob] = [
        LemmaJob("blocked.identity", st_identity, blocked_lemma, 2000),
        LemmaJob("later.identity", st_identity, marker_lemma, 2000, [String("blocked.identity")]),
    ]
    var plan = prepare_lemmas(session, jobs, 1)
    var control = TestControl(lemmas_io(plan^))
    var observed = False
    for _ in range(1000):
        control.tick()
        if readable(entered.fd, 10):
            observed = receive(entered.fd)
            break
        _ = external_call["sched_yield", c_int]()
    control.request_cancel()
    control.tick()
    var waiting_for_worker = not control.is_completed()
    var released = send(release.fd)
    for _ in range(1000000):
        control.tick()
        if control.is_completed():
            break
        _ = external_call["sched_yield", c_int]()
    if not control.is_completed():
        entered.close()
        release.close()
        abort("blocking cancellation fixture did not drain")
    var outcome = control^.results()
    # The root has drained; a later wave cannot race this observation.
    var later_started = readable(entered.fd)
    entered.close()
    release.close()
    assert_true(observed)
    assert_true(waiting_for_worker)
    assert_true(released)
    assert_true(not outcome)
    assert_true(not later_started, "cancellation prevents admission of a later wave")
    var registered = False
    try:
        _ = session.fact("blocked.identity")
        registered = True
    except e:
        assert_true(e.kind == LibErrorKind.NO_MATCH)
    assert_true(not registered)
    # This public no-op refuses any open fork, proving staging was released.
    session.set_memory_limit(session.memory_limit())



def main() raises:
    run()
