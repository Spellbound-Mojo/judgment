"""N forks of one session on N worker threads (TD1.12, CG4; `ForkUnit`)."""
from std.testing import assert_equal, assert_true

from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.effects.async_runtime import IO, IORuntimeConfig, run
from judgment_shell import ForkUnit, LibErrorKind, Session

comptime FORKS = 4
comptime STEPS = 24
comptime WORK = UInt64(200000)


struct _Outcome(Movable):
    var index: Int
    var unit: ForkUnit
    var text: String
    var spent: UInt64
    var error: String

    def __init__(out self, index: Int, var unit: ForkUnit, var text: String, spent: UInt64, var error: String):
        self.index = index
        self.unit = unit^
        self.text = text^
        self.spent = spent
        self.error = error^

    def take(deinit self) -> ForkUnit:
        return self.unit^


struct _Job(Movable):
    var index: Int
    var unit: ForkUnit
    var snapshot: Bool

    def __init__(out self, index: Int, var unit: ForkUnit, snapshot: Bool):
        self.index = index
        self.unit = unit^
        self.snapshot = snapshot

    def take(deinit self) -> ForkUnit:
        return self.unit^


struct _Run(OnceThunk):
    var job: _Job
    comptime Out = _Outcome
    comptime Error = Never

    def __init__(out self, var job: _Job):
        self.job = job^

    def call_once(deinit self) -> _Outcome:
        var job = self.job^
        var index = job.index
        var snapshot = job.snapshot
        var fork = job^.take().take()
        var text = String()
        var error = String()
        try:
            text = fork.fact("ax").format()
            if snapshot:
                text += " | " + fork.snapshot_fact("ax").format() + " | " + fork.import_fact("ax").format()
            var q = fork.symbol("q", fork.prop_type())
            var f = fork.eq_refl(fork.base(), q)
            for _ in range(STEPS):
                f = fork.eq_sym(fork.eq_sym(f))
            text += " | " + fork.prove_step(String("thm", index), f).format()
        except e:
            error = String(e)
        var spent = WORK - fork.work_remaining()
        return _Outcome(index, ForkUnit(fork^), text^, spent, error^)


@fieldwise_init
struct _Spawn(Unary, Movable):
    comptime Arg = _Job
    comptime Out = IO[_Outcome, Never]
    comptime Error = Never

    def call(self, var job: _Job) -> IO[_Outcome, Never]:
        return IO[_Outcome, Never].blocking(_Run(job^))


def _run_forks(d: Session, snapshot: Bool) raises:
    var jobs = List[_Job]()
    for i in range(FORKS):
        jobs.append(_Job(i, ForkUnit(d.fork(work=WORK)), snapshot))
    var config = IORuntimeConfig()
    config.max_blocking_threads = FORKS
    var ran = run(par_traverse_n(FORKS, jobs^, _Spawn()), config)
    assert_true(Bool(ran), "the program ran to the end")
    var outcomes = ran.take()._take_ok()
    assert_equal(len(outcomes), FORKS, "every worker reports")
    var first_text = String()
    for i in range(FORKS):
        ref o = outcomes[i]
        assert_equal(o.index, i, "outcomes in job order")
        assert_equal(o.error, String(), String("worker ", i, ": ", o.error))
        assert_true(o.spent > 0, "each fork spent its own allowance")
        if i == 0:
            first_text = o.text
        assert_equal(o.text, first_text, "every fork proves the same theorem")
    var forks = List[Session]()
    var spent = List[UInt64]()
    while len(outcomes):
        var o = outcomes.pop(0)
        spent.append(o.spent)
        forks.append(o^.take().take())
    d.merge(forks[0])
    assert_true(first_text.endswith(d.fact("thm0").format()), "the merged fork's theorem, by name")
    for i in range(1, FORKS):
        var refused = False
        try:
            d.merge(forks[i])
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "a second merge is refused: the parent declared since the forks were made")
        var before = d.work_remaining()
        d.spend(spent[i])
        assert_equal(before - d.work_remaining(), spent[i], "an unmerged fork's work is charged with spend")
    _ = forks^
    var r = d.symbol("r", d.prop_type())
    _ = d.axiom("after", r)
    assert_true("=" in d.fact("thm0").format(), "the merged theorem by name")


def test_forks_on_threads() raises:
    var d = Session(work=10000000)
    var p = d.symbol("p", d.prop_type())
    _ = d.axiom("ax", p)
    _run_forks(d, False)


def test_snapshot_forks_on_threads() raises:
    var sealing = Session(work=10000000)
    var p = sealing.symbol("p", sealing.prop_type())
    _ = sealing.axiom("ax", p == p)
    var later = sealing.seal()
    var d = Session.open(later, work=10000000)
    _run_forks(d, True)


def main() raises:
    test_forks_on_threads()
    test_snapshot_forks_on_threads()
    print("test_ws_fork_threads: ok")
