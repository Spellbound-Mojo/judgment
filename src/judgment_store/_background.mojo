"""An owned fp root that overlaps one operation with its caller and always joins."""
from std.memory import ArcPointer
from fp.callables import Thunk, Unary
from fp.data import Ok, Result
from fp.effects import CancellationToken, EffectFailure
from fp.effects.async_runtime.protocols import Context, Machine, Signal, Step, Wait
from fp.effects.async_runtime import Clock, Driver, IO, IORuntimeConfig, run


@no_inline
def _finish_background[T: Movable & Deinitable](var driver: Driver[IO[T, Never]]) -> Optional[T]:
    while not driver.poll().completed:
        try:
            driver.park()
        except:
            pass
    var outcome = driver^.finish()
    if not outcome:
        return None
    var result = outcome.take()
    try:
        return Optional(result^.raise_on_err())
    except:
        return None


@fieldwise_init
struct _ResultCell[T: Movable & Deinitable](Movable):
    var value: Optional[Self.T]


@fieldwise_init
struct _SaveResult[T: Movable & Deinitable](Unary, Movable):
    # The result is read only after the driver joins this callback. Using one
    # root result type keeps fp's native interpreter shared across payloads.
    var cell: ArcPointer[_ResultCell[Self.T]]
    comptime Arg = Self.T
    comptime Out = Int
    comptime Error = Never

    def call(self, var value: Self.T) -> Int:
        self.cell[].value = value^
        return 0


struct _Root(Movable):
    # All payloads share one native fp interpreter specialization.
    var driver: Driver[IO[Int, Never]]

    @no_inline
    def __init__(out self, var action: IO[Int, Never], config: IORuntimeConfig, signal: Signal):
        self.driver = Driver(action^, CancellationToken(), Clock(), config, _Notify(signal.copy()))
        _ = self.driver.poll()

    @no_inline
    def ready(mut self) -> Bool:
        # A notifier covers external wakes, not continuations queued during
        # poll. Drain those before allowing the caller to await a notification.
        # Each root is one finite blocking call followed by its result map.
        var progress = self.driver.poll()
        while progress.runnable and not progress.completed:
            progress = self.driver.poll()
        return progress.completed

    @no_inline
    def join(deinit self) -> Bool:
        return Bool(_finish_background(self.driver^))

    @no_inline
    def __deinit__(deinit self):
        self.driver.request_cancel()
        _ = _finish_background(self.driver^)


struct _Background[T: Movable & Deinitable](Movable):
    var root: _Root
    var cell: ArcPointer[_ResultCell[Self.T]]

    def __init__(out self, var action: IO[Self.T, Never], config: IORuntimeConfig):
        self.cell = ArcPointer(_ResultCell[Self.T](None))
        self.root = _Root(action^.map(_SaveResult[Self.T](self.cell.copy())), config, Signal())

    def __init__(out self, var action: IO[Self.T, Never], config: IORuntimeConfig, signal: Signal):
        self.cell = ArcPointer(_ResultCell[Self.T](None))
        self.root = _Root(action^.map(_SaveResult[Self.T](self.cell.copy())), config, signal)

    def ready(mut self) -> Bool:
        return self.root.ready()

    def join(deinit self) -> Optional[Self.T]:
        var cell = self.cell^
        if not self.root^.join():
            return None
        return cell[].value.take()


@fieldwise_init
struct _Notify(Thunk):
    var signal: Signal
    comptime Out = NoneType
    comptime Error = Never

    def call(self):
        self.signal.notify()


@fieldwise_init
struct _Changed(Machine):
    var signal: Signal
    var revision: UInt64
    comptime Value = Int
    comptime Error = Never

    def poll(mut self, context: Context[Never]) -> Step[Int, Never]:
        if context.canceled():
            return Step[Int, Never].ready(None)
        if self.signal.revision() != self.revision:
            return Step[Int, Never].ready(Optional(Result[Int, EffectFailure[Never]](Ok(0))))
        return Step[Int, Never].pending(Wait.changed(self.signal, self.revision))


@no_inline
def _await_changed(signal: Signal, revision: UInt64, config: IORuntimeConfig):
    _ = run(IO[Int, Never].lift(_Changed(signal.copy(), revision)), config)
