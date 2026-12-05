"""Share one immutable table; move request indices and retain result backing owners."""
from fp.adt import Cases, Data, Node, Value
from fp.callables import OnceThunk
from fp.effects import assert_thread_transferable
from fp.effects.async_runtime import IO, IORuntimeConfig, Profile, run
from async_races import value
from std.testing import assert_equal


@fieldwise_init
struct Table(Movable):
    var values: List[Int]


struct Configuration(Data):
    comptime Layer[R: Value] = Cases[Table]


comptime Snapshot = Node[Configuration]


@fieldwise_init
struct Selection(Movable):
    # Owner plus indices, not a self-referential Span into a movable field.
    var snapshot: Snapshot
    var indices: List[Int]

    def at(self, position: Int) -> Int:
        return self.snapshot.get[0]().values[self.indices[position]]


@fieldwise_init
struct Select(OnceThunk):
    var snapshot: Snapshot
    var indices: List[Int]
    comptime Out = Selection
    comptime Error = Int

    def call_once(deinit self) raises Int -> Selection:
        if len(self.indices) > 64:
            raise 2
        for index in self.indices:
            if index < 0 or index >= len(self.snapshot.get[0]().values):
                raise 1
        return Selection(self.snapshot^, self.indices^)


def build(var table: List[Int], var left: List[Int], var right: List[Int]) -> IO[Tuple[Selection, Selection], Int]:
    var snapshot: Snapshot = Table(table^)
    var first = IO[Selection, Int].delay(Select(snapshot.copy(), left^))
    var second = IO[Selection, Int].delay(Select(snapshot^, right^))
    return first^.both(second^)


def check_profile(config: IORuntimeConfig) raises:
    var table = List[Int]()
    for i in range(4096):
        table.append(i * 2)
    var left: List[Int] = [2, 7]
    var right: List[Int] = [8, 9]
    var table_storage = Int(table.unsafe_ptr())
    var left_storage = Int(left.unsafe_ptr())
    var right_storage = Int(right.unsafe_ptr())
    var program = build(table^, left^, right^)
    var results = value(run(program^, config))
    assert_equal(results[0].at(1), 14)
    assert_equal(results[1].at(0), 16)
    assert_equal(Int(results[0].snapshot.get[0]().values.unsafe_ptr()), table_storage)
    assert_equal(Int(results[1].snapshot.get[0]().values.unsafe_ptr()), table_storage)
    assert_equal(Int(results[0].indices.unsafe_ptr()), left_storage)
    assert_equal(Int(results[1].indices.unsafe_ptr()), right_storage)

    var empty: Snapshot = Table(List[Int]())
    var invalid = run(IO[Selection, Int].delay(Select(empty.copy(), List[Int]([0]))), config)
    var failure = invalid.take()
    assert_equal(failure.is_err(), True)
    var no_indices = value(run(IO[Selection, Int].delay(Select(empty^, List[Int]())), config))
    assert_equal(len(no_indices.indices), 0)

    var limited: Snapshot = Table(List[Int]([9]))
    var too_many = List[Int]()
    for _ in range(65):
        too_many.append(0)
    var rejected = run(IO[Selection, Int].delay(Select(limited^, too_many^)), config)
    assert_equal(rejected.take().is_err(), True)


def main() raises:
    assert_thread_transferable[Select]()
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    check_profile(config)
    config.profile = Profile.work_stealing(2)
    check_profile(config)
