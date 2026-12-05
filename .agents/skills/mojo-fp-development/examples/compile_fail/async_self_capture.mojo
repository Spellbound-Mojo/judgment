# error-regex: no matching function in call to 'delay'
"""An async program cannot retain a native closure borrowing its builder."""
from fp.effects.async_runtime import IO


@fieldwise_init
struct Processor(Movable):
    var floor: Int

    def submit(self) -> IO[Int, Int]:
        def read_floor() {self} -> Int:
            return self.floor
        return IO[Int, Int].delay(read_floor)


def main():
    var service = Processor(5)
    _ = service.submit()
