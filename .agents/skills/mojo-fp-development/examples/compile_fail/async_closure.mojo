# error-regex: no matching method in call to 'map'
"""A local capturing closure is not an owned async callable."""
from fp.effects.async_runtime import IO


def main():
    var offset = 5
    def add(var value: Int) {offset} -> Int:
        return value + offset
    _ = IO[Int, Int].pure(1).map(add)
