# error-regex: invalid use of mutating method on rvalue
"""A generic Optional must be bound before calling its mutating take method."""
from fp.data import Result, Ok


def extract[T: Movable & Deinitable](var result: Result[T, Int]) -> T:
    return result^.to_optional().take()


def main():
    var source: Result[List[Int], Int] = Ok(List[Int]([1]))
    _ = extract(source^)
