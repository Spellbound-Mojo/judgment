# error-regex: 'Batch' does not conform to trait 'Copyable'
"""A consuming pipeline must not require copying its move-only input."""
from owned_pipeline import Batch


def duplicate[T: Copyable](value: T) -> T:
    return value.copy()


def main():
    var batch = Batch(List[Int]([1, 2, 3]))
    _ = duplicate(batch)
