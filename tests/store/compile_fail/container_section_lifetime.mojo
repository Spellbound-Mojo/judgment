# expect: cannot implicitly convert
"""A section cannot escape the reader that owns its validated bytes."""
from judgment_store import ContainerReader, StoreError
from termbank import Budget


def escape(data: List[UInt8], mut budget: Budget) raises StoreError -> Span[UInt8, origin_of(data[0])]:
    var reader = ContainerReader.open(data[:], budget)
    return reader.section(1)


def main() raises:
    var data = List[UInt8]()
    var budget = Budget(1000)
    var section = escape(data, budget)
    print(section[0])
