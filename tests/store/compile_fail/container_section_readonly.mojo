# expect: expression must be mutable in assignment
"""Validated section views must not expose mutable bytes."""
from judgment_store import ContainerReader
from termbank import Budget


def main() raises:
    var data = List[UInt8]()
    var budget = Budget(1000)
    var reader = ContainerReader.open(data[:], budget)
    var section = reader.section(1)
    section[0] = 7
