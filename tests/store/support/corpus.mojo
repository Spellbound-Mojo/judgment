"""Discover and run every container regression pair in sorted filename order (SG5)."""
from std.os import listdir
from std.testing import assert_equal, assert_true
from judgment_store import ContainerReader
from termbank import Budget
from .container import read_bytes


def run_containers() raises -> Int:
    """Require every container binary to have an exact outcome, with no orphan expectations."""
    var names = List[String]()
    var expectations = 0
    for name in listdir("tests/store/corpus"):
        if name.startswith("container_"):
            if name.endswith(".bin"):
                names.append(name)
            elif name.endswith(".expect"):
                expectations += 1
    assert_equal(len(names), expectations)
    # A small, deterministic ordering independent of directory enumeration.
    for i in range(1, len(names)):
        var j = i
        while j > 0 and names[j] < names[j - 1]:
            var saved = names[j].copy()
            names[j] = names[j - 1].copy()
            names[j - 1] = saved^
            j -= 1
    for name in names:
        var path = String("tests/store/corpus/", name)
        var data = read_bytes(path)
        var expected: String
        with open(String(path[byte=0:path.byte_length() - 4], ".expect"), "r") as file:
            expected = String(file.read().strip())
        var budget = Budget(10000000)
        var outcome = String("ok")
        try:
            _ = ContainerReader.open(data[:], budget)
        except error:
            assert_true(Bool(error.offset), path)
            outcome = String(error.kind, " ", error.offset.value())
        assert_equal(outcome, expected, path)
    return len(names)
