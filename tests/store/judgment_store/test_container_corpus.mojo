"""Replay every checked-in container regression, including its exact error offset."""
from std.testing import assert_true
from store.support.corpus import run_containers


def main() raises:
    var count = run_containers()
    assert_true(count >= 30)
    print("container corpus:", count, "fixtures passed")
