# error-regex: is not thread-transferable: it reaches
"""An atomic reference count alone does not qualify mutable shared state."""
from fp.effects import assert_thread_transferable
from std.memory import ArcPointer


def main():
    assert_thread_transferable[ArcPointer[Int]]()
