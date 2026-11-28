"""A stop request shared between a proof fork and the thread that started it.

A fork made by `Proof.fork` with a signal checks it between tactic steps; once
the signal is requested, its next step fails with `LIMIT`, so the attempt
reports `resource_exhausted` and changes nothing (library/spec/authoring.md).
"""

from std.atomic import Atomic
from std.memory import ArcPointer
from fp.effects import ThreadTransferable


struct StopSignal(ImplicitlyCopyable, Movable, ThreadTransferable):
    """A one-way flag that any copy can raise and every copy reads.

    Copies share one atomic flag, so a copy may move to, be read on, and be
    destroyed on another thread; that is the reviewed basis of its
    `ThreadTransferable` claim. A raised flag is never lowered.
    """

    var _flag: ArcPointer[Atomic[Int]]

    def __init__(out self):
        """Make a flag that is not raised."""
        self._flag = ArcPointer(Atomic[Int](0))

    def request(self):
        """Raise the flag; every copy then reports it as requested."""
        _ = self._flag[].fetch_add(1)

    def requested(self) -> Bool:
        """Read the flag.

        Returns:
            True once any copy has called request.
        """
        return self._flag[].load() != 0
