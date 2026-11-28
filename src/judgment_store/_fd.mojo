"""Linear ownership of the native descriptors that the Store's file modules open."""
from std.ffi import c_int, external_call, get_errno


@explicit_destroy("close the descriptor with `close` on every path, including failures")
struct _Fd(Movable, not Deinitable):
    """A descriptor this process opened and must close exactly once.

    The type is linear: every path that holds one, including a raising path,
    must consume it with `close`, so a descriptor can neither leak nor be
    closed twice. It never enters a generic container or a generic function,
    because Mojo 1.2 rejects linear values there.
    """

    var fd: c_int
    """The open descriptor, nonnegative."""

    def __init__(out self, fd: c_int):
        """Take ownership of a descriptor that `open`, `openat` or `fcntl` just returned.

        Args:
            fd: The descriptor; nonnegative.
        """
        self.fd = fd

    def close(deinit self) -> Int:
        """Close the descriptor once; never retried, since a failed close may still release it.

        Returns:
            Zero, or the errno of a failed close.
        """
        if external_call["close", c_int](self.fd) < 0:
            return Int(get_errno().value)
        return 0
