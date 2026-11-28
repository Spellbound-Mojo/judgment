"""Typed errors of the natural-number package.

A kernel refusal keeps its kind and message under `KERNEL`, and a library
refusal under `LIBRARY`. Both convert implicitly, so a package function
declared `raises NatError` calls the kernel and `judgment_shell` directly.
"""
from judgment_core import ErrorKind, KernelError
from judgment_shell import LibError, LibErrorKind


@fieldwise_init
struct NatErrorKind(Equatable, ImplicitlyCopyable, Writable):
    """Classify a failure of the natural-number package."""

    var code: UInt8
    """The kind's internal number; compare named kinds, not these numbers."""

    comptime MISSING_PRINCIPLE = NatErrorKind(1)
    """The theory lacks a classical principle recognized by its statement."""
    comptime SHAPE = NatErrorKind(2)
    """An argument has the wrong type, is open, or violates a type-variable condition."""
    comptime NAME = NatErrorKind(3)
    """A name the call would declare is already in use."""
    comptime LIMIT = NatErrorKind(4)
    """The caller's budget is exhausted."""
    comptime WRONG_KERNEL = NatErrorKind(5)
    """A package value belongs to another kernel."""
    comptime KERNEL = NatErrorKind(6)
    """The kernel refused an operation; `kernel_kind` records why."""
    comptime LIBRARY = NatErrorKind(7)
    """`judgment_shell` refused an operation; the message records why."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two error kinds.

        Args:
            other: The kind to compare with.

        Returns:
            True when the kinds are equal.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the kind's name.

        Args:
            writer: The writer receiving the name.
        """
        if self == Self.MISSING_PRINCIPLE:
            writer.write("MISSING_PRINCIPLE")
        elif self == Self.SHAPE:
            writer.write("SHAPE")
        elif self == Self.NAME:
            writer.write("NAME")
        elif self == Self.LIMIT:
            writer.write("LIMIT")
        elif self == Self.WRONG_KERNEL:
            writer.write("WRONG_KERNEL")
        elif self == Self.KERNEL:
            writer.write("KERNEL")
        elif self == Self.LIBRARY:
            writer.write("LIBRARY")
        else:
            writer.write("UNKNOWN")


struct NatError(Copyable, Movable, Writable):
    """Carry a package failure and, for a kernel refusal, its original kind."""

    var kind: NatErrorKind
    """The package's classification of the failure."""
    var message: String
    """A description for people; clients branch on the kinds."""
    var kernel_kind: Optional[ErrorKind]
    """The kernel kind of a `KERNEL` refusal, or of a library refusal that wraps one."""

    def __init__(out self, kind: NatErrorKind, message: String, kernel_kind: Optional[ErrorKind] = None):
        """Make an error with explicit provenance.

        Args:
            kind: The error kind.
            message: The failure's description.
            kernel_kind: The original kernel kind, if any.
        """
        self.kind = kind
        self.message = message
        self.kernel_kind = kernel_kind

    @implicit
    def __init__(out self, error: KernelError):
        """Wrap a kernel refusal as `KERNEL`, or `LIMIT` for an exhausted kernel budget.

        Args:
            error: The kernel refusal to preserve.
        """
        self.kind = NatErrorKind.LIMIT if error.kind == ErrorKind.LIMIT else NatErrorKind.KERNEL
        self.message = error.message
        self.kernel_kind = Optional(error.kind)

    @implicit
    def __init__(out self, error: LibError):
        """Wrap a library refusal as `LIBRARY`, `LIMIT` for exhaustion, or `KERNEL` for a wrapped kernel refusal.

        Args:
            error: The library refusal to preserve.
        """
        if error.kind == LibErrorKind.LIMIT:
            self.kind = NatErrorKind.LIMIT
        elif error.kind == LibErrorKind.KERNEL:
            self.kind = NatErrorKind.LIMIT if error.kernel_kind and error.kernel_kind.value() == ErrorKind.LIMIT else NatErrorKind.KERNEL
        else:
            self.kind = NatErrorKind.LIBRARY
        self.message = error.message
        self.kernel_kind = error.kernel_kind

    def write_to(self, mut writer: Some[Writer]):
        """Write the kind, optional kernel kind, and message.

        Args:
            writer: The writer receiving the diagnostic.
        """
        writer.write(self.kind)
        if self.kernel_kind:
            writer.write("(", self.kernel_kind.value(), ")")
        writer.write(": ", self.message)
