"""The kernel's typed error and its kinds.

Every public kernel method is declared `raises KernelError`; callers match
on `kind`. `KernelError` converts implicitly from termbank's `BankError`,
keeping `CAPACITY` and `LIMIT` and mapping every other kind, which only a
kernel bug can cause, to `INTERNAL`. It has no implicit constructor from
plain `Error`, so apn_mojo's errors are converted explicitly at the
boundary.
"""
from std.collections import Array as InlineArray

from termbank import BankError, BankErrorKind
from .checker_base import CheckFail, RefusalKind


@fieldwise_init
struct ErrorKind(Equatable, ImplicitlyCopyable, Writable):
    """What went wrong in a kernel call."""

    var code: UInt8
    """The kind's number; compare kinds with `==`, never by this number."""

    comptime ILL_TYPED = ErrorKind(1)
    """A term or type does not have the type its use requires."""
    comptime NOT_A_PROP = ErrorKind(2)
    """A term used as a proposition does not have type `Prop`."""
    comptime BAD_HANDLE = ErrorKind(3)
    """A handle names no live entry of this kernel: out of range, never certified, or stale."""
    comptime WRONG_KERNEL = ErrorKind(4)
    """A handle was made by another kernel."""
    comptime SCOPE = ErrorKind(5)
    """An operand is not usable where it is used (K1.6), or a declaration is not visible."""
    comptime SIDE_CONDITION = ErrorKind(6)
    """A rule's side condition fails."""
    comptime MISMATCH = ErrorKind(7)
    """Premises or terms that must agree do not."""
    comptime DECLARATION = ErrorKind(8)
    """A declaration violates a condition of its form."""
    comptime NAME_CLASH = ErrorKind(9)
    """A name is already declared in the theory."""
    comptime ENCODING = ErrorKind(10)
    """A literal's encoding or value is invalid."""
    comptime LIMIT = ErrorKind(11)
    """A budget ran out (G3)."""
    comptime CAPACITY = ErrorKind(12)
    """A table, an id, or a literal would exceed its limit (G4)."""
    comptime UNSUPPORTED = ErrorKind(13)
    """The request is valid but unsupported by the kernel or a dependency."""
    comptime INTERNAL = ErrorKind(14)
    """A broken invariant of the kernel: a bug, never a property of the input."""
    comptime STORAGE = ErrorKind(15)
    """Paged storage access, integrity or capacity failed before publication."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two kinds.

        Args:
            other: The kind to compare with.

        Returns:
            True when the kinds are the same.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the kind's name.

        Args:
            writer: The writer to write to.
        """
        writer.write(_kind_name(self.code))


comptime _KIND_COUNT = 16
"""The number of kind codes with a name, including the unused code 0."""
comptime _KIND_NAMES: InlineArray[StaticString, _KIND_COUNT] = [
    "UNKNOWN", "ILL_TYPED", "NOT_A_PROP", "BAD_HANDLE", "WRONG_KERNEL", "SCOPE", "SIDE_CONDITION", "MISMATCH",
    "DECLARATION", "NAME_CLASH", "ENCODING", "LIMIT", "CAPACITY", "UNSUPPORTED", "INTERNAL", "STORAGE",
]
"""The kind names by code; code 0 and codes past the table are `UNKNOWN`."""


def _kind_name(code: UInt8) -> StaticString:
    """Name a kind.

    Args:
        code: The kind's number.

    Returns:
        Its name.
    """
    if Int(code) >= _KIND_COUNT:
        return "UNKNOWN"
    return materialize[_KIND_NAMES]()[Int(code)]


trait ConstructionFailure(Copyable, Writable):
    """A construction consumer's error boundary, independent of the algorithm."""

    @implicit
    def __init__(out self, error: BankError):
        """Convert a bank refusal at the construction boundary.

        Args:
            error: The bank's typed cause.
        """
        ...

    @implicit
    def __init__(out self, error: CheckFail):
        """Convert a checker refusal at the construction boundary.

        Args:
            error: The checker's typed cause and coordinates.
        """
        ...

    @staticmethod
    def from_kind(kind: ErrorKind, message: String) -> Self:
        """Represent a refusal produced directly by the constructor.

        Args:
            kind: The failure category.
            message: Its diagnostic.

        Returns:
            The consumer's representation of the failure.
        """
        ...


struct _ErasedConstructionError(ConstructionFailure):
    """The existing diagnostic-only construction boundary for mixed-error clients."""

    var message: String

    @implicit
    def __init__(out self, error: BankError):
        self.message = String(error)

    @implicit
    def __init__(out self, error: CheckFail):
        self.message = String(error)

    @implicit
    def __init__[T: Writable](out self, error: T):
        self.message = String(error)

    @staticmethod
    def from_kind(kind: ErrorKind, message: String) -> Self:
        return Self(message)

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.message)


struct KernelError(ConstructionFailure):
    """The error every failing kernel method raises."""

    var kind: ErrorKind
    """What went wrong."""
    var message: String
    """A description for people; callers match on `kind`."""

    def __init__(out self, kind: ErrorKind, message: String):
        """Make an error.

        Args:
            kind: What went wrong.
            message: A description for people.
        """
        self.kind = kind
        self.message = message

    @staticmethod
    def from_kind(kind: ErrorKind, message: String) -> Self:
        """Construct the typed error selected by a construction consumer.

        Args:
            kind: The typed cause.
            message: Its diagnostic, without classification by text.

        Returns:
            The kernel error.
        """
        return Self(kind, message)

    @implicit
    def __init__(out self, error: BankError):
        """Convert termbank capacity, work and storage errors; invalid syntax is a kernel bug.

        Capacity, work and storage refusals retain their kinds. The other
        errors become `INTERNAL` because the kernel should never supply invalid
        syntax to its bank. Those messages retain the original termbank kind.

        Args:
            error: The termbank error.
        """
        if error.kind == BankErrorKind.CAPACITY:
            self.kind = ErrorKind.CAPACITY
            self.message = error.message
        elif error.kind == BankErrorKind.LIMIT:
            self.kind = ErrorKind.LIMIT
            self.message = error.message
        elif error.kind == BankErrorKind.STORAGE:
            self.kind = ErrorKind.STORAGE
            self.message = error.message
        elif error.kind == BankErrorKind.INTERNAL:
            self.kind = ErrorKind.INTERNAL
            self.message = String("termbank ", error.kind, ": ", error.message)
        else:
            self.kind = ErrorKind.INTERNAL
            self.message = String("termbank ", error.kind, ": ", error.message)

    @implicit
    def __init__(out self, error: CheckFail):
        """Preserve a stateless construction failure's kind and checker coordinates.

        Args:
            error: The checker's typed failure, before it is formatted as text.
        """
        self.kind = ErrorKind.INTERNAL
        if error.kind == RefusalKind.MISMATCH:
            self.kind = ErrorKind.MISMATCH
        if error.kind == RefusalKind.ILL_TYPED:
            self.kind = ErrorKind.ILL_TYPED
        if error.kind == RefusalKind.SIDE_CONDITION:
            self.kind = ErrorKind.SIDE_CONDITION
        if error.kind == RefusalKind.SCOPE:
            self.kind = ErrorKind.SCOPE
        if error.kind == RefusalKind.DECLARATION:
            self.kind = ErrorKind.DECLARATION
        if error.kind == RefusalKind.NAME_CLASH:
            self.kind = ErrorKind.NAME_CLASH
        if error.kind == RefusalKind.LIMIT:
            self.kind = ErrorKind.LIMIT
        if error.kind == RefusalKind.CAPACITY:
            self.kind = ErrorKind.CAPACITY
        if error.kind == RefusalKind.STORAGE:
            self.kind = ErrorKind.STORAGE
        if error.kind == RefusalKind.UNSUPPORTED:
            self.kind = ErrorKind.UNSUPPORTED
        self.message = String(error)

    def write_to(self, mut writer: Some[Writer]):
        """Write the kind and the message.

        Args:
            writer: The writer to write to.
        """
        writer.write(self.kind, ": ", self.message)
