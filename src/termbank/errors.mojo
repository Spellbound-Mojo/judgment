"""The typed error of termbank and its kinds."""
from std.collections import Array as InlineArray


@fieldwise_init
struct BankErrorKind(Equatable, ImplicitlyCopyable, Writable):
    """What went wrong in a termbank call."""

    var code: UInt8
    """The kind's number; compare kinds with `==`, never by this number."""

    comptime CAPACITY = BankErrorKind(1)
    """An index, count, offset, or generation would exceed its limit (G4), or a `bvar` index is too large."""
    comptime LIMIT = BankErrorKind(2)
    """A budget ran out (G3)."""
    comptime ARITY = BankErrorKind(3)
    """An argument count does not fit a head's arity, or an argument position is out of range."""
    comptime UNKNOWN_ID = BankErrorKind(4)
    """An id or row reference is invalid or out of range."""
    comptime HEAD = BankErrorKind(5)
    """`register_head` received an invalid `HeadInfo`."""
    comptime PAYLOAD = BankErrorKind(6)
    """A payload does not fit its head's payload kind."""
    comptime REGION = BankErrorKind(7)
    """A reserved kind that no termbank operation raises."""
    comptime INTERNAL = BankErrorKind(8)
    """A broken termbank invariant, never a property of the input; a bank bug."""

    comptime STORAGE = BankErrorKind(9)
    """A paged backing, integrity or coordination failure; not invalid syntax."""
    comptime WORKSPACE = BankErrorKind(10)
    """A writer, workspace commit, truncation or child that `termbank.dag` does not allow."""
    comptime VERDICT = BankErrorKind(11)
    """A verdict of another bank, out of range, overlapping, or after a refusal."""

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
        comptime count = 12
        comptime names: InlineArray[StaticString, count] = [
            "UNKNOWN", "CAPACITY", "LIMIT", "ARITY", "UNKNOWN_ID", "HEAD", "PAYLOAD", "REGION", "INTERNAL", "STORAGE",
            "WORKSPACE", "VERDICT",
        ]
        writer.write(materialize[names]()[Int(self.code)] if Int(self.code) < count else "UNKNOWN")


@fieldwise_init
struct BankError(Copyable, Movable, Writable):
    """The error every failing termbank method raises."""

    var kind: BankErrorKind
    """What went wrong."""
    var message: String
    """A description for people; callers match on `kind`."""

    def write_to(self, mut writer: Some[Writer]):
        """Write the kind and the message.

        Args:
            writer: The writer to write to.
        """
        writer.write(self.kind, ": ", self.message)
