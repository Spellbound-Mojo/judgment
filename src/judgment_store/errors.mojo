"""Typed store errors and explicit kernel-error wrapping."""
from termbank import BankError, BankErrorKind, Budget
from judgment_shell import LibError, LibErrorKind
from std.collections import Array
from std.collections.dict import DictKeyError
from judgment_core import ConstructionFailure, CheckFail, ErrorKind, KernelError, RefusalKind


comptime _KIND_NAMES: Array[StaticString, 12] = [
    "FORMAT", "DIGEST", "IDENTITY", "MISSING_DEPENDENCY", "KERNEL", "LIBRARY", "REPLAY", "VERSION", "LIMIT", "IO",
    "CONFLICT", "LOCKED",
]


@fieldwise_init
struct StoreErrorKind(Equatable, ImplicitlyCopyable, Writable):
    """Classify a failed store operation independently of its diagnostic text."""

    var code: UInt8
    """The category's number; compare named kinds rather than numeric codes."""

    comptime FORMAT = StoreErrorKind(1)
    """Malformed bytes, including an unknown container format version."""
    comptime DIGEST = StoreErrorKind(2)
    """A container's checksum does not match its contents."""
    comptime IDENTITY = StoreErrorKind(3)
    """A declaration's identity does not match its canonical content."""
    comptime MISSING_DEPENDENCY = StoreErrorKind(4)
    """A referenced declaration or result is unavailable."""
    comptime KERNEL = StoreErrorKind(5)
    """The kernel refused a declaration, term, or proof."""
    comptime LIBRARY = StoreErrorKind(6)
    """The recipe or provenance library refused an operation."""
    comptime REPLAY = StoreErrorKind(7)
    """A record or stored proof cannot be replayed."""
    comptime VERSION = StoreErrorKind(8)
    """The termbank format or another required dependency version is incompatible."""
    comptime LIMIT = StoreErrorKind(9)
    """A work budget or an input-size limit was exceeded."""
    comptime IO = StoreErrorKind(10)
    """An operating-system file operation failed or made inconsistent progress."""
    comptime CONFLICT = StoreErrorKind(11)
    """A library's `CURRENT` is not the writer's base, or the writer's own `LOCK` was removed (ST7.2): rebuild on the current version."""
    comptime LOCKED = StoreErrorKind(12)
    """Another writer or collector holds a library's `LOCK` (ST7.2): retry when it finishes, or unlock a stale one."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two error kinds.

        Args:
            other: The kind to compare with.

        Returns:
            Whether both kinds have the same code.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the category's stable name.

        Args:
            writer: The destination for the name.
        """
        var names = materialize[_KIND_NAMES]()
        var index = Int(self.code) - 1
        writer.write(names[index] if index >= 0 and index < 12 else "UNKNOWN")


struct StoreError(ConstructionFailure):
    """Report a store failure with its category, diagnostic, and optional byte offset.

    Kernel failures are explicitly wrapped as `KERNEL`, preserving their
    original kind in the message. There is no conversion from plain `Error`.
    """

    var kind: StoreErrorKind
    """The category callers should match on."""
    var message: String
    """A human-readable explanation, including the original kind for wrapped errors."""
    var offset: Optional[Int]
    """The zero-based byte offset in the input, when the failure has one."""

    def __init__(out self, kind: StoreErrorKind, message: String, offset: Optional[Int] = None):
        """Construct an error, optionally locating it in an input.

        Args:
            kind: The failure category.
            message: A description of the failure.
            offset: The input byte offset, or absent for a failure without a byte location.
        """
        self.kind = kind
        self.message = message
        self.offset = offset

    @implicit
    def __init__(out self, error: KernelError, offset: Optional[Int] = None):
        """Wrap a kernel failure, retaining its kind and message.

        The conversion is implicit: a kernel call inside a function declared
        `raises StoreError` converts its refusal where it raises, without a
        byte offset. Construct it explicitly to attach an offset.

        Args:
            error: The kernel error to wrap as `KERNEL`.
            offset: The input byte offset, if known at the call site.
        """
        self.kind = StoreErrorKind.KERNEL
        self.message = String("kernel ", error.kind, ": ", error.message)
        self.offset = offset

    @implicit
    def __init__(out self, error: BankError):
        """Wrap a bank failure, identifying resource exhaustion by its typed kind.

        Args:
            error: The bank failure; LIMIT and CAPACITY become Store LIMIT.
        """
        self.kind = StoreErrorKind.LIMIT if error.kind == BankErrorKind.LIMIT or error.kind == BankErrorKind.CAPACITY else StoreErrorKind.KERNEL
        self.message = String("termbank ", error)
        self.offset = None

    @implicit
    def __init__(out self, error: LibError):
        """Wrap an authoring failure without parsing its diagnostic.

        Args:
            error: The failure, including its optional typed kernel/checker cause.
        """
        var limited = error.kind == LibErrorKind.LIMIT
        if error.kernel_kind:
            limited = limited or error.kernel_kind.value() == ErrorKind.LIMIT or error.kernel_kind.value() == ErrorKind.CAPACITY
        if error.check_fail:
            limited = limited or error.check_fail.value().kind == RefusalKind.LIMIT or error.check_fail.value().kind == RefusalKind.CAPACITY
        if error.refusal:
            limited = limited or error.refusal.value().kind == RefusalKind.LIMIT or error.refusal.value().kind == RefusalKind.CAPACITY
        self.kind = StoreErrorKind.LIMIT if limited else (StoreErrorKind.KERNEL if error.kind == LibErrorKind.KERNEL else StoreErrorKind.LIBRARY)
        self.message = String(error)
        self.offset = None

    @implicit
    def __init__(out self, error: CheckFail):
        """Retain a construction checker's resource refusal without parsing its text.

        Args:
            error: The typed checker failure, with its coordinates.
        """
        self.kind = StoreErrorKind.LIMIT if error.kind == RefusalKind.LIMIT or error.kind == RefusalKind.CAPACITY else StoreErrorKind.LIBRARY
        self.message = String(error)
        self.offset = None

    @implicit
    def __init__[K: KeyElement & Writable](out self, error: DictKeyError[K]):
        """Classify an absent internal lookup entry without interpreting its key text.

        Parameters:
            K: The dictionary's key type.

        Args:
            error: The missing key reported by the dictionary.
        """
        self.kind = StoreErrorKind.LIBRARY
        self.message = String(error)
        self.offset = None

    @staticmethod
    def from_kind(kind: ErrorKind, message: String) -> Self:
        """The construction algorithm's typed Store boundary.

        Args:
            kind: The failure's kernel category.
            message: Its unchanged diagnostic.

        Returns:
            LIMIT for exhausted resources, LIBRARY for other construction refusals.
        """
        return Self(StoreErrorKind.LIMIT if kind == ErrorKind.LIMIT or kind == ErrorKind.CAPACITY
                    else StoreErrorKind.LIBRARY, message)

    def write_to(self, mut writer: Some[Writer]):
        """Write the category, optional byte offset, and diagnostic.

        Args:
            writer: The destination for the diagnostic.
        """
        writer.write(self.kind)
        if self.offset:
            writer.write(" at byte ", self.offset.value())
        writer.write(": ", self.message)


@always_inline
def _charge[deflate: Bool = False](mut budget: Budget, amount: Int, offset: Optional[Int] = None) raises StoreError:
    """Charge Store work before doing it, preserving input offsets and codec diagnostics."""
    try:
        budget.charge(UInt64(amount))
    except error:
        comptime if deflate:
            raise StoreError(StoreErrorKind.LIMIT, String("deflate: budget exhausted: needs ", amount, " more steps"), offset)
        else:
            raise StoreError(StoreErrorKind.LIMIT, error.message, offset)


def _charge_library(mut budget: Budget, amount: UInt64 = 1) raises LibError:
    """Interpretations retain their authoring-library error boundary."""
    try:
        budget.charge(amount)
    except error:
        raise LibError(LibErrorKind.LIMIT, String("interpretation transport: ", error))


def _context(error: StoreError, prefix: String) -> StoreError:
    """Add operation context while retaining the kind and exact optional byte offset."""
    return StoreError(error.kind, String(prefix, error.message), error.offset)


def _construction_error(error: KernelError) -> StoreError:
    """The producer's typed boundary: resource exhaustion is LIMIT; other refusals are LIBRARY."""
    return StoreError(StoreErrorKind.LIMIT if error.kind == ErrorKind.LIMIT or error.kind == ErrorKind.CAPACITY
                     else StoreErrorKind.LIBRARY, String("construction: ", error))
