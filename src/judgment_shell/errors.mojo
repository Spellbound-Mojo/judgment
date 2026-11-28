"""Typed library errors and the conversion of kernel refusals.

A kernel refusal keeps its original kind and message under `KERNEL`.
Library-originated failures have their own kinds. A `KernelError` converts
implicitly, so a library function declared `raises LibError` calls the
kernel directly and a refusal arrives as `KERNEL` with its kernel kind.
Plain `Error` does not convert: a call that raises it must be caught and
classified explicitly.
"""

from std.utils import Variant
from std.collections.dict import DictKeyError

from judgment_core import DETAIL_CONTEXT, ConstructionFailure, CheckFail, ErrorKind, KernelError, Refusal, RefusalKind
from termbank import BankError, Budget


@fieldwise_init
struct LibErrorKind(Equatable, ImplicitlyCopyable, Writable):
    """Classify a library failure or a wrapped kernel refusal."""

    var code: UInt8
    """The kind's internal number; compare named kinds, not these numbers."""

    comptime KERNEL = LibErrorKind(1)
    """A kernel call refused the operation; `kernel_kind` records why."""
    comptime SHAPE = LibErrorKind(2)
    """A term or judgment has the wrong form for the operation."""
    comptime NO_MATCH = LibErrorKind(3)
    """A pattern does not match the target."""
    comptime LIMIT = LibErrorKind(4)
    """The library exhausted its caller's work budget."""
    comptime WRONG_KERNEL = LibErrorKind(5)
    """A library structure received a handle belonging to another kernel."""
    comptime UNSUPPORTED = LibErrorKind(6)
    """The library does not implement the requested operation."""
    comptime FORMAT = LibErrorKind(7)
    """A recipe or other library input has a malformed representation."""
    comptime BAD_HANDLE = LibErrorKind(8)
    """A prebuilt-core client passed a freed, stale or foreign handle; the Mojo API never raises it."""
    comptime BUSY = LibErrorKind(9)
    """A prebuilt-core client called a session busy with another call; the Mojo API never raises it."""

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
        if self == Self.KERNEL:
            writer.write("KERNEL")
        elif self == Self.SHAPE:
            writer.write("SHAPE")
        elif self == Self.NO_MATCH:
            writer.write("NO_MATCH")
        elif self == Self.LIMIT:
            writer.write("LIMIT")
        elif self == Self.WRONG_KERNEL:
            writer.write("WRONG_KERNEL")
        elif self == Self.UNSUPPORTED:
            writer.write("UNSUPPORTED")
        elif self == Self.FORMAT:
            writer.write("FORMAT")
        elif self == Self.BAD_HANDLE:
            writer.write("BAD_HANDLE")
        elif self == Self.BUSY:
            writer.write("BUSY")
        else:
            writer.write("UNKNOWN")


struct LibError(ConstructionFailure, Movable):
    """Carry a library failure and, for a kernel refusal, its original kind."""

    var kind: LibErrorKind
    """The library's classification of the failure."""
    var message: String
    """A description for people; clients branch on the kinds."""
    var kernel_kind: Optional[ErrorKind]
    """The original kernel kind, retained when an operation gives the failure a library classification."""

    var refusal: Optional[Refusal]
    """The stateless checker’s original kind, row, tag, detail and operand, when available."""

    var check_fail: Optional[CheckFail]
    """A term checker failure retaining kind, detail and operand, without inventing a row coordinate."""

    def __init__(out self, kind: LibErrorKind, message: String, kernel_kind: Optional[ErrorKind] = None):
        """Make an error with explicit provenance.

        A kernel refusal converts through the `KernelError` constructor. For
        a library failure, supply its kind and message and leave
        `kernel_kind` absent.

        Args:
            kind: The library error kind.
            message: The failure's description.
            kernel_kind: The original kernel kind for a `KERNEL` error.
        """
        self.kind = kind
        self.message = message
        self.kernel_kind = kernel_kind
        self.refusal = None
        self.check_fail = None

    @implicit
    def __init__(out self, error: KernelError):
        """Wrap a kernel refusal as `KERNEL`, keeping its kind and message verbatim.

        The conversion is implicit: a kernel call inside a function declared
        `raises LibError` converts its refusal where it raises.

        Args:
            error: The kernel refusal to preserve.
        """
        self.kind = LibErrorKind.KERNEL
        self.message = error.message
        self.kernel_kind = Optional(error.kind)
        self.refusal = None
        self.check_fail = None

    @implicit
    def __init__(out self, error: BankError):
        """Preserve a bank failure through the typed kernel mapping.

        Args:
            error: The bank's typed cause.
        """
        self = Self(KernelError(error))

    @implicit
    def __init__(out self, error: CheckFail):
        """Preserve a term failure's kind, detail and operand.

        Args:
            error: The checker failure before any diagnostic formatting.
        """
        self = Self(KernelError(error))
        self.check_fail = error

    @implicit
    def __init__[K: KeyElement & Writable](out self, error: DictKeyError[K]):
        """Classify a missing internal lookup without interpreting its key.

        Parameters:
            K: The dictionary's key type.

        Args:
            error: The failed lookup.
        """
        self = Self(LibErrorKind.KERNEL, String(error))

    @staticmethod
    def from_kind(kind: ErrorKind, message: String) -> Self:
        """Retain the construction algorithm's typed refusal.

        Args:
            kind: The kernel category.
            message: The diagnostic for people.

        Returns:
            A KERNEL error with the original kind.
        """
        return Self(KernelError(kind, message))

    def _is_limit(self) -> Bool:
        return (self.kind == LibErrorKind.LIMIT
                or (self.kernel_kind and self.kernel_kind.value() == ErrorKind.LIMIT)
                or (self.check_fail and self.check_fail.value().kind == RefusalKind.LIMIT)
                or (self.refusal and self.refusal.value().kind == RefusalKind.LIMIT))

    def _is_context_scope(self) -> Bool:
        return (self.check_fail and self.check_fail.value().kind == RefusalKind.SCOPE
                and self.check_fail.value().detail == DETAIL_CONTEXT)

    def _with_message(self, message: String) -> LibError:
        var result = LibError(self.kind, message, self.kernel_kind)
        result.refusal = self.refusal
        result.check_fail = self.check_fail
        return result^

    def write_to(self, mut writer: Some[Writer]):
        """Write the kind, optional kernel kind, and message.

        Args:
            writer: The writer receiving the diagnostic.
        """
        writer.write(self.kind)
        if self.kernel_kind:
            writer.write("(", self.kernel_kind.value(), ")")
        writer.write(": ", self.message)


def from_refusal(refusal: Refusal) -> LibError:
    """Wrap a stateless checker refusal with its full row diagnostic.

    Args:
        refusal: The checker’s recorded failure.

    Returns:
        A `KERNEL` error. Its `refusal` retains the original structured value.
    """
    var result = LibError(LibErrorKind.KERNEL, String(refusal))
    result.refusal = refusal
    return result^


def from_check_fail(error: CheckFail) -> LibError:
    """Preserve a term checker's structured failure without assigning a proof-row coordinate (KC1.5).

    Args:
        error: The original checker failure.

    Returns:
        LIMIT for exhaustion, otherwise KERNEL with check_fail populated and refusal absent.
    """
    var result = LibError(LibErrorKind.LIMIT if error.kind == RefusalKind.LIMIT else LibErrorKind.KERNEL, String(error))
    result.check_fail = error
    return result^


def _case[T: Copyable, *Ts: Copyable](ref v: Variant[*Ts], what: StaticString) raises LibError -> ref[v] T:
    """Borrow the `T` alternative of a variant, or raise `SHAPE` naming `what`.

    The message is "Expected " followed by `what`, as each accessor reports it.
    """
    if not v.isa[T](): raise LibError(LibErrorKind.SHAPE, String("Expected ", what))
    return v.unsafe_get[T]()


def _kernel_error(prefix: StaticString, cause: LibError) -> LibError:
    # Add context without flattening the typed cause or discarding its checker coordinates.
    return cause._with_message(String(prefix, cause))


def _kernel_error(prefix: StaticString, cause: KernelError) -> LibError:
    return LibError(cause)._with_message(String(prefix, cause))


def _kernel_error(prefix: StaticString, cause: Refusal) -> LibError:
    return from_refusal(cause)._with_message(String(prefix, cause))


def _kernel_error(prefix: StaticString, cause: CheckFail) -> LibError:
    var result = LibError(LibErrorKind.KERNEL, String(prefix, cause), _kernel_kind(cause.kind))
    result.check_fail = cause
    return result^


def _kernel_error(prefix: StaticString, cause: BankError) -> LibError:
    return LibError(cause)._with_message(String(prefix, cause))


def _kernel_error[K: KeyElement & Writable](prefix: StaticString, cause: DictKeyError[K]) -> LibError:
    return LibError(cause)._with_message(String(prefix, cause))


def _kernel_kind(kind: RefusalKind) -> Optional[ErrorKind]:
    """Map a typed checker cause without consulting its display text."""
    match kind:
        case RefusalKind.MISMATCH:
            return ErrorKind.MISMATCH
        case RefusalKind.ILL_TYPED:
            return ErrorKind.ILL_TYPED
        case RefusalKind.SIDE_CONDITION:
            return ErrorKind.SIDE_CONDITION
        case RefusalKind.SCOPE:
            return ErrorKind.SCOPE
        case RefusalKind.DECLARATION:
            return ErrorKind.DECLARATION
        case RefusalKind.NAME_CLASH:
            return ErrorKind.NAME_CLASH
        case RefusalKind.LIMIT:
            return ErrorKind.LIMIT
        case RefusalKind.CAPACITY:
            return ErrorKind.CAPACITY
        case RefusalKind.STORAGE:
            return ErrorKind.STORAGE
        case RefusalKind.UNSUPPORTED:
            return ErrorKind.UNSUPPORTED
        case RefusalKind.INTERNAL:
            return ErrorKind.INTERNAL
        case _:
            return None


def _charge[context: StaticString = "", include_kind: Bool = False](
    mut budget: Budget, amount: UInt64 = 1
) raises LibError:
    """Charge library work before doing it; preserve the caller's spent budget."""
    try:
        budget.charge(amount)
    except error:
        comptime if include_kind:
            raise LibError(LibErrorKind.LIMIT, String(context, error))
        else:
            raise LibError(LibErrorKind.LIMIT, String(context, error.message))


def _is_limit(error: LibError) -> Bool:
    return error._is_limit()


def _is_context_scope(error: LibError) -> Bool:
    return error._is_context_scope()


def _classified_error(error: LibError, kind: LibErrorKind, message: String) -> LibError:
    # An operation may classify a refusal more specifically without flattening its cause.
    var result = error._with_message(message)
    result.kind = kind
    return result^
