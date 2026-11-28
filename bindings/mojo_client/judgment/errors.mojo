"""`LibError` as the facade reports it, rebuilt from the core's `jd_error` values."""

@fieldwise_init
struct LibErrorKind(Equatable, ImplicitlyCopyable, Writable):
    """Classify a library failure or a wrapped kernel refusal; the facade's kinds and codes."""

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
    """A freed, stale or foreign handle reached the prebuilt core."""
    comptime BUSY = LibErrorKind(9)
    """The session was busy with another call."""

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


@fieldwise_init
struct ErrorKind(Equatable, ImplicitlyCopyable, Writable):
    """The kernel's kind of a `KERNEL` refusal: its code and name as the core reports them."""

    var code: UInt8
    """The kernel kind's number."""
    var name: String
    """The kernel kind's name."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two kernel kinds.

        Args:
            other: The kind to compare with.

        Returns:
            True when the codes are equal.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the kind's name.

        Args:
            writer: The writer receiving the name.
        """
        writer.write(self.name)


struct LibError(Copyable, Movable, Writable):
    """Carry a library failure and, for a kernel refusal, its original kind."""

    var kind: LibErrorKind
    """The library's classification of the failure."""
    var message: String
    """A description for people; clients branch on the kinds."""
    var kernel_kind: Optional[ErrorKind]
    """The original kernel kind for a `KERNEL` refusal; otherwise absent."""

    def __init__(out self, kind: LibErrorKind, message: String, kernel_kind: Optional[ErrorKind] = None):
        """Make an error.

        Args:
            kind: The library error kind.
            message: The failure's description.
            kernel_kind: The original kernel kind for a `KERNEL` error.
        """
        self.kind = kind
        self.message = message
        self.kernel_kind = kernel_kind

    def write_to(self, mut writer: Some[Writer]):
        """Write the kind, optional kernel kind, and message.

        Args:
            writer: The writer receiving the diagnostic.
        """
        writer.write(self.kind)
        if self.kernel_kind:
            writer.write("(", self.kernel_kind.value(), ")")
        writer.write(": ", self.message)


@fieldwise_init
struct StoreErrorKind(Equatable, ImplicitlyCopyable, Writable):
    """Classify a Store failure; the Store's kinds and codes."""

    var code: UInt8
    """The kind's internal number; compare named kinds, not these numbers."""

    comptime FORMAT = StoreErrorKind(1)
    """A malformed input or manifest."""
    comptime DIGEST = StoreErrorKind(2)
    """A content hash that differs from the one recorded."""
    comptime IDENTITY = StoreErrorKind(3)
    """An identity that does not match its content."""
    comptime MISSING_DEPENDENCY = StoreErrorKind(4)
    """A dependency the library does not have."""
    comptime KERNEL = StoreErrorKind(5)
    """A kernel refusal, wrapped; the message keeps its kind."""
    comptime LIBRARY = StoreErrorKind(6)
    """A library-level failure."""
    comptime REPLAY = StoreErrorKind(7)
    """A stored proof that does not replay."""
    comptime VERSION = StoreErrorKind(8)
    """An unknown or unsupported version."""
    comptime LIMIT = StoreErrorKind(9)
    """An exhausted budget or capacity."""
    comptime IO = StoreErrorKind(10)
    """A file system failure."""
    comptime CONFLICT = StoreErrorKind(11)
    """A change that conflicts with the current version."""
    comptime LOCKED = StoreErrorKind(12)
    """A library another writer holds."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two kinds.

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
        comptime names = ["FORMAT", "DIGEST", "IDENTITY", "MISSING_DEPENDENCY", "KERNEL", "LIBRARY", "REPLAY",
                          "VERSION", "LIMIT", "IO", "CONFLICT", "LOCKED"]
        var i = Int(self.code) - 1
        if i >= 0 and i < 12:
            writer.write(materialize[names]()[i])
        else:
            writer.write("UNKNOWN")


struct StoreError(Copyable, Movable, Writable):
    """Report a Store failure with its category, diagnostic, and optional byte offset, as the Store does."""

    var kind: StoreErrorKind
    """The category callers should match on."""
    var message: String
    """A human-readable explanation."""
    var offset: Optional[Int]
    """The zero-based byte offset in the input, when the failure has one."""

    def __init__(out self, kind: StoreErrorKind, message: String, offset: Optional[Int] = None):
        """Make an error.

        Args:
            kind: The failure category.
            message: A description of the failure.
            offset: The input byte offset, or absent.
        """
        self.kind = kind
        self.message = message
        self.offset = offset

    def write_to(self, mut writer: Some[Writer]):
        """Write the category, optional byte offset, and diagnostic.

        Args:
            writer: The destination for the diagnostic.
        """
        writer.write(self.kind)
        if self.offset:
            writer.write(" at byte ", self.offset.value())
        writer.write(": ", self.message)
