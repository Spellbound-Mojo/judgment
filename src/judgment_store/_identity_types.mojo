"""Domain-separated content keys and kernel-local declaration references."""
from std.collections import Array
from std.hash import Hasher
from termbank import Budget
from .errors import StoreError, StoreErrorKind
from termbank import Sha256


@fieldwise_init
struct Identity(Equatable, Hashable, ImplicitlyCopyable, Writable):
    """A 32-byte content key, never evidence that a declaration was checked."""

    var bytes: Array[UInt8, 32]
    """The SHA-256 digest in its original byte order."""

    def __init__(out self, *, copy: Self):
        """Copy the fixed-size key.

        Args:
            copy: The key to copy.
        """
        self.bytes = copy.bytes.copy()

    @staticmethod
    def from_hex(text: String) raises StoreError -> Identity:
        """Parse the 64 hexadecimal digits an identity is written as.

        This is the inverse of writing an identity: a manifest name, a
        `CURRENT` file's digits, or the hexadecimal part of a canonical
        provider name `judgment.stmt.<hex>`.

        Args:
            text: Exactly 64 hexadecimal digits, in either case.

        Returns:
            The identity whose bytes they denote.

        Raises:
            StoreError: `FORMAT` for any other text.
        """
        var digits = text.as_bytes()
        if len(digits) != 64: raise StoreError(StoreErrorKind.FORMAT, "an identity is 64 hexadecimal digits")
        var bytes = Array[UInt8, 32](fill=0)
        for i in range(64):
            var c = digits[i]
            var value: UInt8
            if c >= 48 and c <= 57:
                value = c - 48
            elif c >= 97 and c <= 102:
                value = c - 87
            elif c >= 65 and c <= 70:
                value = c - 55
            else:
                raise StoreError(StoreErrorKind.FORMAT, "an identity is 64 hexadecimal digits", i)
            if i % 2 == 0:
                bytes[i // 2] = value << 4
            else:
                bytes[i // 2] |= value
        return Identity(bytes^)

    def __eq__(self, other: Self) -> Bool:
        """Compare all digest bytes.

        Args:
            other: The content key to compare.

        Returns:
            Whether both keys contain the same bytes.
        """
        for i in range(32):
            if self.bytes[i] != other.bytes[i]:
                return False
        return True

    def __hash__[H: Hasher](self, mut hasher: H):
        """Hash the complete key for lookup tables.

        Parameters:
            H: The table's hasher.

        Args:
            hasher: The hash state to update.
        """
        for i in range(32):
            self.bytes[i].__hash__(hasher)

    def write_to(self, mut writer: Some[Writer]):
        """Write 64 lowercase hexadecimal digits.

        Args:
            writer: The destination.
        """
        var digits = String("0123456789abcdef")
        for i in range(32):
            var high = Int(self.bytes[i] >> 4)
            var low = Int(self.bytes[i] & 15)
            writer.write(digits[byte=high:high + 1], digits[byte=low:low + 1])


@fieldwise_init
struct Reference(Equatable, Hashable, ImplicitlyCopyable, Writable):
    """Name a declaration block or one of its derived parts (Definition I-1)."""

    var identity: Identity
    """The containing block's content key."""
    var part: UInt32
    """Zero for the block, or the specified one-based part number."""

    def __eq__(self, other: Self) -> Bool:
        """Compare a block identity and part number.

        Args:
            other: The reference to compare.

        Returns:
            Whether both references name the same part of the same block.
        """
        return self.identity == other.identity and self.part == other.part

    def __hash__[H: Hasher](self, mut hasher: H):
        """Hash both fields.

        Parameters:
            H: The table's hasher.

        Args:
            hasher: The hash state to update.
        """
        self.identity.__hash__(hasher)
        self.part.__hash__(hasher)

    def write_to(self, mut writer: Some[Writer]):
        """Write the identity followed by its part number.

        Args:
            writer: The destination.
        """
        writer.write(self.identity, ":", self.part)


def _identity_less(a: Identity, b: Identity) -> Bool:
    """Whether `a` is below `b` in byte order: the order of every identity list the Store writes."""
    for i in range(32):
        if a.bytes[i] != b.bytes[i]:
            return a.bytes[i] < b.bytes[i]
    return False


def identity(serialized: Span[UInt8, _]) -> Identity:
    """Hash declaration bytes with the version-one declaration domain.

    Args:
        serialized: Canonical declaration bytes; callers budget this linear work.

    Returns:
        SHA-256 of `judgment/decl/1`, a zero byte, and the serialization.
    """
    var state = Sha256()
    state.update(String("judgment/decl/1\0").as_bytes())
    state.update(serialized)
    return Identity(state^.finish())


def core_identity(name: String) -> Identity:
    """Hash a logic-core name with the version-one core domain.

    Args:
        name: The fully qualified core declaration name, encoded as UTF-8.

    Returns:
        SHA-256 of `judgment/core/1`, a zero byte, and the name.
    """
    var state = Sha256()
    state.update(String("judgment/core/1\0").as_bytes())
    state.update(name.as_bytes())
    return Identity(state^.finish())


def _spend(mut budget: Budget, amount: Int, offset: Optional[Int] = None) raises StoreError:
    try:
        budget.charge(UInt64(amount))
    except error:
        raise StoreError(StoreErrorKind.LIMIT, error.message, offset)
