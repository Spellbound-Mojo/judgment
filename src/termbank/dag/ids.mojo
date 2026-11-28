"""Table tags, compact row ids, limits and index keys of `termbank.dag`."""
from std.collections import Array as InlineArray
from ..hash import mix64


comptime T_POOL = 0
"""The tag of `POOL`: byte strings."""
comptime T_HEAD = 1
"""The tag of `HEAD`: heads."""
comptime T_NODE = 2
"""The tag of `NODE`: types, terms, sorts and classes."""
comptime T_LOCAL = 3
"""The tag of `LOCAL`: locals."""
comptime T_CONTEXT = 4
"""The tag of `CONTEXT`: context frames."""
comptime T_HSET = 5
"""The tag of `HSET`: hypothesis sets."""
comptime T_DSET = 6
"""The tag of `DSET`: dependency sets."""
comptime T_SEGMENT = 7
"""The tag of `SEGMENT`: declaration segments."""
comptime T_DECL = 8
"""The tag of `DECL`: declarations."""
comptime T_THEORY = 9
"""The tag of `THEORY`: theories as version vectors."""
comptime T_PROOF = 10
"""The tag of `PROOF`: proof nodes."""
comptime T_FACT = 11
"""The pseudo-tag of the `FACT` annotation table; it takes no sequence number."""
comptime T_ANSWER = 12
"""The pseudo-tag of the `ANSWER` annotation table; it takes no sequence number."""
comptime TABLES = 11
"""The number of sequenced tables."""

comptime NONE: UInt32 = 0xFFFF_FFFF
"""No row: never a live id."""

comptime Seq = UInt64
"""A position in the commit sequence."""


@fieldwise_init
struct RowId[table: Int](Equatable, ImplicitlyCopyable, Intable, TrivialRegisterPassable, Writable):
    """A row's index in its table; `table` makes each table's ids a distinct type.

    Parameters:
        table: The table's tag.
    """

    var index: UInt32
    """The row's index: dense from 0 in commit order, or `NONE`."""

    @always_inline
    def __eq__(self, other: Self) -> Bool:
        """Compare two ids of one table.

        Args:
            other: The other id.

        Returns:
            True when both name the same row.
        """
        return self.index == other.index

    @always_inline
    def __int__(self) -> Int:
        """Read the index.

        Returns:
            The index as an `Int`.
        """
        return Int(self.index)

    @always_inline
    def is_none(self) -> Bool:
        """Tell whether this is the absent id.

        Returns:
            True when the index is `NONE`.
        """
        return self.index == NONE

    @staticmethod
    @always_inline
    def none() -> Self:
        """Make the absent id.

        Returns:
            The id whose index is `NONE`.
        """
        return Self(NONE)

    def write_to(self, mut writer: Some[Writer]):
        """Write the id as `<tag>:<index>`.

        Args:
            writer: The writer.
        """
        writer.write(Self.table, ":", self.index)


comptime PoolId = RowId[T_POOL]
"""A byte string's id."""
comptime HeadId = RowId[T_HEAD]
"""A head's id."""
comptime NodeId = RowId[T_NODE]
"""A type, term, sort or class node's id."""
comptime LocalId = RowId[T_LOCAL]
"""A local's id."""
comptime CtxId = RowId[T_CONTEXT]
"""A context frame's id."""
comptime HSetId = RowId[T_HSET]
"""A hypothesis set's id."""
comptime DSetId = RowId[T_DSET]
"""A dependency set's id."""
comptime SegId = RowId[T_SEGMENT]
"""A declaration segment's id."""
comptime DeclId = RowId[T_DECL]
"""A declaration's id."""
comptime TheoryId = RowId[T_THEORY]
"""A theory's id."""
comptime ProofId = RowId[T_PROOF]
"""A proof node's id."""
comptime FactId = RowId[T_FACT]
"""A verified fact's id."""
comptime AnswerId = RowId[T_ANSWER]
"""A snapshot answer's id."""


struct DagLimits(Copyable):
    """Capacity limits of a bank; each field is a maximum, and the defaults are the widest."""

    var rows: InlineArray[UInt32, TABLES]
    """The row limit of each sequenced table, at most 2³² − 1."""
    var operands: UInt64
    """The entry limit of each operand column."""
    var pool_bytes: UInt64
    """The byte limit of the pool."""
    var annotations: UInt32
    """The row limit of `FACT` and of `ANSWER`."""
    var first_segment_rows: UInt32
    """`C₀`: the rows of a table's first index segment."""
    var workspace_first_segment_rows: UInt32
    """`C₀` in a workspace."""
    var segment_rows: UInt32
    """`C_max`: the most rows of any index segment."""
    var segment_growth_shift: UInt8
    """Each index segment holds `2^shift` times the previous one's rows, up to `C_max`."""
    var reader_slots: UInt32
    """Epoch slots for readers."""
    var cache_bytes: UInt64
    """The spill frame cache's bytes, in 64 KiB frames: 64 MiB (1,024 frames) by default."""
    var memory_bytes: UInt64
    """The bank's memory share: the bytes its columns, index segments, filters and runs may hold."""

    def __init__(out self):
        """Make the widest limits."""
        self.rows = InlineArray[UInt32, TABLES](fill=NONE)
        self.operands = UInt64(1) << 40
        self.pool_bytes = UInt64(1) << 40
        self.annotations = NONE
        self.first_segment_rows = 65536
        self.workspace_first_segment_rows = 256
        self.segment_rows = 1048576
        self.segment_growth_shift = 1
        self.reader_slots = 128
        self.memory_bytes = UInt64.MAX
        self.cache_bytes = UInt64(64) << 20


comptime _KEY_MULTIPLIER: UInt64 = 0x9E3779B97F4A7C15
"""The fold's odd multiplier, as in `bank.mojo`."""


@always_inline
def fold(h: UInt64, x: UInt64) -> UInt64:
    """Fold a value into an index key, as `bank.mojo` does.

    Args:
        h: The key so far.
        x: The value.

    Returns:
        `(rotl(h, 5) ^ x) · 0x9E3779B97F4A7C15`, modulo 2⁶⁴.
    """
    return (((h << 5) | (h >> 59)) ^ x) * _KEY_MULTIPLIER


@always_inline
def finish_key(h: UInt64) -> UInt64:
    """Scramble a folded key with `mix64`, which is 0 in the `weak_hash` build.

    Args:
        h: The folded key.

    Returns:
        The 64-bit index key.
    """
    return mix64(h)
