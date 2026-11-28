"""An ST9 proof-DAG partition file: container kind 6 with ten sections.

`_st9_write_partition` assembles a partition from the contents of its
sections. Sections 1 to 4, 6, 7 and 9 are given as ST8.1 lays them out;
the DAG directory and blocks (sections 5 and 8) come from `_st9_encode`;
section 10 is the export table's content. Sections 5 and 8 are stored as
they are, since section 8's streams are compressed already; the others are
compressed as ST8.3 specifies.

`_st9_read_partition` checks the container, requires all ten sections and
returns owned inflated metadata and borrowed spans for raw sections 5 and 8.
The DAG sections and the export table are then read by `_st9_codec`; the
ST8.1 sections by their existing readers.
"""
from termbank import Budget
from .container import ContainerLimits, ContainerWriter, _KERNEL_COMMIT, _container_index
from .errors import StoreError, StoreErrorKind
from ._sections import _compress_section, _inflate_section
from ._st9_codec import _St9Encoded


comptime _ST9_KIND: UInt8 = 6
comptime _ST9_SECTIONS = 10
comptime _DIRECTORY = 5
comptime _BLOCKS = 8


@always_inline
def _stored_raw(tag: Int) -> Bool:
    """Whether section `tag` of a kind-6 partition is stored as it is."""
    return tag == _DIRECTORY or tag == _BLOCKS


def _st9_limits(limits: ContainerLimits) -> ContainerLimits:
    """`limits` with room for ten sections, as ST9.1 requires of a kind-6 reader."""
    var out = limits
    out.max_sections = max(out.max_sections, _ST9_SECTIONS)
    return out


struct _St9Sections(Movable):
    """The contents of a kind-6 partition's ten sections, by tag."""

    var contents: List[List[UInt8]]
    """`contents[tag - 1]`: inflated for compressed sections, as stored for sections 5 and 8."""

    def __init__(out self):
        self.contents = List[List[UInt8]](capacity=_ST9_SECTIONS)
        for _ in range(_ST9_SECTIONS):
            self.contents.append(List[UInt8]())

    def set(mut self, tag: Int, var data: List[UInt8]):
        self.contents[tag - 1] = data^


def _st9_write_partition(var sections: _St9Sections, dag: _St9Encoded, var exports: List[UInt8],
                         mut budget: Budget, limits: ContainerLimits = ContainerLimits()) raises StoreError -> List[UInt8]:
    """Assemble a kind-6 partition.

    Args:
        sections: The contents of sections 1 to 4, 6, 7 and 9 as ST8.1 lays them out; slots 5, 8 and 10 are replaced.
        dag: Section 5's directory and section 8's blocks.
        exports: Section 10's content, from `_st9_encode_exports`.
        budget: Charged for compression and for the container.
        limits: Container bounds; the section count is raised to ten.

    Returns:
        The partition file's bytes. Their SHA-256 is its name (ST7.1).

    Raises:
        StoreError: `LIMIT` for a section or container above its limit, or exhausted budget.
    """
    var bounds = _st9_limits(limits)
    sections.set(10, exports^)
    var writer = ContainerWriter(_ST9_KIND, _KERNEL_COMMIT, budget, bounds)
    for tag in range(1, _ST9_SECTIONS + 1):
        if tag == _DIRECTORY:
            writer.section(UInt32(tag), dag.directory, budget)
        elif tag == _BLOCKS:
            writer.section(UInt32(tag), dag.blocks, budget)
        else:
            writer.section(UInt32(tag), _compress_section(sections.contents[tag - 1][:], bounds.max_section_bytes, budget), budget)
    return writer^.finish(budget)


struct _St9ReadSections[o: Origin[mut=False]](Movable):
    """Owned inflated metadata and borrowed raw DAG sections of a validated partition.

    `contents` keeps the metadata indexed by tag minus one; raw slots stay empty.
    The directory and blocks cannot outlive or permit mutation of the input file.
    """

    var contents: List[List[UInt8]]
    var directory: Span[UInt8, Self.o]
    var blocks: Span[UInt8, Self.o]

    def __init__(out self, directory: Span[UInt8, Self.o], blocks: Span[UInt8, Self.o]):
        self.contents = List[List[UInt8]](length=_ST9_SECTIONS, fill=List[UInt8]())
        self.directory = directory
        self.blocks = blocks


def _st9_read_partition[o: Origin[mut=False]](data: Span[UInt8, o], mut budget: Budget,
                        limits: ContainerLimits = ContainerLimits(), metadata_only: Bool = False) raises StoreError -> _St9ReadSections[o]:
    """Check a kind-6 partition's container and return its sections' contents (ST9.8, step 2).

    `metadata_only` is the second pass of a fully decoded, pinned partition:
    it skips sections 5, 8 and 10, whose rows and export entries were already checked.
    All ten sections must still be present and the complete container digest must match.

    Raises:
        StoreError: `FORMAT` for another kind, a missing section or a
            malformed compressed section (offset in its payload); `DIGEST` for a
            container checksum mismatch; `VERSION` for another termbank
            format; `LIMIT` for size or budget.
    """
    var bounds = _st9_limits(limits)
    var reader = _container_index(data, budget, bounds)
    if reader.kind != _ST9_KIND:
        raise StoreError(StoreErrorKind.FORMAT, "not a proof-DAG partition (container kind 6)", 56)
    for tag in range(1, _ST9_SECTIONS + 1):
        if not reader.has_section(UInt32(tag)):
            raise StoreError(StoreErrorKind.FORMAT, String("proof-DAG partition lacks section ", tag), 57)
    var out = _St9ReadSections(data[:0] if metadata_only else reader.section(data, _DIRECTORY),
                               data[:0] if metadata_only else reader.section(data, _BLOCKS))
    for tag in range(1, _ST9_SECTIONS + 1):
        if metadata_only and (_stored_raw(tag) or tag == 10):
            continue
        if not _stored_raw(tag):
            var payload = reader.section(data, UInt32(tag))
            out.contents[tag - 1] = _inflate_section(payload, bounds.max_section_bytes, budget)
    return out^
