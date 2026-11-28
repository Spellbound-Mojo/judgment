"""Dependency categories and evidence levels of labels (`_dag_labels`), apart from the kernel.

The session's labels classify dependencies with these codes, in stable display order; no code needs the kernel's
state.
"""


comptime DEPENDENCY_CLASS_COUNT = 11
"""The number of `DependencyClass` codes (0 to 10)."""


@fieldwise_init
struct DependencyClass(Equatable, ImplicitlyCopyable, Writable):
    """Name a dependency category in stable label display order."""
    var code: UInt8
    """The category number; compare named constants instead."""
    comptime CORE = DependencyClass(0)
    """The core's propositional extensionality axiom."""
    comptime PROFILE_AXIOM = DependencyClass(1)
    """An explicitly registered semantic or classical axiom."""
    comptime LITERAL_KIND = DependencyClass(2)
    """A literal kind or an axiom registered as one of its laws."""
    comptime ACU = DependencyClass(3)
    """An ACU declaration or an axiom registered as one of its laws."""
    comptime DEFINITION = DependencyClass(4)
    """A definition, definitional extension, class, or generated fact."""
    comptime THEOREM = DependencyClass(5)
    """A Proven declaration whose dependencies are also labeled."""
    comptime INSTANCE = DependencyClass(6)
    """A class instance or an axiom registered as an instance witness."""
    comptime IMPORTED_STATEMENT = DependencyClass(7)
    """An unproved imported axiom with a named external source."""
    comptime EXTERNAL = DependencyClass(8)
    """An open hypothesis or tracked exported guard recorded as a claim."""
    comptime CHECKER = DependencyClass(9)
    """A reserved category; the pinned kernel admits no checkers."""
    comptime UNCLASSIFIED = DependencyClass(10)
    """A dependency with no structural or registered classification."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two categories.

        Args:
            other: The category to compare.

        Returns:
            True when their codes agree.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the category's stable name.

        Args:
            writer: The destination for the name.
        """
        var names: List[StaticString] = ["CORE", "PROFILE_AXIOM", "LITERAL_KIND", "ACU", "DEFINITION", "THEOREM", "INSTANCE", "IMPORTED_STATEMENT", "EXTERNAL", "CHECKER", "UNCLASSIFIED"]
        writer.write(names[Int(self.code)] if self.code <= Self.UNCLASSIFIED.code else "UNKNOWN")


@fieldwise_init
struct EvidenceLevel(Equatable, ImplicitlyCopyable, Writable):
    """Distinguish a checked judgment from an unexecuted recipe."""
    var code: UInt8
    """The level number; compare the named constants."""
    comptime CHECKED = EvidenceLevel(0)
    """The label was read from a live kernel judgment."""
    comptime UNCHECKED = EvidenceLevel(1)
    """The recipe has not supplied checked evidence; dependencies are unknown."""

    def __eq__(self, other: Self) -> Bool:
        """Compare checking levels.

        Args:
            other: The level to compare.

        Returns:
            True for matching codes.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the checking level.

        Args:
            writer: The destination for the name.
        """
        writer.write("CHECKED" if self == Self.CHECKED else "UNCHECKED" if self == Self.UNCHECKED else "UNKNOWN")
