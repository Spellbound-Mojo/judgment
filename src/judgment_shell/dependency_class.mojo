"""Closed dependency categories and evidence levels, apart from the kernel.

Codes and display names retain their external order (E-1 and E-2). Native
values are closed alternatives; decode external bytes with from_code().
"""
from fp.adt import Cases, Choice, Data, Value
from fp.data import Err, Ok, Result
from fp.matching import `match` as _match
from .errors import LibError, LibErrorKind


comptime DEPENDENCY_CLASS_COUNT = 11
"""The number of dependency categories, with stable codes 0 through 10."""


@fieldwise_init
struct _DependencyCore(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyProfileAxiom(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyLiteralKind(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyAcu(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyDefinition(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyTheorem(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyInstance(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyImportedStatement(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyExternal(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyChecker(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _DependencyUnclassified(ImplicitlyCopyable):
    pass


struct _DependencyForm(Data):
    comptime Layer[R: Value] = Cases[_DependencyCore, _DependencyProfileAxiom, _DependencyLiteralKind, _DependencyAcu, _DependencyDefinition, _DependencyTheorem, _DependencyInstance, _DependencyImportedStatement, _DependencyExternal, _DependencyChecker, _DependencyUnclassified]


def _dependency_core_code(value: _DependencyCore) -> UInt8:
    return 0


def _dependency_core_name(value: _DependencyCore) -> StaticString:
    return "CORE"


def _dependency_profile_axiom_code(value: _DependencyProfileAxiom) -> UInt8:
    return 1


def _dependency_profile_axiom_name(value: _DependencyProfileAxiom) -> StaticString:
    return "PROFILE_AXIOM"


def _dependency_literal_kind_code(value: _DependencyLiteralKind) -> UInt8:
    return 2


def _dependency_literal_kind_name(value: _DependencyLiteralKind) -> StaticString:
    return "LITERAL_KIND"


def _dependency_acu_code(value: _DependencyAcu) -> UInt8:
    return 3


def _dependency_acu_name(value: _DependencyAcu) -> StaticString:
    return "ACU"


def _dependency_definition_code(value: _DependencyDefinition) -> UInt8:
    return 4


def _dependency_definition_name(value: _DependencyDefinition) -> StaticString:
    return "DEFINITION"


def _dependency_theorem_code(value: _DependencyTheorem) -> UInt8:
    return 5


def _dependency_theorem_name(value: _DependencyTheorem) -> StaticString:
    return "THEOREM"


def _dependency_instance_code(value: _DependencyInstance) -> UInt8:
    return 6


def _dependency_instance_name(value: _DependencyInstance) -> StaticString:
    return "INSTANCE"


def _dependency_imported_statement_code(value: _DependencyImportedStatement) -> UInt8:
    return 7


def _dependency_imported_statement_name(value: _DependencyImportedStatement) -> StaticString:
    return "IMPORTED_STATEMENT"


def _dependency_external_code(value: _DependencyExternal) -> UInt8:
    return 8


def _dependency_external_name(value: _DependencyExternal) -> StaticString:
    return "EXTERNAL"


def _dependency_checker_code(value: _DependencyChecker) -> UInt8:
    return 9


def _dependency_checker_name(value: _DependencyChecker) -> StaticString:
    return "CHECKER"


def _dependency_unclassified_code(value: _DependencyUnclassified) -> UInt8:
    return 10


def _dependency_unclassified_name(value: _DependencyUnclassified) -> StaticString:
    return "UNCLASSIFIED"


struct DependencyClass(Equatable, ImplicitlyCopyable, Writable):
    """Name one of the dependency categories in stable display order."""

    var _form: Choice[_DependencyForm]

    comptime CORE = DependencyClass(form=Choice[_DependencyForm](_DependencyCore()))
    """The core's propositional extensionality axiom."""

    comptime PROFILE_AXIOM = DependencyClass(form=Choice[_DependencyForm](_DependencyProfileAxiom()))
    """An explicitly registered semantic or classical axiom."""

    comptime LITERAL_KIND = DependencyClass(form=Choice[_DependencyForm](_DependencyLiteralKind()))
    """A literal kind or an axiom registered as one of its laws."""

    comptime ACU = DependencyClass(form=Choice[_DependencyForm](_DependencyAcu()))
    """An ACU declaration or an axiom registered as one of its laws."""

    comptime DEFINITION = DependencyClass(form=Choice[_DependencyForm](_DependencyDefinition()))
    """A definition, definitional extension, class, or generated fact."""

    comptime THEOREM = DependencyClass(form=Choice[_DependencyForm](_DependencyTheorem()))
    """A Proven declaration whose dependencies are also labeled."""

    comptime INSTANCE = DependencyClass(form=Choice[_DependencyForm](_DependencyInstance()))
    """A class instance or an axiom registered as an instance witness."""

    comptime IMPORTED_STATEMENT = DependencyClass(form=Choice[_DependencyForm](_DependencyImportedStatement()))
    """An unproved imported axiom with a named external source."""

    comptime EXTERNAL = DependencyClass(form=Choice[_DependencyForm](_DependencyExternal()))
    """An open hypothesis or tracked exported guard recorded as a claim."""

    comptime CHECKER = DependencyClass(form=Choice[_DependencyForm](_DependencyChecker()))
    """A reserved category; the pinned kernel admits no checkers."""

    comptime UNCLASSIFIED = DependencyClass(form=Choice[_DependencyForm](_DependencyUnclassified()))
    """A dependency with no structural or registered classification."""

    def __init__(out self, *, form: Choice[_DependencyForm]):
        """Internal constructor from a closed alternative.

        Args:
            form: One of the declared alternatives.
        """
        self._form = form

    def __init__(out self, code: UInt8) raises LibError:
        """Validate a legacy numeric code.

        Args:
            code: The stable external code.

        Raises:
            LibError: SHAPE when the code does not name an alternative.
        """
        self = Self.from_code(code).raise_on_err()

    @staticmethod
    def from_code(code: UInt8) -> Result[Self, LibError]:
        """Decode an external byte without admitting an unknown alternative.

        Args:
            code: The stable external code.

        Returns:
            The closed value, or SHAPE for an unknown code.
        """
        if code == 0:
            return Ok(Self.CORE)
        if code == 1:
            return Ok(Self.PROFILE_AXIOM)
        if code == 2:
            return Ok(Self.LITERAL_KIND)
        if code == 3:
            return Ok(Self.ACU)
        if code == 4:
            return Ok(Self.DEFINITION)
        if code == 5:
            return Ok(Self.THEOREM)
        if code == 6:
            return Ok(Self.INSTANCE)
        if code == 7:
            return Ok(Self.IMPORTED_STATEMENT)
        if code == 8:
            return Ok(Self.EXTERNAL)
        if code == 9:
            return Ok(Self.CHECKER)
        if code == 10:
            return Ok(Self.UNCLASSIFIED)
        return Err(LibError(LibErrorKind.SHAPE, "unknown DependencyClass code"))

    def code(self) -> UInt8:
        """Read the stable external code.

        Returns:
            The numeric encoding of this alternative.
        """
        return _match(self._form,
            _dependency_core_code,
            _dependency_profile_axiom_code,
            _dependency_literal_kind_code,
            _dependency_acu_code,
            _dependency_definition_code,
            _dependency_theorem_code,
            _dependency_instance_code,
            _dependency_imported_statement_code,
            _dependency_external_code,
            _dependency_checker_code,
            _dependency_unclassified_code,
        )

    def __eq__(self, other: Self) -> Bool:
        """Compare closed alternatives.

        Args:
            other: The other value.

        Returns:
            True when both select the same alternative.
        """
        return self._form.tag() == other._form.tag()

    def write_to(self, mut writer: Some[Writer]):
        """Write the stable display name.

        Args:
            writer: The destination for the name.
        """
        writer.write(_match(self._form,
            _dependency_core_name,
            _dependency_profile_axiom_name,
            _dependency_literal_kind_name,
            _dependency_acu_name,
            _dependency_definition_name,
            _dependency_theorem_name,
            _dependency_instance_name,
            _dependency_imported_statement_name,
            _dependency_external_name,
            _dependency_checker_name,
            _dependency_unclassified_name,
        ))


@fieldwise_init
struct _EvidenceChecked(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _EvidenceUnchecked(ImplicitlyCopyable):
    pass


struct _EvidenceForm(Data):
    comptime Layer[R: Value] = Cases[_EvidenceChecked, _EvidenceUnchecked]


def _evidence_checked_code(value: _EvidenceChecked) -> UInt8:
    return 0


def _evidence_checked_name(value: _EvidenceChecked) -> StaticString:
    return "CHECKED"


def _evidence_unchecked_code(value: _EvidenceUnchecked) -> UInt8:
    return 1


def _evidence_unchecked_name(value: _EvidenceUnchecked) -> StaticString:
    return "UNCHECKED"


struct EvidenceLevel(Equatable, ImplicitlyCopyable, Writable):
    """Distinguish checked evidence from an unexecuted recipe."""

    var _form: Choice[_EvidenceForm]

    comptime CHECKED = EvidenceLevel(form=Choice[_EvidenceForm](_EvidenceChecked()))
    """The label was read from a live kernel judgment."""

    comptime UNCHECKED = EvidenceLevel(form=Choice[_EvidenceForm](_EvidenceUnchecked()))
    """The recipe has not supplied checked evidence; dependencies are unknown."""

    def __init__(out self, *, form: Choice[_EvidenceForm]):
        """Internal constructor from a closed alternative.

        Args:
            form: One of the declared alternatives.
        """
        self._form = form

    def __init__(out self, code: UInt8) raises LibError:
        """Validate a legacy numeric code.

        Args:
            code: The stable external code.

        Raises:
            LibError: SHAPE when the code does not name an alternative.
        """
        self = Self.from_code(code).raise_on_err()

    @staticmethod
    def from_code(code: UInt8) -> Result[Self, LibError]:
        """Decode an external byte without admitting an unknown alternative.

        Args:
            code: The stable external code.

        Returns:
            The closed value, or SHAPE for an unknown code.
        """
        if code == 0:
            return Ok(Self.CHECKED)
        if code == 1:
            return Ok(Self.UNCHECKED)
        return Err(LibError(LibErrorKind.SHAPE, "unknown EvidenceLevel code"))

    def code(self) -> UInt8:
        """Read the stable external code.

        Returns:
            The numeric encoding of this alternative.
        """
        return _match(self._form,
            _evidence_checked_code,
            _evidence_unchecked_code,
        )

    def __eq__(self, other: Self) -> Bool:
        """Compare closed alternatives.

        Args:
            other: The other value.

        Returns:
            True when both select the same alternative.
        """
        return self._form.tag() == other._form.tag()

    def write_to(self, mut writer: Some[Writer]):
        """Write the stable display name.

        Args:
            writer: The destination for the name.
        """
        writer.write(_match(self._form,
            _evidence_checked_name,
            _evidence_unchecked_name,
        ))
