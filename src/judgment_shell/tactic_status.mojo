"""Closed outcomes shared by tactic reports and proof search."""

from fp.adt import Cases, Choice, Data, Value
from fp.data import Err, Ok, Result
from fp.matching import `match` as _match
from .errors import LibError, LibErrorKind


@fieldwise_init
struct _Solved(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _Progress(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _NoChange(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _NoMatch(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _Exhausted(ImplicitlyCopyable):
    pass


struct _StatusForm(Data):
    comptime Layer[R: Value] = Cases[_Solved, _Progress, _NoChange, _NoMatch, _Exhausted]


def _label_solved(value: _Solved) -> String:
    return "solved"


def _label_progress(value: _Progress) -> String:
    return "progress"


def _label_no_change(value: _NoChange) -> String:
    return "no_change"


def _label_no_match(value: _NoMatch) -> String:
    return "no_match"


def _label_resource_exhausted(value: _Exhausted) -> String:
    return "resource_exhausted"


def _successful_solved(value: _Solved) -> Bool:
    return True


def _successful_progress(value: _Progress) -> Bool:
    return True


def _successful_nochange(value: _NoChange) -> Bool:
    return True


def _successful_nomatch(value: _NoMatch) -> Bool:
    return False


def _successful_exhausted(value: _Exhausted) -> Bool:
    return False


struct TacticStatus(ImplicitlyCopyable, Equatable, Writable):
    """One of the five execution outcomes; a status alone is never proof evidence.

    Existing string labels remain available through label(). Decode external
    labels with from_label(); unknown strings cannot create a status.
    """

    var _form: Choice[_StatusForm]

    comptime SOLVED = TacticStatus(Choice[_StatusForm](_Solved()))
    """Every reached goal is closed; publication still requires finish."""
    comptime PROGRESS = TacticStatus(Choice[_StatusForm](_Progress()))
    """The attempt leaves outstanding goals after making progress."""
    comptime NO_CHANGE = TacticStatus(Choice[_StatusForm](_NoChange()))
    """The attempt succeeds without logical progress."""
    comptime NO_MATCH = TacticStatus(Choice[_StatusForm](_NoMatch()))
    """The program does not match its goal."""
    comptime RESOURCE_EXHAUSTED = TacticStatus(Choice[_StatusForm](_Exhausted()))
    """The attempt exhausts its allowance or is stopped."""

    def __init__(out self, form: Choice[_StatusForm]):
        """Internal constructor from a closed alternative.

        Args:
            form: One of the five status alternatives.
        """
        self._form = form

    @staticmethod
    def from_label(label: String) -> Result[Self, LibError]:
        """Validate an existing external status label.

        Args:
            label: One of solved, progress, no_change, no_match, or resource_exhausted.

        Returns:
            The status, or SHAPE for any other spelling.
        """
        if label == "solved":
            return Ok(Self.SOLVED)
        if label == "progress":
            return Ok(Self.PROGRESS)
        if label == "no_change":
            return Ok(Self.NO_CHANGE)
        if label == "no_match":
            return Ok(Self.NO_MATCH)
        if label == "resource_exhausted":
            return Ok(Self.RESOURCE_EXHAUSTED)
        return Err(LibError(LibErrorKind.SHAPE, "unknown tactic status label"))

    def label(self) -> String:
        """Read the stable external spelling of this outcome.

        Returns:
            The existing lowercase status label.
        """
        return _match(self._form,
            _label_solved,
            _label_progress,
            _label_no_change,
            _label_no_match,
            _label_resource_exhausted,
        )

    def is_success(self) -> Bool:
        """Classify an execution outcome.

        Returns:
            True for solved, progress, or no_change.
        """
        return _match(self._form,
            _successful_solved,
            _successful_progress,
            _successful_nochange,
            _successful_nomatch,
            _successful_exhausted,
        )

    def __eq__(self, other: Self) -> Bool:
        """Compare closed outcomes.

        Args:
            other: The other outcome.

        Returns:
            Whether both values select the same alternative.
        """
        return self._form.tag() == other._form.tag()

    def write_to(self, mut writer: Some[Writer]):
        """Write the stable status label.

        Args:
            writer: Destination for the label.
        """
        writer.write(self.label())
