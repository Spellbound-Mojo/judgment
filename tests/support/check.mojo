"""Assertion helpers: a test records failures and raises at the end if any (T1.1)."""
from std.sys import get_defined_string

from judgment_core import ErrorKind
from termbank import BankErrorKind

comptime TEST_VARIANT = get_defined_string["TEST_VARIANT", ""]()
"""The test build the program is compiled for, or empty for the plain build (K1.13)."""
comptime WEAK_HASH_BUILD = TEST_VARIANT == "weak_hash"
"""Whether every structural hash is 0: each intern then probes every node of its index, so deep inputs are cut down."""


struct Checker(Movable):
    """Counts checks and failures for one test program."""

    var name: String
    """The test's name, printed with each failure."""
    var checks: Int
    """How many checks ran."""
    var failures: Int
    """How many checks failed."""

    def __init__(out self, name: String):
        """Start a test.

        Args:
            name: The test's name.
        """
        self.name = name
        self.checks = 0
        self.failures = 0

    def check(mut self, condition: Bool, what: String):
        """Record a check.

        Args:
            condition: Whether it passed.
            what: What was checked, printed on failure.
        """
        self.checks += 1
        if not condition:
            self.failures += 1
            print(self.name, "FAILED:", what)

    def fail(mut self, what: String):
        """Record a failed check.

        Args:
            what: What went wrong.
        """
        self.check(False, what)

    def equal(mut self, got: UInt64, want: UInt64, what: String):
        """Check that two unsigned values are equal.

        Args:
            got: The value computed.
            want: The expected value.
            what: What was checked.
        """
        self.check(got == want, String(what, ": got ", hex(got), ", want ", hex(want)))

    def equal_int(mut self, got: Int, want: Int, what: String):
        """Check that two integers are equal.

        Args:
            got: The value computed.
            want: The expected value.
            what: What was checked.
        """
        self.check(got == want, String(what, ": got ", got, ", want ", want))

    def kind(mut self, got: BankErrorKind, want: BankErrorKind, what: String):
        """Check that an error has the expected kind.

        Args:
            got: The kind raised.
            want: The expected kind.
            what: What was checked.
        """
        self.check(got == want, String(what, ": raised ", got, ", want ", want))

    def error_kind(mut self, got: ErrorKind, want: ErrorKind, what: String):
        """Check that a kernel error has the expected kind.

        Args:
            got: The kind raised.
            want: The expected kind.
            what: What was checked.
        """
        self.check(got == want, String(what, ": raised ", got, ", want ", want))

    def finish(self) raises:
        """Print the summary, and raise if any check failed: a test's `main` then exits with a nonzero status, and the suite's driver reports the test as failed (T1.1).

        Raises:
            Error: When a check failed.
        """
        if self.failures > 0:
            print(self.name, ":", self.failures, "of", self.checks, "checks failed")
            raise Error(String(self.name, ": ", self.failures, " of ", self.checks, " checks failed"))
        print(self.name, ":", self.checks, "checks passed")
