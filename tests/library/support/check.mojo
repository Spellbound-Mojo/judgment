"""Count assertions and fail the program when any check fails."""


struct Checker(Movable):
    """Collect failures for one test program, following the kernel's test harness."""

    var name: String
    """The test program's name, included in diagnostics."""
    var checks: Int
    """The number of assertions evaluated."""
    var failures: Int
    """The number of assertions that failed."""

    def __init__(out self, name: String):
        """Start a named test program.

        Args:
            name: The label for diagnostics and the summary.
        """
        self.name = name
        self.checks = 0
        self.failures = 0

    def check(mut self, condition: Bool, what: String):
        """Record an assertion and print its description if it fails.

        Args:
            condition: Whether the assertion holds.
            what: The assertion's description.
        """
        self.checks += 1
        if not condition:
            self.failures += 1
            print(self.name, "FAILED:", what)

    def finish(self) raises:
        """Report the count and raise when a check failed.

        Raises:
            Error: When at least one assertion failed.
        """
        if self.failures:
            raise Error(String(self.name, ": ", self.failures, " of ", self.checks, " checks failed"))
        print(self.name, ":", self.checks, "checks passed")
