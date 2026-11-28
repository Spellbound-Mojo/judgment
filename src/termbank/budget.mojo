"""The step budget charged by every input-dependent loop (T1.1, G3)."""
from .errors import BankError, BankErrorKind


@no_inline
def _exhausted(n: UInt64, remaining: UInt64) -> BankError:
    """Make the error of a charge the budget cannot pay, out of line, so that `charge` stays small enough to inline.

    Args:
        n: The steps asked for.
        remaining: The steps left.

    Returns:
        The `LIMIT` error.
    """
    return BankError(BankErrorKind.LIMIT, String("budget exhausted: needs ", n, ", has ", remaining))


@fieldwise_init
struct Budget(ImplicitlyCopyable, Writable):
    """A count of steps that a call may still take."""

    var remaining: UInt64
    """The steps left."""

    @always_inline
    def charge(mut self, n: UInt64) raises BankError:
        """Take `n` steps from the budget.

        Args:
            n: The steps to take.

        Raises:
            BankError: `LIMIT` when `n` exceeds what remains; `remaining` is then unchanged.
        """
        if n > self.remaining:
            raise _exhausted(n, self.remaining)
        self.remaining -= n

    def write_to(self, mut writer: Some[Writer]):
        """Write the remaining steps.

        Args:
            writer: The writer to write to.
        """
        writer.write("Budget(", self.remaining, ")")
