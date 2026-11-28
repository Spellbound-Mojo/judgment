# expect: cannot call function that may raise 'Error' in context that supports an error type of 'LibError'
"""A plain Error cannot escape a library's typed error boundary (L1.1)."""

from judgment_shell import LibError


def plain_failure() raises:
    raise Error("plain failure")


def library_failure() raises LibError:
    plain_failure()


def main() raises:
    library_failure()
