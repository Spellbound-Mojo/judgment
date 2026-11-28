# output: kernel ok: core.True is a proposition, and truth() proves it
"""Check that the stateless kernel and library session build and run."""

from judgment_shell import Session


def main() raises:
    var s = Session()
    var t = s.truth(s.base())
    if not t.statement().same_as(s.true_()):
        raise Error("truth() proved something else")
    print("kernel ok: core.True is a proposition, and truth() proves it")
