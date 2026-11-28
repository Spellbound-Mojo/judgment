"""Return to an earlier theory while keeping historical theorem visibility."""

from judgment import Session


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var left = s.theorem("left", P == P)
    left.rfl()
    _ = left.finish()
    var branch = s.snapshot()

    var right = s.theorem("right", (P & P) == (P & P))
    right.rfl()
    _ = right.finish()
    s.checkout(branch)
    for name in s.find():
        print(name)
    print(branch.fact("left"))
