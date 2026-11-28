# output: 2^100 + 1 = 1267650600228229401496703205377; 3/4 - 5/6 = -1/12; -1/12 < 0: True
"""Check that the locked community-channel apn_mojo runs with the kernel's toolchain."""

from apn_mojo import Integer, Rational


def main() raises:
    var big = Integer(2) ** 100 + Integer(1)
    var q = Rational(3, 4) - Rational(5, 6)
    print("2^100 + 1 = ", big, "; 3/4 - 5/6 = ", q, "; -1/12 < 0: ", q < Rational(0), sep="")
