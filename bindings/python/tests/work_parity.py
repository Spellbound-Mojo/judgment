"""The Python twin of `bindings/mojo_client/tests/work_parity.mojo`: it must print the same."""

from judgment import Session, arrow
from arithmetic_theory import arithmetic_theory


def main():
    s = Session()
    q = arithmetic_theory(s).rational
    print("start", s.work_remaining())
    q.number(5)
    print("number(5)", s.work_remaining())
    q.number(-123456789)
    print("number(-123456789)", s.work_remaining())
    q.number(10 ** 30)
    print("number(10^30)", s.work_remaining())
    q.rational(1, 3)
    print("rational(1, 3)", s.work_remaining())
    T = s.declare_type("N.T")
    zero = s.symbol("N.zero", T)
    one = s.symbol("N.one", T)
    add = s.symbol("N.add", arrow(T, arrow(T, T)))
    mul = s.symbol("N.mul", arrow(T, arrow(T, T)))
    n = s.arithmetic(T, zero, one, add, mul)
    three = n.number(3)
    print("symbolic number(3)", three.format(), s.work_remaining())


main()
