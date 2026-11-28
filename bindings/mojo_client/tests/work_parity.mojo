"""The work the facade charges, through the Mojo client; `work_parity.py` must print the same through Python.

    python bindings/build_core.py --run bindings/mojo_client/tests/work_parity.mojo --include docs/examples

G1: the same calls charge the same work in both clients. An `int` in the Int64 range reaches `number(Int)` from
Python, as an integer literal does from Mojo; a larger one reaches `number(Integer)`.
"""

from apn_mojo import Integer

from judgment import Session, arrow
from judgment.exact import number
from arithmetic_theory import arithmetic_theory


def main() raises:
    var s = Session()
    var q = arithmetic_theory(s).rational
    print("start", s.work_remaining())
    _ = q.number(5)
    print("number(5)", s.work_remaining())
    _ = q.number(-123456789)
    print("number(-123456789)", s.work_remaining())
    _ = number(q, Integer("1000000000000000000000000000000"))
    print("number(10^30)", s.work_remaining())
    _ = q.rational(1, 3)
    print("rational(1, 3)", s.work_remaining())
    var T = s.declare_type("N.T")
    var zero = s.symbol("N.zero", T)
    var one = s.symbol("N.one", T)
    var add = s.symbol("N.add", arrow(T, arrow(T, T)))
    var mul = s.symbol("N.mul", arrow(T, arrow(T, T)))
    var n = s.arithmetic(T, zero, one, add, mul)
    var three = n.number(3)
    print("symbolic number(3)", three.format(), s.work_remaining())
