# expect: 'Expr' does not implement the '__bool__' method
from judgment_shell import Session


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    if P == Q:
        print("symbolic equality must never become a Boolean test")
