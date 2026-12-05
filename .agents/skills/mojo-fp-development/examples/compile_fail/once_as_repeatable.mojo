# error-regex: mut_ref requires a repeatable library callable
"""Borrowing a one-shot callback cannot make it repeatable."""
from fp.callables import mut_ref
from callback_selection import OwnedSum


def main():
    var callback = OwnedSum(List[Int]([1, 2]))
    _ = mut_ref(callback)
