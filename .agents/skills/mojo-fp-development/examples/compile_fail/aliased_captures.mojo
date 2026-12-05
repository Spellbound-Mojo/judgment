# error-regex: aliasing values passed mutably to 'acquire' argument and passed mutably to 'release' argument
"""Two stored callbacks cannot both mutably borrow the same counter."""
from fp.effects import resource


def main():
    var calls = 0
    def acquire() {mut calls} -> Int:
        calls += 1
        return 7

    def release(var value: Int) {mut calls} -> NoneType:
        calls += 1
        return None

    _ = resource[Int](acquire, release)
