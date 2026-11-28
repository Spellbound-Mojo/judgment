# expect: cannot call function that may raise 'Error' in context that supports an error type of 'KernelError'
"""A kernel function that raises KernelError must convert errors from apn_mojo; calling them directly does not compile."""

from apn_mojo import Rational


@fieldwise_init
struct KernelError(Copyable, Movable, Writable):
    var message: String

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.message)


def add_literals(a: Rational, b: Rational) raises KernelError -> Rational:
    return a + b


def main():
    try:
        print(add_literals(Rational(1, 3), Rational(1, 6)))
    except e:
        print(e)
