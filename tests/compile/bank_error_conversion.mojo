# output: ok 4 | LIMIT: budget exhausted | INTERNAL: termbank ARITY: lam takes 2 arguments | INTERNAL: termbank INTERNAL: two distinct nodes compare equal
"""Check that a raises-KernelError function can call a raises-BankError function, converting implicitly."""


@fieldwise_init
struct BankErrorKind(Equatable, ImplicitlyCopyable, Writable):
    var code: Int

    comptime CAPACITY = BankErrorKind(1)
    comptime LIMIT = BankErrorKind(2)
    comptime ARITY = BankErrorKind(3)
    comptime INTERNAL = BankErrorKind(8)

    def __eq__(self, other: Self) -> Bool:
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        if self == BankErrorKind.CAPACITY:
            writer.write("CAPACITY")
        elif self == BankErrorKind.LIMIT:
            writer.write("LIMIT")
        elif self == BankErrorKind.INTERNAL:
            writer.write("INTERNAL")
        else:
            writer.write("ARITY")


@fieldwise_init
struct BankError(Copyable, Movable, Writable):
    var kind: BankErrorKind
    var message: String

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.kind, ": ", self.message)


@fieldwise_init
struct ErrorKind(Equatable, ImplicitlyCopyable, Writable):
    var code: Int

    comptime CAPACITY = ErrorKind(1)
    comptime LIMIT = ErrorKind(2)
    comptime INTERNAL = ErrorKind(3)

    def __eq__(self, other: Self) -> Bool:
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        if self == ErrorKind.CAPACITY:
            writer.write("CAPACITY")
        elif self == ErrorKind.LIMIT:
            writer.write("LIMIT")
        else:
            writer.write("INTERNAL")


@fieldwise_init
struct KernelError(Copyable, Movable, Writable):
    var kind: ErrorKind
    var message: String

    @implicit
    def __init__(out self, error: BankError):
        """Convert a termbank error: CAPACITY and LIMIT keep their kind, anything else is a kernel bug."""
        if error.kind == BankErrorKind.CAPACITY:
            self.kind = ErrorKind.CAPACITY
            self.message = error.message
        elif error.kind == BankErrorKind.LIMIT:
            self.kind = ErrorKind.LIMIT
            self.message = error.message
        elif error.kind == BankErrorKind.INTERNAL:
            self.kind = ErrorKind.INTERNAL
            self.message = String("termbank ", error.kind, ": ", error.message)
        else:
            self.kind = ErrorKind.INTERNAL
            self.message = String("termbank ", error.kind, ": ", error.message)

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.kind, ": ", self.message)


def charge(remaining: Int, amount: Int) raises BankError -> Int:
    if amount > remaining:
        raise BankError(BankErrorKind.LIMIT, "budget exhausted")
    return remaining - amount


def intern_lam(arg_count: Int) raises BankError -> Int:
    if arg_count != 2:
        raise BankError(BankErrorKind.ARITY, "lam takes 2 arguments")
    return 7


def compare_broken() raises BankError -> Int:
    raise BankError(BankErrorKind.INTERNAL, "two distinct nodes compare equal")


def kernel_compare() raises KernelError -> Int:
    return compare_broken()


def kernel_step(remaining: Int, amount: Int) raises KernelError -> Int:
    return charge(remaining, amount)


def kernel_build(arg_count: Int) raises KernelError -> Int:
    return intern_lam(arg_count)


def main():
    var out = String()
    try:
        out.write("ok ", kernel_step(5, 1))
    except e:
        out.write("unexpected ", e)
    try:
        _ = kernel_step(1, 5)
    except e:
        if e.kind == ErrorKind.LIMIT:
            out.write(" | ", e)
    try:
        _ = kernel_build(3)
    except e:
        if e.kind == ErrorKind.INTERNAL:
            out.write(" | ", e)
    try:
        _ = kernel_compare()
    except e:
        if e.kind == ErrorKind.INTERNAL:
            out.write(" | ", e)
    print(out)
