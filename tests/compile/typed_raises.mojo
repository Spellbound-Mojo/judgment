# output: caught ILL_TYPED: argument 2 has type Prop, expected Scalar | ok 6 | propagated ILL_TYPED
"""Check that a function can raise a structured KernelError and callers can match on its kind."""


@fieldwise_init
struct ErrorKind(Equatable, ImplicitlyCopyable, Writable):
    var code: Int

    comptime ILL_TYPED = ErrorKind(1)
    comptime LIMIT = ErrorKind(2)

    def __eq__(self, other: Self) -> Bool:
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        if self == ErrorKind.ILL_TYPED:
            writer.write("ILL_TYPED")
        else:
            writer.write("LIMIT")


@fieldwise_init
struct KernelError(Copyable, Movable, Writable):
    var kind: ErrorKind
    var message: String

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.kind, ": ", self.message)


def check_argument(index: Int) raises KernelError -> Int:
    if index == 2:
        raise KernelError(ErrorKind.ILL_TYPED, "argument 2 has type Prop, expected Scalar")
    return index + 5


def forward(index: Int) raises KernelError -> Int:
    return check_argument(index)


def main():
    var out = String()
    try:
        _ = check_argument(2)
    except e:
        if e.kind == ErrorKind.ILL_TYPED:
            out.write("caught ", e)
    try:
        out.write(" | ok ", forward(1))
    except e:
        out.write(" | unexpected ", e)
    try:
        _ = forward(2)
    except e:
        out.write(" | propagated ", e.kind)
    print(out)
