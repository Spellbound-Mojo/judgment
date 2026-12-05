# error-regex: cannot implicitly convert 'Optional\[Pointer\[String, p\]\]'
"""A fresh scoped loan cannot be stored for a later poll."""
from fp.effects import IOContext, CancellationToken
from fp.effects.async_runtime.protocols import ScopedMachine, Step, Wait


@fieldwise_init
struct Retain[o: ImmOrigin](ScopedMachine):
    var saved: Optional[Pointer[String, Self.o]]
    comptime Input = String
    comptime Value = Int
    comptime Error = Int

    def poll[p: ImmOrigin](mut self, ref[p] value: String, context: IOContext[Int]) -> Step[Int, Int]:
        self.saved = Optional(Pointer(to=value))
        return .pending(Wait())


def main():
    var body = Retain[ImmUntrackedOrigin](None)
    var owner = String("scoped")
    _ = body.poll(owner, IOContext[Int](CancellationToken(), False))
