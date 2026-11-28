# expect: abandoned without being explicitly destroyed
"""A Store descriptor that a raising path drops does not compile."""
from std.ffi import c_int
from judgment_store._fd import _Fd


def read_first(fd: c_int) raises -> Int:
    var owned = _Fd(fd)
    if fd > 100:
        raise Error("refused before closing")
    return owned^.close()


def main() raises:
    print(read_first(3))
