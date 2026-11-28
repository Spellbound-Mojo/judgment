"""Download and verify the pinned `judgment_mathlib` proof library from Mojo.

Mirrors Python's `judgment.fetch_mathlib(dest=None)` by invoking the shared
`judgment-fetch-mathlib` helper without shell interpolation and without linking
network or compression libraries into `libjudgment`.
"""

from std.collections import Array
from std.ffi import c_int, c_size_t, c_ssize_t, external_call, get_errno
from std.os import getenv
from std.pathlib import Path

comptime _EINTR: c_int = 4
comptime _MAX_OUTPUT = 65536


def _c_string(text: String) -> List[UInt8]:
    var out = List[UInt8](capacity=text.byte_length() + 1)
    for b in text.as_bytes():
        out.append(b)
    out.append(0)
    return out^


def _run_helper(mut args: List[List[UInt8]]) raises -> Tuple[Int, String]:
    """Run an argv vector directly via pipe + fork + execvp, capturing stdout."""
    var argv = List[Int](capacity=len(args) + 1)
    for i in range(len(args)):
        argv.append(Int(args[i].unsafe_ptr()))
    argv.append(0)

    var fds = Array[c_int, 2](fill=0)
    if external_call["pipe", c_int](fds.unsafe_ptr()) != 0:
        raise Error(String("fetch_mathlib: pipe failed: errno ", Int(get_errno().value)))

    var pid = external_call["fork", c_int]()
    if pid < 0:
        var err = Int(get_errno().value)
        _ = external_call["close", c_int](fds[0])
        _ = external_call["close", c_int](fds[1])
        raise Error(String("fetch_mathlib: fork failed: errno ", err))

    if pid == 0:
        _ = external_call["close", c_int](fds[0])
        _ = external_call["dup2", c_int](fds[1], c_int(1))
        _ = external_call["close", c_int](fds[1])
        _ = external_call["execvp", c_int](args[0].unsafe_ptr(), argv.unsafe_ptr())
        external_call["_exit", NoneType](c_int(127))

    _ = external_call["close", c_int](fds[1])
    var output = List[UInt8]()
    var chunk = Array[UInt8, 4096](fill=0)
    while True:
        var n = external_call["read", c_ssize_t](fds[0], chunk.unsafe_ptr(), c_size_t(4096))
        if n < 0:
            if get_errno().value == _EINTR:
                continue
            _ = external_call["close", c_int](fds[0])
            var status: c_int = 0
            _ = external_call["waitpid", c_int](pid, Pointer(to=status), c_int(0))
            raise Error(String("fetch_mathlib: read failed: errno ", Int(get_errno().value)))
        if n == 0:
            break
        var count = Int(n)
        if len(output) + count > _MAX_OUTPUT:
            _ = external_call["close", c_int](fds[0])
            var status: c_int = 0
            _ = external_call["waitpid", c_int](pid, Pointer(to=status), c_int(0))
            raise Error("fetch_mathlib: helper output exceeded 64 KiB")
        for i in range(count):
            output.append(chunk[i])
    _ = external_call["close", c_int](fds[0])

    var status: c_int = 0
    while external_call["waitpid", c_int](pid, Pointer(to=status), c_int(0)) < 0:
        if get_errno().value != _EINTR:
            raise Error(String("fetch_mathlib: waitpid failed: errno ", Int(get_errno().value)))

    _ = argv^
    var s = Int(status)
    var code = (s >> 8) & 0xFF if (s & 0x7F) == 0 else -(s & 0x7F)
    var text = String(unsafe_from_utf8=Span(output)) if len(output) > 0 else String()
    return (code, text^)


def _trim_newlines(text: String) -> String:
    var bytes = text.as_bytes()
    var end = len(bytes)
    while end > 0 and (bytes[end - 1] == 10 or bytes[end - 1] == 13):
        end -= 1
    if end == 0:
        return String()
    return String(unsafe_from_utf8=bytes[:end])


def _append_flags(mut args: List[List[UInt8]], dest: Optional[String]):
    args.append(_c_string("--print-path"))
    if dest:
        args.append(_c_string("--dest"))
        args.append(_c_string(dest.value()))


def _resolve_command(dest: Optional[String]) -> List[List[UInt8]]:
    var args = List[List[UInt8]]()
    var explicit = getenv("JUDGMENT_FETCH_MATHLIB")
    if explicit.byte_length() > 0:
        args.append(_c_string(explicit))
        _append_flags(args, dest)
        return args^

    var prefix = getenv("CONDA_PREFIX")
    if prefix.byte_length() > 0:
        var installed = String(prefix, "/bin/judgment-fetch-mathlib")
        if Path(installed).is_file():
            args.append(_c_string(installed))
            _append_flags(args, dest)
            return args^

    var local_script = String("bindings/python/judgment/_mathlib.py")
    if Path(local_script).is_file():
        var py = String(prefix, "/bin/python") if (prefix.byte_length() > 0 and Path(String(prefix, "/bin/python")).is_file()) else String("python3")
        args.append(_c_string(py))
        args.append(_c_string(local_script))
        _append_flags(args, dest)
        return args^

    args.append(_c_string("judgment-fetch-mathlib"))
    _append_flags(args, dest)
    return args^


def fetch_mathlib(dest: Optional[String] = None) raises -> String:
    """Download and verify the pinned `judgment_mathlib` proof library.

    When `dest` is omitted or `None`, installs into `$JUDGMENT_MATHLIB` if set,
    otherwise `$XDG_DATA_HOME/judgment_mathlib`, otherwise `~/.local/share/judgment_mathlib`.
    If the pinned version is already present and passes SHA-256 verification,
    returns the path immediately without downloading.

    Args:
        dest: Target directory for the library, or `None` for the default path.

    Returns:
        The path to the installed and verified library directory.

    Raises:
        Error: If downloading, extracting, or verifying the library fails.
    """
    var args = _resolve_command(dest)
    var code, out = _run_helper(args)
    if code == 127:
        # Fallback to `python -m judgment._mathlib` if `judgment-fetch-mathlib` is not on PATH.
        var prefix = getenv("CONDA_PREFIX")
        var py = String(prefix, "/bin/python") if (prefix.byte_length() > 0 and Path(String(prefix, "/bin/python")).is_file()) else String("python3")
        var fallback = List[List[UInt8]]()
        fallback.append(_c_string(py))
        fallback.append(_c_string("-m"))
        fallback.append(_c_string("judgment._mathlib"))
        _append_flags(fallback, dest)
        code, out = _run_helper(fallback)
    if code != 0:
        raise Error(String("fetch_mathlib failed with exit code ", code))
    var path = _trim_newlines(out)
    if path.byte_length() == 0:
        raise Error("fetch_mathlib helper did not report the installed path")
    return path^
