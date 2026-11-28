"""Theorem names (library theory, Definitions L-3a and L-3b; ST6.5 version 6; ST9.9).

A source's five names (prover, release, session, theory, full name) give
a *long name*, the session, a `.` and the full name, and from it a library
name: the override table's entry for the long name, or its normalized name.
A library name is `.`-joined components, each `[a-z][a-z0-9_]*`, whose
first is not `judgment`.
"""

from std.collections import Dict
from .errors import StoreError, StoreErrorKind


def _long_name(source: List[String]) raises StoreError -> String:
    """The session, a `.` and the full name of a source's five names (ST6.5 version 6)."""
    if len(source) != 5:
        raise StoreError(StoreErrorKind.FORMAT, "a source is five names")
    return String(source[2], ".", source[4])


@always_inline
def _lower(c: UInt8) -> Bool:
    return c >= 97 and c <= 122


@always_inline
def _upper(c: UInt8) -> Bool:
    return c >= 65 and c <= 90


@always_inline
def _digit(c: UInt8) -> Bool:
    return c >= 48 and c <= 57


def _is_component(c: Span[UInt8, _]) -> Bool:
    """`[a-z][a-z0-9_]*`."""
    if len(c) == 0 or not _lower(c[0]):
        return False
    for x in c:
        if not (_lower(x) or _digit(x) or x == 95):
            return False
    return True


def _is_library_name(name: String) -> Bool:
    """Definition L-3a: one or more `.`-joined components, each `[a-z][a-z0-9_]*`, the first not `judgment`."""
    var b = name.as_bytes()
    var start = 0
    var first = True
    for i in range(len(b) + 1):
        if i == len(b) or b[i] == 46:
            if not _is_component(b[start:i]):
                return False
            if first and String(unsafe_from_utf8=b[start:i]) == "judgment":
                return False
            first = False
            start = i + 1
    return True


def _normalized_component(c: Span[UInt8, _]) -> Optional[String]:
    """Definition L-3b's steps 1 to 6 on one component; None when the result is not `[a-z][a-z0-9_]*`."""
    var x = List[UInt8]()
    for b in c:
        x.append(b)
    # 1. A trailing `(n)` becomes `_n`.
    var suffix = List[UInt8]()
    if len(x) >= 3 and x[len(x) - 1] == 41:
        var open = len(x) - 2
        while open >= 0 and _digit(x[open]):
            open -= 1
        if open >= 0 and open < len(x) - 2 and x[open] == 40:
            suffix.append(95)
            for i in range(open + 1, len(x) - 1):
                suffix.append(x[i])
            x.resize(open, 0)
    x.extend(suffix^)
    # 2. `'` becomes `_prime`; 3. `-` becomes `_`.
    var y = List[UInt8]()
    for b in x:
        if b == 39:
            y.extend("_prime".as_bytes())
        elif b == 45:
            y.append(95)
        else:
            y.append(b)
    # 4. Word boundaries: lowercase or digit, then uppercase; and before the last uppercase of a run of two or more
    # that a lowercase letter follows.
    var z = List[UInt8]()
    for i in range(len(y)):
        var b = y[i]
        if i > 0 and _upper(b):
            var prev = y[i - 1]
            var next_lower = i + 1 < len(y) and _lower(y[i + 1])
            if _lower(prev) or _digit(prev) or (_upper(prev) and next_lower):
                z.append(95)
        z.append(b)
    # 5. Lowercase; 6. a run of `_` becomes one.
    var out = List[UInt8]()
    for b in z:
        var l = b + 32 if _upper(b) else b
        if l == 95 and len(out) > 0 and out[len(out) - 1] == 95:
            continue
        out.append(l)
    if not _is_component(Span(out)):
        return None
    return String(unsafe_from_utf8=Span(out))


def _normalized_name(long: String) -> Optional[String]:
    """Definition L-3b: each `.`-separated component normalized; None when a component has no normalized form or the
    result is not a library name."""
    var b = long.as_bytes()
    var out = String()
    var start = 0
    for i in range(len(b) + 1):
        if i == len(b) or b[i] == 46:
            var c = _normalized_component(b[start:i])
            if not c:
                return None
            if start > 0:
                out += "."
            out += c.value()
            start = i + 1
    if not _is_library_name(out):
        return None
    return out^


struct _NameOverrides(Copyable, Movable):
    """The override table (ST9.9, `--names`): long name to library name."""

    var names: Dict[String, String]

    def __init__(out self):
        self.names = Dict[String, String]()

    @staticmethod
    def parse(text: String) raises StoreError -> _NameOverrides:
        """Lines of a long name, a tab and a library name; `#` starts a comment line, blank lines are ignored.

        Raises:
            StoreError: `FORMAT` for a line without one tab, a long name listed twice, or a library name that is not
                one (Definition L-3a), naming the line.
        """
        var out = _NameOverrides()
        var line_number = 0
        for line in text.split("\n"):
            line_number += 1
            var l = String(line)
            if l.byte_length() == 0 or l.startswith("#"):
                continue
            var fields = l.split("\t")
            if len(fields) != 2:
                raise StoreError(StoreErrorKind.FORMAT, String("names line ", line_number, ": not a long name, a tab and a name"))
            var long = String(fields[0])
            var name = String(fields[1])
            if long in out.names:
                raise StoreError(StoreErrorKind.FORMAT, String("names line ", line_number, ": ", long, " is listed twice"))
            if not _is_library_name(name):
                raise StoreError(StoreErrorKind.FORMAT, String("names line ", line_number, ": ", name, " is not a library name"))
            out.names[long] = name
        return out^

    def name_of(self, source: List[String]) raises StoreError -> String:
        """A source's library name: the table's entry for its long name, or its normalized name.

        Raises:
            StoreError: `LIBRARY` for a long name with neither, naming it.
        """
        var long = _long_name(source)
        var listed = self.names.get(long)
        if listed:
            return listed.value()
        var normalized = _normalized_name(long)
        if not normalized:
            raise StoreError(StoreErrorKind.LIBRARY, String("theorem name ", long, " has no normalized name and no override (",
                             source[0], " ", source[1], ")"))
        return normalized.value()
