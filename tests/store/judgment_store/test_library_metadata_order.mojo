"""Large reverse-ordered aliases retain canonical order, precedence and budget refusals (SG6, G3)."""
from std.collections import Array
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import NONE
from judgment_store import StoreErrorKind
from judgment_store._identity_types import Identity, Reference
from judgment_store._manifest import PROVEN, _ManifestStatement
from judgment_store._order import _ByBytes, _merge_order
from judgment_store._st9_library import _St9Alias, _St9Meta, _manifest_names, _resolve_aliases


def identity(i: Int) -> Identity:
    var bytes = Array[UInt8, 32](fill=0)
    bytes[30] = UInt8(i >> 8)
    bytes[31] = UInt8(i & 255)
    return Identity(bytes^)


def main() raises:
    var statements = List[_ManifestStatement]()
    var aliases = List[_St9Alias]()
    for i in range(1024):
        var sid = identity(i)
        statements.append(_ManifestStatement(sid, PROVEN, None, Reference(sid, 0), 0))
    for i in range(1023, -1, -1):
        aliases.append(_St9Alias(String("n", identity(i)), NONE, identity(i), [String("a")]))
    # An alias for a removed statement is omitted, and duplicate aliases keep their first metadata.
    aliases.append(_St9Alias("absent", NONE, identity(1024), List[String]()))
    aliases.append(_St9Alias(String("n", identity(0)), NONE, identity(0), [String("later")]))
    var budget = Budget(1_000_000)
    var meta = _St9Meta()
    var resolved = _resolve_aliases(aliases, meta, budget)
    assert_equal(len(resolved), 1025)
    var names = _manifest_names(resolved, statements, budget)
    assert_equal(len(names), 1024)
    for i in range(1024):
        assert_equal(names[i].name, String("n", identity(i)))
        assert_equal(names[i].statement, i)
        assert_equal(names[i].type_variables[0], String("a"))
    assert_true(budget.remaining > 800_000, "indexed lookup and merge sorting stay within a linear-log allowance")
    var tiny = Budget(0)
    var refused = False
    try:
        _ = _manifest_names(resolved, statements, tiny)
    except error:
        refused = error.kind == StoreErrorKind.LIMIT
    assert_true(refused)
    aliases.append(_St9Alias(String("n", identity(0)), NONE, identity(1), List[String]()))
    refused = False
    try:
        _ = _resolve_aliases(aliases, meta, budget)
    except error:
        refused = error.kind == StoreErrorKind.CONFLICT
    assert_true(refused, "a later conflicting alias cannot replace the first")
    var keys: List[String] = ["é", "a", "aa", "a", "z"]
    var order = _merge_order(_ByBytes(keys), len(keys))
    assert_equal(order, [1, 3, 2, 4, 0], "stable unsigned byte order, including prefixes and UTF-8")
