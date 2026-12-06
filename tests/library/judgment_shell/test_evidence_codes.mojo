"""Every external byte either names its documented alternative or is refused."""
from std.testing import assert_equal, assert_true
from judgment_shell import DependencyClass, EvidenceLevel, LibErrorKind


def main() raises:
    # The checked legacy constructor still accepts ordinary integer literals.
    assert_true(DependencyClass(0) == DependencyClass.CORE)
    assert_true(DependencyClass(10) == DependencyClass.UNCLASSIFIED)
    assert_true(EvidenceLevel(0) == EvidenceLevel.CHECKED)
    assert_true(EvidenceLevel(1) == EvidenceLevel.UNCHECKED)
    var refused_literal = False
    try:
        _ = DependencyClass(11)
    except error:
        refused_literal = error.kind == LibErrorKind.SHAPE
    assert_true(refused_literal)
    refused_literal = False
    try:
        _ = EvidenceLevel(2)
    except error:
        refused_literal = error.kind == LibErrorKind.SHAPE
    assert_true(refused_literal)
    var classes: List[DependencyClass] = [
        DependencyClass.CORE, DependencyClass.PROFILE_AXIOM, DependencyClass.LITERAL_KIND,
        DependencyClass.ACU, DependencyClass.DEFINITION, DependencyClass.THEOREM,
        DependencyClass.INSTANCE, DependencyClass.IMPORTED_STATEMENT, DependencyClass.EXTERNAL,
        DependencyClass.CHECKER, DependencyClass.UNCLASSIFIED,
    ]
    var names: List[String] = ["CORE", "PROFILE_AXIOM", "LITERAL_KIND", "ACU", "DEFINITION", "THEOREM",
                              "INSTANCE", "IMPORTED_STATEMENT", "EXTERNAL", "CHECKER", "UNCLASSIFIED"]
    var levels = [EvidenceLevel.CHECKED, EvidenceLevel.UNCHECKED]
    var level_names: List[String] = ["CHECKED", "UNCHECKED"]
    for code in range(256):
        var category = DependencyClass.from_code(UInt8(code))
        assert_equal(category.is_ok(), code < len(classes))
        if category.is_ok():
            var value = category^.raise_on_err()
            assert_true(value == classes[code])
            assert_equal(value.code(), UInt8(code))
            assert_equal(String(value), names[code])
            assert_true(DependencyClass(UInt8(code)) == value)
        else:
            var refused = False
            try:
                _ = category^.raise_on_err()
            except error:
                refused = error.kind == LibErrorKind.SHAPE
            assert_true(refused)
            refused = False
            try:
                _ = DependencyClass(UInt8(code))
            except error:
                refused = error.kind == LibErrorKind.SHAPE
            assert_true(refused)
        var level = EvidenceLevel.from_code(UInt8(code))
        assert_equal(level.is_ok(), code < len(levels))
        if level.is_ok():
            var value = level^.raise_on_err()
            assert_true(value == levels[code])
            assert_equal(value.code(), UInt8(code))
            assert_equal(String(value), level_names[code])
            assert_true(EvidenceLevel(UInt8(code)) == value)
        else:
            var refused = False
            try:
                _ = level^.raise_on_err()
            except error:
                refused = error.kind == LibErrorKind.SHAPE
            assert_true(refused)
            refused = False
            try:
                _ = EvidenceLevel(UInt8(code))
            except error:
                refused = error.kind == LibErrorKind.SHAPE
            assert_true(refused)
    for i in range(len(classes)):
        for j in range(len(classes)):
            assert_equal(classes[i] == classes[j], i == j)
    assert_true(EvidenceLevel.CHECKED != EvidenceLevel.UNCHECKED)
