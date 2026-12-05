"""Numeric boundaries and observable behavior of the closed evidence type."""
from std.testing import assert_equal, assert_true
from judgment_search import SearchEvidence
from judgment_shell import LibErrorKind


def run() raises:
    var evidence = [SearchEvidence.NONE, SearchEvidence.REPLAY, SearchEvidence.ADOPTION]
    var names = [String("none"), String("replay"), String("adoption")]
    for i in range(256):
        var result = SearchEvidence.from_code(UInt8(i))
        if i < 3:
            var value = result^.raise_on_err()
            assert_true(value == evidence[i])
            assert_equal(value.code(), UInt8(i))
            assert_equal(String(value), names[i])
            assert_true(SearchEvidence(UInt8(i)) == value)
        else:
            assert_true(result.is_err())
            try:
                _ = result^.raise_on_err()
            except error:
                assert_true(error.kind == LibErrorKind.FORMAT)
    assert_true(SearchEvidence.NONE != SearchEvidence.REPLAY)
    assert_true(SearchEvidence.REPLAY != SearchEvidence.ADOPTION)
    for code in [UInt8(3), UInt8(255)]:
        var rejected = False
        try:
            _ = SearchEvidence(code)
        except error:
            rejected = error.kind == LibErrorKind.FORMAT
        assert_true(rejected)


def main() raises:
    run()
