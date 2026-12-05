"""Search result and candidate-history boundaries reject unknown outcomes."""
from std.testing import assert_equal, assert_true
from judgment_search import SearchEvidence, SearchResult
from judgment_shell import LibErrorKind, TacticStatus


def run() raises:
    var labels: List[String] = [String("solved"), String("progress"), String("no_change"),
                  String("no_match"), String("resource_exhausted")]
    var history = labels.copy()
    history.append("error")
    for label in labels:
        var result = SearchResult(-1, label, List[List[String]](), 0, None, SearchEvidence.NONE, history.copy())
        assert_equal(result.status(), label)
        assert_true(result.status_kind() == TacticStatus.from_label(label).raise_on_err())
        assert_equal(result.statuses(), history)
    for label in [String(""), String("error"), String("unknown")]:
        var rejected = False
        try:
            _ = SearchResult(-1, label, List[List[String]](), 0, None, SearchEvidence.NONE, List[String]())
        except error:
            rejected = error.kind == LibErrorKind.SHAPE
        assert_true(rejected)
    var rejected = False
    try:
        _ = SearchResult(-1, TacticStatus.NO_MATCH, List[List[String]](), 0, None, SearchEvidence.NONE, [String("unknown")])
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    assert_true(rejected)


def main() raises:
    run()
