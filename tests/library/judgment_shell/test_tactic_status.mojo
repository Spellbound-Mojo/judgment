"""Closed outcomes preserve labels and reject malformed legacy reports."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind, Session, TacticReport, TacticStatus, implies


def main() raises:
    var kinds = [TacticStatus.SOLVED, TacticStatus.PROGRESS, TacticStatus.NO_CHANGE,
                 TacticStatus.NO_MATCH, TacticStatus.RESOURCE_EXHAUSTED]
    var labels: List[String] = [String("solved"), String("progress"), String("no_change"),
                  String("no_match"), String("resource_exhausted")]
    for i in range(len(kinds)):
        var decoded = TacticStatus.from_label(labels[i]).raise_on_err()
        assert_true(decoded == kinds[i])
        assert_equal(decoded.label(), labels[i])
        assert_equal(String(decoded), labels[i])
        assert_equal(decoded.is_success(), i < 3)
        var report = TacticReport(labels[i], False, [[String("left")]], 17)
        assert_true(report.status_kind() == decoded)
        assert_equal(report.status(), labels[i])
        assert_true(not report.changed())
        assert_equal(report.goals(), [[String("left")]])
        assert_equal(report.work_spent(), UInt64(17))
        assert_equal(TacticReport(decoded, False).status(), labels[i])
    for label in [String(""), String("error"), String("SOLVED"), String("solved "), String("unknown")]:
        assert_true(TacticStatus.from_label(label).is_err())
        var rejected = False
        try:
            _ = TacticReport(label, False)
        except error:
            rejected = error.kind == LibErrorKind.SHAPE
        assert_true(rejected)

    # Successful trials do not imply installation or publication.
    var session = Session()
    var P = session.prop("P")
    var proof = session.theorem("status_trial", implies(P, P))
    var before = proof.format()
    var tactics = proof.tactics()
    var report = proof.trial(tactics.intro("h").then(tactics.assumption()))
    assert_true(report.status_kind() == TacticStatus.SOLVED)
    assert_true(not report.changed())
    assert_equal(proof.format(), before)
