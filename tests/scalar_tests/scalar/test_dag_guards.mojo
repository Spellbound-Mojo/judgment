"""G1's four class-split frames and all ten F-5 guard atom kinds over a proof-DAG `Session`."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Expr, Session
from scalar._dag_class_split import _dag_class_split
from scalar._dag_classical import _dag_build_classical
from scalar._dag_elementary import _elementary_definitions_into
from scalar._dag_guards import _dag_to_guard
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3
from scalar._primitive_tags import _ONE


def test_guards() raises:
    var budget = Budget(100_000_000)
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    profile = _dag_build_x3(d, profile^)
    var definitions = _DagProofs(d, profile, "test.guards.definitions")
    _elementary_definitions_into(d, definitions, profile)
    var p = _DagProofs(d, profile, "test.guards")
    var ds = p.s.copy()
    var dx = p.fix(d, d.base(), ds.scalar, "x")
    var dy = p.fix(d, dx[0], ds.scalar, "y")
    var dxt = dx[1]
    var dyt = dy[1]
    var done = ds.op(_ONE, [])
    var dpi = d.import_symbol(profile.name("pi"))

    var cases = _dag_class_split(d, p, dy[0], dxt)
    assert_equal(len(cases), 4, "four exhaustive G1 class cases")
    for i in range(4):
        assert_equal(Int(cases[i].code), i)
        var hyp = d.hypothesis(cases[i].frame)
        assert_true(hyp.statement().format().byte_length() > 0)

    # Direct checks for each of the ten F-5 atom kinds.
    var finite = d.import_symbol("scalar.finite")
    var real = d.import_symbol("scalar.real")
    var integer = d.import_symbol("scalar.integer")
    var lt = d.import_symbol("scalar.lt")
    var le = d.import_symbol("scalar.le")
    var re = d.import_symbol("scalar.re")
    var im = d.import_symbol("scalar.im")
    var offcut_log = d.import_symbol("scalar.offcut_log")
    var zero = d.import_symbol("scalar.zero")

    var kinds: List[UInt8] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    var operands: List[List[Expr]] = [[dxt], [dxt], [dxt], [dxt], [dxt, dyt], [dxt, dyt], [dxt, done], [dxt, dpi],
                                      [dxt], [dxt]]
    var relations: List[UInt8] = [2, 2, 2, 2, 2, 2, 1, 2, 2, 2]
    var expected: List[Expr] = [
        finite(dxt),
        ~(dxt == zero),
        real(dxt),
        integer(dxt),
        lt(dxt, dyt),
        le(dxt, dyt),
        le(re(dxt), done),
        im(dxt) == dpi,
        offcut_log(dxt),
        lt(d.import_symbol("scalar.neg")(dpi), im(dxt)) & le(im(dxt), dpi),
    ]
    for i in range(len(kinds)):
        var function: Optional[String] = None
        if kinds[i] == 8:
            function = String("log")
        var proposition = _dag_to_guard(d, p, kinds[i], operands[i], relations[i], function, budget)
        assert_equal(proposition.node(), expected[i].node(), String("guard atom ", i))
        var assumed = d.hypothesis(p.assume(d, dy[0], proposition))
        assert_equal(assumed.statement().node(), expected[i].node())


def main() raises:
    test_guards()
    print("dag guards: ok")
