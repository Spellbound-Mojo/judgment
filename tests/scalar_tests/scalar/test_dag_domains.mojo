"""X2's domain definitions, 12 domain theorems, and 24 rational literal laws over a proof-DAG `Session`."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Expr, Fact, Session, forall
from scalar._dag_classical import _dag_build_classical
from scalar._dag_domains import _dag_domain_proof, _domain_definition_names, _domain_definitions_into, _domain_names
from scalar._dag_literals import _dag_literal_proof
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1 import _DagSyntax
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._primitive_tags import _ONE, _PLUS, _TIMES, _ZERO


def _dag_acu_goal(s: _DagSyntax, kind: Int, v: List[Expr]) raises -> Expr:
    var op = _PLUS if kind < 3 else _TIMES
    var law = kind % 3
    if law == 2:
        return s.eq(s.op(op, [s.op(_ZERO if op == _PLUS else _ONE, []), v[0]]), v[0])
    if law == 1:
        return s.eq(s.op(op, [v[0], v[1]]), s.op(op, [v[1], v[0]]))
    return s.eq(s.op(op, [s.op(op, [v[0], v[1]]), v[2]]), s.op(op, [v[0], s.op(op, [v[1], v[2]])]))


def _admit_acu(d: Session, mut p: _DagProofs) raises:
    var dlaws = List[Fact]()
    var names: List[String] = ["plus_assoc", "plus_comm", "plus_unit", "times_assoc", "times_comm", "times_unit"]
    var scalar = p.s.scalar
    for kind in range(6):
        var count = 3 - kind % 3
        var dvars = List[Expr]()
        for i in range(count):
            dvars.append(d.bound_var(String("acu.", kind, ".", i), scalar))
        var dgoal = _dag_acu_goal(p.s, kind, dvars)
        for i in range(count):
            dgoal = forall(dvars[count - 1 - i], dgoal)
        dlaws.append(d.axiom(String("scalar.", names[kind]), dgoal))
    for i in range(2):
        var dop = p.s.op(_PLUS if i == 0 else _TIMES, [])
        _ = d.acu_operator(dop, p.s.op(_ZERO if i == 0 else _ONE, []), dlaws[3 * i], dlaws[3 * i + 1], dlaws[3 * i + 2])


def test_domains() raises:
    var d = Session(work=100_000_000)
    var profile = _dag_build_x1(d, _dag_build_classical(d))
    var p = _DagProofs(d, profile, "test.domains")
    _admit_acu(d, p)

    # The six domain definitions.
    var skip = len(profile.order)
    _domain_definitions_into(d, p, profile)
    var names = _domain_definition_names()
    assert_equal(len(names), 6)
    assert_equal(len(profile.order) - skip, 6, "six definition roles")
    for i in range(len(names)):
        assert_equal(profile.order[skip + i], String("scalar.", names[i]))
        var step = d.use(d.base(), profile.entries[skip + i].fact.value())
        assert_equal(len(step.hypotheses()), 0)
        assert_true(step.format().byte_length() > 0)

    # The twelve domain theorems.
    p = _DagProofs(d, profile, "test.domains.proofs")
    var theorem_names = _domain_names()
    assert_equal(len(theorem_names), 12)
    for kind in range(len(theorem_names)):
        var step = _dag_domain_proof(d, p, kind)
        assert_equal(len(step.hypotheses()), 0, theorem_names[kind])
        assert_true(step.format().byte_length() > 0, theorem_names[kind])

    # The 24 rational literal laws.
    for code in range(24):
        var step = _dag_literal_proof(d, p, code)
        assert_equal(len(step.hypotheses()), 0, String("literal law ", code))
        assert_true(step.format().byte_length() > 0, String("literal law ", code))


def main() raises:
    test_domains()
    print("dag domains: ok")
