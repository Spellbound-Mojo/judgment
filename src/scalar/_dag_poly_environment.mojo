"""Balanced finite environments and cached lookup proofs for polynomial reification, over a proof-DAG session.

The environment is `λi. tree(i)`, a balanced conditional tree over the atoms, its index fixed on the proof's chain
(the atoms mention its fixed locals). The session does not β-reduce an application when it authors it, so a lookup
builds the tree again at the literal index (`tree(j)`), reads its conditionals there, and reaches `(λi. tree(i)) j`
by conversion.
"""
from apn_mojo import Rational
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import move_to as _move_to
from termbank import Budget
from ._dag_classical import _charge
from ._primitive_tags import _FINITE, _ZERO, _LT
from ._dag_elementary import _ite
from ._dag_literal_facts import _not_by_conversion
from ._dag_literal_terms import _rational_literal
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _Equation, _equation, _refl, _subst, _sym, _trans
from ._dag_x4_recipes import _conditional


@fieldwise_init
struct _EnvNode(ImplicitlyCopyable):
    var lo: Int
    var hi: Int
    var left: Int
    var right: Int
    var condition: DagExpr
    var term: DagExpr


def _tree(d: _DagSession, mut p: _DagProofs, index: DagExpr, atoms: List[DagExpr],
          mut budget: Budget) raises LibError -> List[_EnvNode]:
    # The balanced tree's nodes at an index term, leaves first, the root last.
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var nodes = List[_EnvNode]()
    var level = List[Int]()
    for i in range(len(atoms)):
        _charge(budget)
        var condition = s.eq(index, _rational_literal(d, p, Rational(i)))
        nodes.append(_EnvNode(i, i + 1, -1, -1, condition, _ite(d, p.profile, s, condition, atoms[i], zero)))
        level.append(i)
    while len(level) > 1:
        var next = List[Int]()
        for i in range(0, len(level), 2):
            _charge(budget)
            if i + 1 == len(level):
                next.append(level[i])
                continue
            var left = level[i]
            var right = level[i + 1]
            var condition = s.op(_LT, [index, _rational_literal(d, p, Rational(nodes[right].lo))])
            next.append(len(nodes))
            nodes.append(_EnvNode(nodes[left].lo, nodes[right].hi, left, right, condition,
                                  _ite(d, p.profile, s, condition, nodes[left].term, nodes[right].term)))
        level = next^
    return nodes^


def _environment(d: _DagSession, mut p: _DagProofs, c: DagFrame, atoms: List[DagExpr], facts: List[DagStep],
                 finite_zero: DagStep, mut budget: Budget) raises LibError -> Tuple[DagExpr, DagStep, List[_Equation]]:
    """The environment `λi. tree(i)`, `∀i. integer i → finite (env i)` and each atom's lookup `env j = atom_j`, under
    `c`."""
    var s = p.s.copy()
    var index = p.fix(d, c, s.scalar, "index")
    var it = index[1]
    var zero = s.op(_ZERO, [])
    var nodes = _tree(d, p, it, atoms, budget)
    var body = nodes[len(nodes) - 1].term if len(nodes) else zero
    var environment = dag_lambda(it, body)
    var proofs = List[DagStep]()
    var excluded_middle = d.fact(p.profile.name("excluded_middle"))
    for node in nodes:
        _charge(budget)
        var branches = List[DagStep]()
        for positive in [True, False]:
            var premise = node.condition if positive else s.not_(node.condition)
            var h = p.assume(d, index[0], premise)
            var equation = _conditional(d, p, h, node.term, positive, d.hypothesis(h), budget)
            var finite = (facts[node.lo] if positive else finite_zero) if node.left < 0 else proofs[
                node.left if positive else node.right]
            var x = p.fresh(d, "value", s.scalar)
            var motive = dag_lambda(x, s.op(_FINITE, [x]))
            var conclusion = _subst(d, motive, _sym(d, equation), finite)
            branches.append(d.imp_intro(h, _move_to(d, conclusion, h)))
        var em = d.use(index[0], excluded_middle, [node.condition])
        proofs.append(d.or_elim(em, branches[0], branches[1]))
    var finite_body = proofs[len(proofs) - 1] if len(proofs) else _move_to(d, finite_zero, index[0])
    var integer = d.import_symbol(p.profile.name("integer"))(it)
    var integer_h = p.assume(d, index[0], integer)
    finite_body = _move_to(d, finite_body, integer_h)
    var finite_env = d.forall_intro(index[0], d.imp_intro(integer_h, finite_body))
    var lookups = List[_Equation]()
    for i in range(len(atoms)):
        _charge(budget)
        var j = _rational_literal(d, p, Rational(i))
        var at_j = _tree(d, p, j, atoms, budget)
        var equation = _refl(d, c, at_j[len(at_j) - 1].term)
        var n = len(at_j) - 1
        while n >= 0:
            _charge(budget)
            var node = at_j[n]
            var positive = node.left < 0 or i < at_j[node.right].lo
            var evidence = d.convert(d.truth(c), node.condition) if positive else _not_by_conversion(d, p, c,
                                                                                                     node.condition)
            equation = _trans(d, equation, _conditional(d, p, c, equation.right, positive, evidence, budget))
            n = -1 if node.left < 0 else node.left if positive else node.right
        var selected = environment(j)
        var proof = d.convert(equation.proof, s.eq(selected, atoms[i]))
        lookups.append(_equation(d, selected, atoms[i], proof))
    return (environment, finite_env, lookups^)
