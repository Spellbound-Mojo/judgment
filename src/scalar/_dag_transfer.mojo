"""Checked rational-function transfer under exactly the generic guard, over a proof-DAG session.

The outcome is the result's tag, the guard's atoms and the judgment; `scalar.transfer` wraps it as `TransferResult`.
"""
from apn_mojo import Integer, Rational
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import conjunct as _conjunct, conjunction as _conjunction
from termbank import Budget
from ._dag_classical import _charge
from ._primitive_tags import _ZERO, _ONE, _NEG, _INV, _POW, _TIMES, _FINITE, _LT
from ._dag_carrier import _dag_table
from ._dag_literal_facts import _integer_literal, _literal_facts
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _equation
from ._dag_transfer_fraction import (
    _Fraction, _fraction_binary, _fraction_compare, _fraction_inverse, _fraction_rewrite, _leaf,
)
from ._dag_transfer_parse import _expression_dag
from ._dag_transfer_power import _positive_power


comptime _PROVED = UInt8(0)
comptime _NOT_EQUAL = UInt8(1)
comptime _UNSUPPORTED = UInt8(2)


def _dag_transfer(d: _DagSession, mut p: _DagProofs, context: DagFrame, lhs: DagExpr, rhs: DagExpr,
                  mut budget: Budget) raises LibError -> Tuple[UInt8, List[DagExpr], Optional[DagStep]]:
    """PROVED with the guard's atoms and `guard → lhs = rhs` under `context`, NOT_EQUAL, or
    UNSUPPORTED (as `TransferResult`'s tags)."""
    _charge(budget)
    if "finite_product_nonzero" not in p.profile.roles:
        return (_UNSUPPORTED, List[DagExpr](), None)
    if "surd" not in p.profile.roles:
        raise LibError(LibErrorKind.SHAPE, "transfer needs the X3 profile declarations")
    var s = p.s.copy()
    var parsed_or = _expression_dag(d, p, [lhs, rhs], budget)
    if not parsed_or:
        return (_UNSUPPORTED, List[DagExpr](), None)
    var parsed = parsed_or.take()
    _charge(budget, len(parsed.nodes))
    var nodes = parsed.nodes.copy()
    var atoms = List[DagExpr]()
    var variable_positions = List[Int]()
    var denominator_positions = List[Int]()
    var zero = s.op(_ZERO, [])
    for node in nodes:
        _charge(budget)
        if node.op == 1:
            variable_positions.append(len(atoms))
            atoms.append(s.op(_FINITE, [node.term]))
        else:
            variable_positions.append(-1)
        denominator_positions.append(-1)
    for i in range(len(nodes)):
        _charge(budget)
        ref node = nodes[i]
        if node.op != _INV and not (node.op == _POW and node.exponent <= 0):
            continue
        var denominator = nodes[node.children[0]].term
        var atom = s.not_(s.eq(denominator, zero))
        var position = -1
        for j in range(len(atoms)):
            _charge(budget)
            if atoms[j].node() == atom.node():
                position = j
                break
        if position < 0:
            position = len(atoms)
            atoms.append(atom)
        denominator_positions[i] = position
    var guard = s.conj(atoms) if len(atoms) else d.true_()
    # The guard assumed, each atom charged.
    var c = p.assume(d, context, guard)
    var facts = List[DagStep]()
    var evidence = d.hypothesis(c)
    for i in range(len(atoms)):
        _charge(budget)
        facts.append(_conjunct(d, evidence, i, len(atoms)))
    var values = List[_Fraction]()
    for i in range(len(nodes)):
        _charge(budget)
        ref node = nodes[i]
        if node.op == 0:
            var literal = _literal_facts(d, p, node.literal.value(), budget)
            values.append(_leaf(d, p, c, node.term, literal[1], True, budget))
        elif node.op == 1:
            values.append(_leaf(d, p, c, node.term, facts[variable_positions[i]], False, budget))
        elif node.op == _INV or (node.op == _POW and node.exponent < 0):
            var base = values[node.children[0]].copy()
            if len(base.numerator.rows) == 0:
                return (_UNSUPPORTED, List[DagExpr](), None)
            var inverse = _fraction_inverse(d, p, c, base, facts[denominator_positions[i]], budget)
            if node.op == _INV:
                values.append(inverse^)
            else:
                var positive = _positive_power(d, p, c, inverse, -node.exponent, budget)
                var exponent = _integer_literal(d, p, c, Rational(-node.exponent).numerator(), budget)
                var gt = d.convert(d.truth(c), s.op(_LT, [zero, exponent[0]]))
                var rule = d.imp_elim(_dag_table(d, p, c, "pow_finite_neg", [base.term, exponent[0]]),
                                      _conjunction(d, c, [base.finite, facts[denominator_positions[i]], exponent[1],
                                                          gt]))
                values.append(_fraction_rewrite(d, p, c, node.term, _equation(d, node.term, positive.term, rule),
                                                positive))
        elif node.op == _POW:
            var base = values[node.children[0]].copy()
            if node.exponent > 0:
                values.append(_positive_power(d, p, c, base, node.exponent, budget))
            else:
                if len(base.numerator.rows) == 0:
                    return (_UNSUPPORTED, List[DagExpr](), None)
                var one = s.op(_ONE, [])
                var fo = p.g2(d, c, 1, [], [])
                var value = _leaf(d, p, c, one, fo, True, budget)
                var equation = d.imp_elim(_dag_table(d, p, c, "pow_nonzero_zero", [base.term]),
                                          d.and_intro(base.finite, facts[denominator_positions[i]]))
                values.append(_fraction_rewrite(d, p, c, node.term, _equation(d, node.term, value.term, equation),
                                                value))
        elif node.op == _NEG:
            var one = s.op(_ONE, [])
            var fo = p.g2(d, c, 1, [], [])
            var minus = s.op(_NEG, [one])
            var fm = p.g2(d, c, 5, [one], [fo])
            var coefficient = _leaf(d, p, c, minus, fm, True, budget)
            var operand = values[node.children[0]].copy()
            var product = _fraction_binary(d, p, c, coefficient, operand, True, budget)
            var rule = _dag_table(d, p, c, "neg", [operand.term])
            values.append(_fraction_rewrite(d, p, c, node.term, _equation(d, node.term, product.term, rule), product))
        else:
            var value = values[node.children[0]].copy()
            for j in range(1, len(node.children)):
                _charge(budget)
                value = _fraction_binary(d, p, c, value, values[node.children[j]], node.op == _TIMES, budget)
            values.append(value^)
    var proof = _fraction_compare(d, p, c, values[parsed.roots[0]], values[parsed.roots[1]], budget)
    if not proof:
        return (_NOT_EQUAL, List[DagExpr](), None)
    var judgment = d.imp_intro(c, proof.value())
    judgment = d.convert(judgment, s.imp(guard, s.eq(lhs, rhs)))
    return (_PROVED, atoms^, Optional(judgment))
