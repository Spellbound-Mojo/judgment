"""Distributivity with only the multiplier finite, by exhaustive carrier cases, over a proof-DAG session.

The operands are split by `_dag_acu._class_split`, as the ACU laws' are; weakening is `_move_to`, and generalizing is
`discharge` over the operands' and the guard's frames.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import contradiction_convertible as _contradiction_convertible, move_to as _move_to, not_intro as _not_intro
from ._primitive_tags import _ZERO, _PLUS, _TIMES, _INV, _FINITE, _INDET, _CINF, _DINF
from ._dag_acu import _ClassCases, _Comparison, _Value, _class_split, _evaluate
from ._dag_proofs import _DagProofs
from ._dag_x1 import _DagSyntax


def _goal(s: _DagSyntax, variables: List[DagExpr]) raises LibError -> DagExpr:
    var a = variables[0]
    var b = variables[1]
    var c = variables[2]
    return s.eq(s.op(_TIMES, [a, s.op(_PLUS, [b, c])]), s.op(_PLUS, [s.op(_TIMES, [a, b]), s.op(_TIMES, [a, c])]))


def _plus(d: _DagSession, p: _DagProofs, c: DagFrame, a: _Value, b: _Value,
          comparisons: List[_Comparison]) raises LibError -> _Value:
    var x = a.copy()
    var y = b.copy()
    if x.finite():
        x.tag = 0
        x.facts = [a.facts[0]]
    if y.finite():
        y.tag = 0
        y.facts = [b.facts[0]]
    return _evaluate(d, p, c, _PLUS, x, y, comparisons)


def _leaf(d: _DagSession, mut p: _DagProofs, c: DagFrame, variables: List[DagExpr], originals: List[_Value],
          comparisons: List[_Comparison]) raises LibError -> DagStep:
    var s = p.s.copy()
    var values = originals.copy()
    var data = List[DagExpr]()
    for i in range(3):
        data.append(values[i].term)
        values[i].equation = d.eq_refl(c, values[i].term)
    var proof: DagStep
    if values[1].finite() and values[2].finite():
        proof = p.g2(d, c, 13, data, [values[0].facts[0], values[1].facts[0], values[2].facts[0]])
    else:
        var sum_ = _plus(d, p, c, values[1], values[2], comparisons)
        var left = _evaluate(d, p, c, _TIMES, values[0], sum_, comparisons)
        var ab = _evaluate(d, p, c, _TIMES, values[0], values[1], comparisons)
        var ac = _evaluate(d, p, c, _TIMES, values[0], values[2], comparisons)
        var transformed = comparisons.copy()
        if ab.tag == 3 and ac.tag == 3:
            var comparison = comparisons[0]
            var positive = comparison.positive
            var evidence: DagStep
            if positive:
                var lifted = p.congr(d, c, _TIMES, [d.eq_refl(c, data[0]), comparison.proof])
                evidence = d.eq_trans(d.eq_trans(d.eq_sym(ab.equation), lifted), ac.equation)
            else:
                var h = p.assume(d, c, s.eq(ab.term, ac.term))
                var expanded = d.eq_trans(d.eq_trans(ab.equation, d.hypothesis(h)), d.eq_sym(ac.equation))
                var inverse = d.and_right(p.g2(d, h, 14, [data[0]], values[0].facts))
                var middle = p.congr(d, h, _TIMES, [expanded, d.eq_refl(h, s.op(_INV, [data[0]]))])
                var cancel_b = p.congr(d, h, _TIMES, [inverse, d.eq_refl(h, data[1])])
                var cancel_c = p.congr(d, h, _TIMES, [inverse, d.eq_refl(h, data[2])])
                var forbidden = d.eq_trans(d.eq_trans(d.eq_sym(cancel_b), middle), cancel_c)
                evidence = _not_intro(d, h, _contradiction_convertible(d, comparison.proof, forbidden))
            transformed.append(_Comparison(ab.term, ac.term, positive, evidence))
        var right = _plus(d, p, c, ab, ac, transformed)
        proof = d.eq_trans(left.equation, d.eq_sym(right.equation))
    for i in range(3):
        var v = p.fix(d, c, s.scalar, "operand")[1]
        var terms = data.copy()
        terms[i] = v
        var motive = dag_lambda(v, _goal(s, terms))
        proof = d.eq_subst(motive, d.eq_sym(originals[i].equation), proof)
        data[i] = variables[i]
    return proof


@fieldwise_init
struct _DistributionCases(_ClassCases):
    # Every finite operand is also split on zero; a branch closes by `_directions`.

    def splits_zero(self) -> Bool:
        return True

    def looks_up_first(self) -> Bool:
        return True

    def close(mut self, d: _DagSession, mut p: _DagProofs, frame: DagFrame, variables: List[DagExpr],
              values: List[_Value]) raises LibError -> DagStep:
        return _directions(d, p, frame, variables, values)


def _directions(d: _DagSession, mut p: _DagProofs, frame: DagFrame, variables: List[DagExpr],
                values: List[_Value]) raises LibError -> DagStep:
    var s = p.s.copy()
    if values[1].tag != 3 or values[2].tag != 3:
        return _leaf(d, p, frame, variables, values, [])
    var left = values[1].term
    var right = values[2].term
    var equation = s.eq(left, right)
    var branches = List[DagStep]()
    for positive in [True, False]:
        var h = p.assume(d, frame, equation if positive else s.not_(equation))
        var comparisons: List[_Comparison] = [_Comparison(left, right, positive, d.hypothesis(h))]
        var proof = _leaf(d, p, h, variables, values, comparisons)
        branches.append(d.imp_intro(h, _move_to(d, proof, h)))
    var em = d.use(frame, d.fact(p.profile.name("excluded_middle")), [equation])
    return d.or_elim(em, branches[0], branches[1])


def _dag_distribution(d: _DagSession, mut p: _DagProofs) raises LibError -> DagStep:
    """Prove `∀a b c. finite a → a * (b + c) = a * b + a * c` at the base frame.

    Args:
        d: The session, with the ACU operators.
        p: The adapter over the profile.

    Returns:
        The closed law.

    Raises:
        LibError: What the steps raise.
    """
    var s = p.s.copy()
    var root = d.base()
    var frame = root
    var frames = List[DagFrame]()
    var variables = List[DagExpr]()
    for i in range(3):
        var x = p.fix(d, frame, s.scalar, String("x", i))
        frame = x[0]
        frames.append(frame)
        variables.append(x[1])
    var h = p.assume(d, frame, s.op(_FINITE, [variables[0]]))
    frames.append(h)
    var finite = d.hypothesis(h)
    var zero = s.op(_ZERO, [])
    var equation = s.eq(variables[0], zero)
    var branches = List[DagStep]()
    for positive in [True, False]:
        var q = p.assume(d, h, equation if positive else s.not_(equation))
        var facts: List[DagStep] = [p.g2(d, q, 0, [], [])] if positive else [finite, d.hypothesis(q)]
        var value = _Value(4 if positive else 5, zero if positive else variables[0], zero if positive else variables[0],
                           facts^, d.hypothesis(q) if positive else d.eq_refl(q, variables[0]))
        var cases = _DistributionCases()
        var proof = _class_split(d, p, cases, q, variables, [value^])
        branches.append(d.imp_intro(q, _move_to(d, proof, q)))
    var em = d.use(h, d.fact(p.profile.name("excluded_middle")), [equation])
    var proof = d.or_elim(em, branches[0], branches[1])
    var innermost_first = List[DagFrame]()
    for i in range(len(frames) - 1, -1, -1):
        innermost_first.append(frames[i])
    return d.discharge(_move_to(d, proof, h), innermost_first)
