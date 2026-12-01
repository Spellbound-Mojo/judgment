"""Iterative polynomial reification with checked evaluation proofs (P-4): `reify`
and `identity`.

The polynomial theory's declarations are the profile's `poly.<name>` roles (`_dag_build_poly`); its kind is not a role
and is not needed here. Literals go through `_rational_literal`. The result is under the given frame; `scalar.reify`
wraps it as `Reified`.
"""
from apn_mojo import Rational
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import conjunct as _conjunct
from termbank import Budget
from ._dag_classical import _charge
from ._primitive_tags import _PLUS, _TIMES, _NEG, _POW, _FINITE, _LE, _ONE
from ._dag_literal_facts import _integer_literal, _literal_facts
from ._dag_poly import _op
from ._dag_poly_environment import _environment
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _Equation, _congr, _equation, _refl, _sym, _trans
from ._dag_transfer_parse import (
    _ExprLiteral,
    _ExprNary,
    _ExprNeg,
    _ExprOpaque,
    _ExprPow,
    _Expression,
    _expression_dag,
)


@fieldwise_init
struct _DagReifications(Movable):
    var outputs: List[DagExpr]
    """Each input's canonical formal polynomial literal (term)."""
    var environment: DagExpr
    """The shared atom environment."""
    var atoms: List[DagExpr]
    """The distinct opaque atoms, in first-occurrence order."""
    var closed: List[DagStep]
    """Each input's `finite atoms → input = peval(polynomial, environment)`, under the given frame."""
    var identity: Optional[DagStep]
    """For two inputs with one polynomial: `finite atoms → lhs = rhs`."""


def _eval_law(d: _DagSession, p: _DagProofs, c: DagFrame, name: String,
              terms: List[DagExpr]) raises LibError -> DagStep:
    return d.use(c, d.fact(p.profile.name(String("poly.eval_", name))), terms)


def _reifications(d: _DagSession, mut p: _DagProofs, context: DagFrame, inputs: List[DagExpr],
                  mut budget: Budget) raises LibError -> _DagReifications:
    if "poly.peval" not in p.profile.roles:
        raise LibError(LibErrorKind.UNSUPPORTED, "reification requires the polynomial theory in its profile")
    if "ext" not in p.profile.roles:
        raise LibError(LibErrorKind.SHAPE, "reification needs the X2 declaration prefix")
    var s = p.s.copy()
    var parsed_or = _expression_dag(d, p, inputs, budget, True)
    if not parsed_or:
        raise LibError(LibErrorKind.SHAPE, "polynomial parsing unexpectedly declined")
    var parsed = parsed_or.take()
    var atoms = List[DagExpr]()
    var atom_positions = List[Int]()
    var guards = List[DagExpr]()
    for node in parsed.nodes:
        _charge(budget)
        var is_opaque = node.form.isa[_ExprOpaque]()
        atom_positions.append(len(atoms) if is_opaque else -1)
        if is_opaque:
            atoms.append(node.term)
            guards.append(s.op(_FINITE, [node.term]))
    var guard = s.conj(guards) if len(guards) else d.true_()
    # The guard assumed, split into one fact per atom.
    var c = p.assume(d, context, guard)
    var facts = List[DagStep]()
    var evidence = d.hypothesis(c)
    for i in range(len(atoms)):
        facts.append(_conjunct(d, evidence, i, len(atoms)))
    var finite_zero = p.g2(d, c, 0, [], [])
    var env = _environment(d, p, c, atoms, facts, finite_zero, budget)
    var rho = env[0]
    var literals = List[DagExpr]()
    var proofs = List[_Equation]()
    for n in range(len(parsed.nodes)):
        _charge(budget)
        ref node = parsed.nodes[n]
        var literal: DagExpr
        var proof: _Equation
        if node.form.isa[_ExprOpaque]():
            var i = atom_positions[n]
            var index = _integer_literal(d, p, c, Rational(i).numerator(), budget)
            literal = _op(d, "X", [index[0]])
            var evaluation = d.imp_elim(_eval_law(d, p, c, "X", [index[0], rho]), index[1])
            var eq = _equation(d, _op(d, "peval", [literal, rho]), env[2][i].left, evaluation)
            proof = _sym(d, _trans(d, eq, env[2][i]))
        elif node.form.isa[_ExprLiteral]():
            literal = _op(d, "pconst", [node.term])
            var lf = _literal_facts(d, p, node.form[_ExprLiteral].value, budget)
            var evaluation = d.imp_elim(_eval_law(d, p, c, "pconst", [node.term, rho]), d.and_intro(lf[1], lf[0]))
            proof = _sym(d, _equation(d, _op(d, "peval", [literal, rho]), node.term, evaluation))
        elif node.form.isa[_ExprNary]():
            # ACU views flatten an arbitrary number of operands. Fold the binary evaluation axiom; never pass the
            # flattened operands as arguments to that axiom's final environment quantifier.
            ref nary = node.form[_ExprNary]
            var op_tag = _TIMES if nary.is_times else _PLUS
            literal = literals[nary.children[0]]
            proof = proofs[nary.children[0]]
            var name = String("mul" if nary.is_times else "add")
            for i in range(1, len(nary.children)):
                _charge(budget)
                var child = nary.children[i]
                var next_literal = _op(d, String("p", name), [literal, literals[child]])
                var evaluation = d.imp_elim(_eval_law(d, p, c, name, [literal, literals[child], rho]), env[1])
                var congruence = _congr(d, s, c, op_tag, [proof, proofs[child]])
                var eq = _equation(d, _op(d, "peval", [next_literal, rho]), congruence.right, evaluation)
                proof = _trans(d, congruence, _sym(d, eq))
                literal = next_literal
        elif node.form.isa[_ExprPow]():
            ref pw = node.form[_ExprPow]
            _charge(budget)
            var integer = _integer_literal(d, p, c, Rational(pw.exponent).numerator(), budget)
            var args: List[DagExpr] = [literals[pw.base], integer[0]]
            var equations: List[_Equation] = [proofs[pw.base], _refl(d, c, integer[0])]
            literal = _op(d, "ppow", args)
            args.append(rho)
            var evaluation = d.imp_elim(_eval_law(d, p, c, "pow", args), env[1])
            evaluation = d.imp_elim(evaluation, integer[1])
            evaluation = d.imp_elim(evaluation, d.convert(d.truth(c), s.op(_LE, [s.op(_ONE, []), args[1]])))
            var congruence = _congr(d, s, c, _POW, equations)
            var eq = _equation(d, _op(d, "peval", [literal, rho]), congruence.right, evaluation)
            proof = _trans(d, congruence, _sym(d, eq))
        else:
            ref neg_node = node.form[_ExprNeg]
            _charge(budget)
            var args: List[DagExpr] = [literals[neg_node.child]]
            var equations: List[_Equation] = [proofs[neg_node.child]]
            literal = _op(d, "pneg", args)
            args.append(rho)
            var evaluation = d.imp_elim(_eval_law(d, p, c, "neg", args), env[1])
            var congruence = _congr(d, s, c, _NEG, equations)
            var eq = _equation(d, _op(d, "peval", [literal, rho]), congruence.right, evaluation)
            proof = _trans(d, congruence, _sym(d, eq))
        literals.append(literal)
        proofs.append(_equation(d, node.term, _op(d, "peval", [literal, rho]), proof.proof))
    var outputs = List[DagExpr]()
    var closed = List[DagStep]()
    for root in parsed.roots:
        _charge(budget)
        outputs.append(literals[root])
        closed.append(d.imp_intro(c, proofs[root].proof))
    var identity: Optional[DagStep] = None
    if len(parsed.roots) == 2 and outputs[0].node() == outputs[1].node():
        var both = _trans(d, proofs[parsed.roots[0]], _sym(d, proofs[parsed.roots[1]]))
        identity = d.imp_intro(c, both.proof)
    return _DagReifications(outputs^, rho, atoms^, closed^, identity)


def _dag_reify(d: _DagSession, mut p: _DagProofs, context: DagFrame, e: DagExpr,
               mut budget: Budget) raises LibError -> Tuple[DagExpr, DagExpr, List[DagExpr], DagStep]:
    """`reify`: the polynomial literal, the environment, the atoms and `finite atoms → e = peval(poly, env)`."""
    _charge(budget)
    var result = _reifications(d, p, context, [e], budget)
    return (result.outputs[0], result.environment, result.atoms.copy(), result.closed[0])


def _dag_identity(d: _DagSession, mut p: _DagProofs, context: DagFrame, lhs: DagExpr, rhs: DagExpr,
                  mut budget: Budget) raises LibError -> Optional[DagStep]:
    """`identity`: `finite atoms → lhs = rhs` when both reify to one polynomial, else none."""
    _charge(budget)
    return _reifications(d, p, context, [lhs, rhs], budget).identity
