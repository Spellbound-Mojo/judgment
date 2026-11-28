"""The remaining foundational declarations over a proof-DAG session: G6a, pi, G7, and G6b.

After the choice prefix: G6a's table clauses (Definitions X-2 to X-4), the definition `scalar.pi` (E-2: the least
positive real y with exp(i y) = -1), G7 (the finite exponential and logarithm, then the E-4 tables) and G6b (the W-1
tables). The tables are `_generated_dag_tables`' rows, run by `_table_clauses`. The axioms are declared with `Session.profile_axiom`
.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession, lambda_ as dag_lambda
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _POW, _FINITE, _REAL, _LT, _LE, _EXP, _LOG, _IMAG
from ._dag_classical import _DagProfile, _Fresh, _abandon
from ._dag_x1 import _DagSyntax, _apply, _choice_prefix_into, _dag_syntax
from ._generated_dag_tables import _dag_g6a_rows, _dag_g6b_rows, _dag_g7_rows

# The rows' structural codes (`_generated_dag_tables`); a positive code applies a primitive or, past `_LOG`, a function.
comptime _ROW_VAR = -1
comptime _ROW_EQ = -2
comptime _ROW_NOT = -3
comptime _ROW_AND = -4
comptime _ROW_IMP = -5
comptime _ROW_ALL = -6


def _table_clauses(s: _DagSyntax, functions: List[DagExpr], variables: List[DagExpr],
                   rows: List[List[Int]]) raises LibError -> List[DagExpr]:
    """Run each generated row, a postfix program of (code, count) pairs that builds one clause."""
    var result = List[DagExpr]()
    for row in rows:
        var stack = List[DagExpr]()
        for i in range(0, len(row), 2):
            var code = row[i]
            var count = row[i + 1]
            if code == _ROW_VAR:
                stack.append(variables[count])
                continue
            var args = List[DagExpr]()
            for _ in range(count):
                args.append(stack.pop())
            args.reverse()
            if code == _ROW_EQ:
                stack.append(s.eq(args[0], args[1]))
            elif code == _ROW_NOT:
                stack.append(s.not_(args[0]))
            elif code == _ROW_AND:
                stack.append(s.conj(args))
            elif code == _ROW_IMP:  # The guard is built after the equation it guards.
                stack.append(s.imp(args[1], args[0]))
            elif code == _ROW_ALL:
                var body = stack.pop()
                stack.append(s.quantify(True, args, body))
            elif code > _LOG:
                stack.append(_apply(functions[code - _LOG - 1], args))
            else:
                stack.append(s.op(code, args))
        result.append(stack[0])
    return result^


def _dag_g6a_clauses(d: _DagSession, s: _DagSyntax, ite: DagExpr, integer: DagExpr,
                     mut v: _Fresh) raises LibError -> List[DagExpr]:
    """G6a's table clauses (Definitions X-2 to X-4), in `_dag_g6a_names` order."""
    var x = v(d, "x", s.scalar)
    var y = v(d, "y", s.scalar)
    var n = v(d, "n", s.scalar)
    return _table_clauses(s, [ite, integer], [x, y, n], _dag_g6a_rows())


def _xy_clauses(d: _DagSession, s: _DagSyntax, functions: List[DagExpr], rows: List[List[Int]],
                mut v: _Fresh) raises LibError -> List[DagExpr]:
    # G7's and G6b's table clauses, over x and y; the functions are ite, integer, re and im.
    var x = v(d, "x", s.scalar)
    var y = v(d, "y", s.scalar)
    return _table_clauses(s, functions, [x, y], rows)


def _pi_body(d: _DagSession, s: _DagSyntax, profile: _DagProfile, mut v: _Fresh) raises LibError -> DagExpr:
    # E-2: ε y. real y ∧ 0 < y ∧ exp(i y) = -1 ∧ ∀u. (real u ∧ 0 < u ∧ u < y) → ¬ exp(i u) = -1.
    var y = v(d, "y", s.scalar)
    var u = v(d, "u", s.scalar)
    var imag = s.op(_IMAG, [])
    var zero = s.op(_ZERO, [])
    var minus_one = s.op(_NEG, [s.op(_ONE, [])])
    var earlier = s.conj([s.op(_REAL, [u]), s.op(_LT, [zero, u]), s.op(_LT, [u, y])])
    var no_root = s.not_(s.eq(s.op(_EXP, [s.op(_TIMES, [imag, u])]), minus_one))
    var least = s.quantify(True, [u], s.imp(earlier, no_root))
    var predicate = s.conj([
        s.op(_REAL, [y]), s.op(_LT, [zero, y]), s.eq(s.op(_EXP, [s.op(_TIMES, [imag, y])]), minus_one), least,
    ])
    return d.import_symbol(profile.name("epsilon"), [s.scalar])(dag_lambda(y, predicate))


def _g7(d: _DagSession, s: _DagSyntax, profile: _DagProfile, mut v: _Fresh) raises LibError -> DagExpr:
    """G7: the finite exponential's homomorphism, range, estimate and the principal logarithm; then E-4's tables."""
    var x = v(d, "x", s.scalar)
    var y = v(d, "y", s.scalar)
    var fx = s.op(_FINITE, [x])
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var two = s.op(_PLUS, [one, one])
    var exp_x = s.op(_EXP, [x])
    var log_x = s.op(_LOG, [x])
    var im = d.import_symbol(profile.name("im"))
    var abs2 = d.import_symbol(profile.name("abs2"))
    var pi = d.import_symbol(profile.name("pi"))
    var clauses = List[DagExpr]()
    var hom = s.eq(s.op(_EXP, [s.op(_PLUS, [x, y])]), s.op(_TIMES, [exp_x, s.op(_EXP, [y])]))
    var pair = s.conj([fx, s.op(_FINITE, [y])])
    clauses.append(s.quantify(True, [x, y], s.imp(pair, hom)))
    var range_ = s.conj([s.op(_FINITE, [exp_x]), s.not_(s.eq(exp_x, zero))])
    clauses.append(s.quantify(True, [x], s.imp(fx, range_)))
    var norm = abs2(x)
    var remainder = s.op(_PLUS, [s.op(_PLUS, [exp_x, s.op(_NEG, [one])]), s.op(_NEG, [x])])
    var estimate = s.op(_LE, [abs2(remainder), s.op(_POW, [norm, two])])
    estimate = s.imp(fx, s.imp(s.op(_LE, [norm, one]), estimate))
    clauses.append(s.quantify(True, [x], estimate))
    var argument = im(log_x)
    var logarithm = s.conj([
        s.op(_FINITE, [log_x]), s.eq(s.op(_EXP, [log_x]), x),
        s.op(_LT, [s.op(_NEG, [pi]), argument]), s.op(_LE, [argument, pi]),
    ])
    logarithm = s.imp(s.conj([fx, s.not_(s.eq(x, zero))]), logarithm)
    clauses.append(s.quantify(True, [x], logarithm))
    var ite = d.import_symbol(profile.name("ite"), [s.scalar])
    var integer = d.import_symbol(profile.name("integer"))
    var re = d.import_symbol(profile.name("re"))
    for clause in _xy_clauses(d, s, [ite, integer, re, im], _dag_g7_rows(), v):
        clauses.append(clause)
    return s.conj(clauses)


def _g6b(d: _DagSession, s: _DagSyntax, profile: _DagProfile, mut v: _Fresh) raises LibError -> DagExpr:
    """G6b: the W-1 general-power tables."""
    var ite = d.import_symbol(profile.name("ite"), [s.scalar])
    var integer = d.import_symbol(profile.name("integer"))
    var re = d.import_symbol(profile.name("re"))
    var im = d.import_symbol(profile.name("im"))
    return s.conj(_xy_clauses(d, s, [ite, integer, re, im], _dag_g6b_rows(), v))


def _x1_rest_into(d: _DagSession, mut profile: _DagProfile) raises LibError:
    # After the choice prefix: G6a, pi, G7, G6b, in order.
    var v = _Fresh("scalar.x1")
    var s = _dag_syntax(d, profile)
    var ite = d.import_symbol(profile.name("ite"), [s.scalar])
    var integer = d.import_symbol(profile.name("integer"))
    profile.record("G6a", "scalar.G6a", d.profile_axiom("scalar.G6a", s.conj(_dag_g6a_clauses(d, s, ite, integer, v))))
    var pi = d.define("scalar.pi", _pi_body(d, s, profile, v))
    profile.record("pi", "scalar.pi", pi.equation())
    profile.record("G7", "scalar.G7", d.profile_axiom("scalar.G7", _g7(d, s, profile, v)))
    profile.record("G6b", "scalar.G6b", d.profile_axiom("scalar.G6b", _g6b(d, s, profile, v)))


def _dag_build_x1(d: _DagSession, var profile: _DagProfile) raises LibError -> _DagProfile:
    """Declare the foundational axioms and interleaved definitions in order, in one transaction.

    Args:
        d: The session, with the classical foundation (`_dag_build_classical`).
        profile: The foundation's existing roles; the Scalar roles are added.

    Returns:
        The profile with the Scalar roles.

    Raises:
        LibError: What the session refuses; the transaction is discarded first and no role is added.
    """
    var since = len(profile.entries)
    var tx = d.transaction()
    try:
        _choice_prefix_into(d, profile)
        _x1_rest_into(d, profile)
        profile.commit(tx, since)
    except e:
        raise _abandon(tx, e^)
    return profile^
