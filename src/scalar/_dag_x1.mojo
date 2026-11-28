"""The scalar prelude and foundational choice laws over a proof-DAG session.

The declarations, with their names and order:

- the prelude: the carrier `scalar.Scalar`, its seventeen primitive operations, and the definitions `scalar.nat0`
  (Definition O-2's induction predicate) and `scalar.integer`;
- the choice prefix: the conditional `scalar.ite` (judgment's polymorphic `λP x y. ε z. (P → z = x) ∧ (¬P → z = y)`),
  G1–G3, the coordinates `scalar.re` and `scalar.im` (E-1), `scalar.conj` and `scalar.abs2`, then G4 and G5.

`_DagSyntax` gives the statement builders `op` by primitive tag, `eq`, `not_`, `imp`, `or_`, `iff`, `conj` and
`quantify` over the session's expressions. The statements are theory/axioms.md's; nothing here changes them. Each
axiom is declared with `Session.profile_axiom`, so labels classify it `PROFILE_AXIOM`.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow, exists as dag_exists, forall as dag_forall, iff as dag_iff, implies as dag_implies, lambda_ as dag_lambda,
)
from ._primitive_tags import (
    _ZERO, _ONE, _PLUS, _TIMES, _NEG, _INV, _POW, _FINITE, _REAL, _LT, _LE, _INDET, _CINF, _DINF, _IMAG, _EXP,
)
from ._dag_classical import _DagProfile, _Fresh, _abandon
from ._handles import _primitive_names


def _apply(f: DagExpr, args: List[DagExpr]) raises LibError -> DagExpr:
    # f a₁ … aₙ: the session's application is canonical, so applying one argument at a time builds the same term.
    var result = f
    for a in args:
        result = result(a)
    return result


struct _DagSyntax(Copyable):
    """The primitives at hand and the logical constructors."""

    var scalar: DagType
    var constants: List[DagExpr]

    def __init__(out self, scalar: DagType, var constants: List[DagExpr]):
        self.scalar = scalar
        self.constants = constants^

    def op(self, index: Int, args: List[DagExpr]) raises LibError -> DagExpr:
        """Apply a primitive by its declaration-order tag."""
        return _apply(self.constants[index - 1], args)

    def eq(self, left: DagExpr, right: DagExpr) raises LibError -> DagExpr:
        return left == right

    def not_(self, p: DagExpr) raises LibError -> DagExpr:
        return ~p

    def imp(self, guard: DagExpr, conclusion: DagExpr) raises LibError -> DagExpr:
        return dag_implies(guard, conclusion)

    def or_(self, left: DagExpr, right: DagExpr) raises LibError -> DagExpr:
        return left | right

    def iff(self, left: DagExpr, right: DagExpr) raises LibError -> DagExpr:
        return dag_iff(left, right)

    def conj(self, clauses: List[DagExpr]) raises LibError -> DagExpr:
        """Right-associate a nonempty clause list."""
        var result = clauses[len(clauses) - 1]
        for offset in range(1, len(clauses)):
            result = clauses[len(clauses) - 1 - offset] & result
        return result

    def quantify(self, universal: Bool, variables: List[DagExpr], body: DagExpr) raises LibError -> DagExpr:
        """Bind the variables outermost first."""
        var result = body
        for offset in range(len(variables)):
            var v = variables[len(variables) - 1 - offset]
            result = dag_forall(v, result) if universal else dag_exists(v, result)
        return result


def _dag_syntax(d: _DagSession, profile: _DagProfile) raises LibError -> _DagSyntax:
    # The carrier and the primitives, resolved through the session by their roles' names.
    var scalar = d.import_type(profile.name("carrier"))
    var constants = List[DagExpr]()
    for name in _primitive_names():
        constants.append(d.import_symbol(profile.name(name)))
    return _DagSyntax(scalar, constants^)


def _prelude_into(d: _DagSession, mut profile: _DagProfile, mut v: _Fresh) raises LibError:
    # The prelude.
    var scalar = d.declare_type("scalar.Scalar")
    profile.record("carrier", "scalar.Scalar", scalar)
    var prop = d.prop_type()
    var unary = dag_arrow(scalar, scalar)
    var binary = dag_arrow(scalar, unary)
    var predicate = dag_arrow(scalar, prop)
    var relation = dag_arrow(scalar, predicate)
    var types: List[DagType] = [
        scalar, scalar, binary, binary, unary, unary, binary, predicate, predicate, relation, relation,
        scalar, scalar, unary, scalar, unary, unary,
    ]
    var names = _primitive_names()
    for i in range(len(names)):
        profile.record(names[i], String("scalar.", names[i]), d.symbol(String("scalar.", names[i]), types[i]))
    var s = _dag_syntax(d, profile)
    # Definition O-2: nat0 x := ∀P. P 0 → (∀y. P y → P (y + 1)) → P x.
    var x = v(d, "x", scalar)
    var p = v(d, "P", predicate)
    var y = v(d, "y", scalar)
    var step = dag_forall(y, s.imp(p(y), p(s.op(_PLUS, [y, s.op(_ONE, [])]))))
    var induction = s.imp(p(s.op(_ZERO, [])), s.imp(step, p(x)))
    var nat0 = d.define("scalar.nat0", dag_lambda(x, dag_forall(p, induction)))
    profile.record("nat0", "scalar.nat0", nat0.equation())
    # integer x := nat0 x ∨ nat0 (−x).
    var z = v(d, "x", scalar)
    var n = nat0.symbol()
    var integer = d.define("scalar.integer", dag_lambda(z, s.or_(n(z), n(s.op(_NEG, [z])))))
    profile.record("integer", "scalar.integer", integer.equation())


def _ite_into(d: _DagSession, mut profile: _DagProfile, mut v: _Fresh) raises LibError:
    # `conditional_body` at a schematic α: λP x y. ε z. (P → z = x) ∧ (¬P → z = y).
    var alpha = d.type_var("scalar.ite.a")
    var p = v(d, "P", d.prop_type())
    var x = v(d, "x", alpha)
    var y = v(d, "y", alpha)
    var z = v(d, "z", alpha)
    var predicate = dag_lambda(z, dag_implies(p, z == x) & dag_implies(~p, z == y))
    var choice = d.import_symbol(profile.name("epsilon"), [alpha])
    var ite = d.define("scalar.ite", dag_lambda(p, dag_lambda(x, dag_lambda(y, choice(predicate)))))
    profile.record("ite", "scalar.ite", ite.equation())


def _g1(d: _DagSession, s: _DagSyntax, mut v: _Fresh) raises LibError -> DagExpr:
    """G1: classification, disjoint classes, direction equivalence, and invalid directions."""
    var x = v(d, "x", s.scalar)
    var z = v(d, "z", s.scalar)
    var c = v(d, "c", s.scalar)
    var zero = s.op(_ZERO, [])
    var indet = s.op(_INDET, [])
    var cinf = s.op(_CINF, [])
    var dx = s.op(_DINF, [x])
    var dz = s.op(_DINF, [z])
    var fx = s.op(_FINITE, [x])
    var fz = s.op(_FINITE, [z])
    var nx = s.not_(s.eq(x, zero))
    var nz = s.not_(s.eq(z, zero))
    var valid_x = s.conj([fx, nx])
    var witness = s.conj([fz, nz])
    witness = s.conj([witness, s.eq(x, dz)])
    witness = s.quantify(False, [z], witness)
    var classification = s.or_(s.eq(x, cinf), witness)
    classification = s.or_(s.eq(x, indet), classification)
    classification = s.or_(fx, classification)
    classification = s.quantify(True, [x], classification)
    var exceptional = s.conj([s.not_(s.op(_FINITE, [indet])), s.not_(s.op(_FINITE, [cinf])), s.not_(s.eq(indet, cinf))])
    var directed = s.conj([s.not_(s.op(_FINITE, [dx])), s.not_(s.eq(dx, indet)), s.not_(s.eq(dx, cinf))])
    directed = s.quantify(True, [x], s.imp(valid_x, directed))
    var multiple = s.conj([s.op(_REAL, [c]), s.op(_LT, [zero, c]), s.eq(x, s.op(_TIMES, [c, z]))])
    multiple = s.quantify(False, [c], multiple)
    var same_direction = s.iff(s.eq(dx, dz), multiple)
    same_direction = s.imp(s.conj([fx, nx, fz, nz]), same_direction)
    same_direction = s.quantify(True, [x, z], same_direction)
    var invalid = s.quantify(True, [x], s.imp(s.not_(valid_x), s.eq(dx, indet)))
    return s.conj([classification, exceptional, directed, same_direction, invalid])


def _g2(d: _DagSession, s: _DagSyntax, mut v: _Fresh) raises LibError -> DagExpr:
    """G2: the finite field laws, including all closure and nonzero guards."""
    var x = v(d, "x", s.scalar)
    var y = v(d, "y", s.scalar)
    var z = v(d, "z", s.scalar)
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var fx = s.op(_FINITE, [x])
    var fxy = s.conj([fx, s.op(_FINITE, [y])])
    var fxyz = s.conj([fx, s.op(_FINITE, [y]), s.op(_FINITE, [z])])
    var clauses: List[DagExpr] = [s.op(_FINITE, [zero]), s.op(_FINITE, [one]), s.not_(s.eq(zero, one))]
    for op in [_PLUS, _TIMES]:
        clauses.append(s.quantify(True, [x, y], s.imp(fxy, s.op(_FINITE, [s.op(op, [x, y])]))))
    clauses.append(s.quantify(True, [x], s.imp(fx, s.op(_FINITE, [s.op(_NEG, [x])]))))
    for op in [_PLUS, _TIMES]:
        var assoc = s.eq(s.op(op, [s.op(op, [x, y]), z]), s.op(op, [x, s.op(op, [y, z])]))
        clauses.append(s.quantify(True, [x, y, z], s.imp(fxyz, assoc)))
        var comm = s.eq(s.op(op, [x, y]), s.op(op, [y, x]))
        clauses.append(s.quantify(True, [x, y], s.imp(fxy, comm)))
        var unit = s.eq(s.op(op, [x, zero if op == _PLUS else one]), x)
        clauses.append(s.quantify(True, [x], s.imp(fx, unit)))
    var negation = s.eq(s.op(_PLUS, [x, s.op(_NEG, [x])]), zero)
    clauses.append(s.quantify(True, [x], s.imp(fx, negation)))
    var distribution = s.eq(s.op(_TIMES, [x, s.op(_PLUS, [y, z])]),
                            s.op(_PLUS, [s.op(_TIMES, [x, y]), s.op(_TIMES, [x, z])]))
    clauses.append(s.quantify(True, [x, y, z], s.imp(fxyz, distribution)))
    var inverse = s.op(_INV, [x])
    var inverse_laws = s.conj([s.op(_FINITE, [inverse]), s.eq(s.op(_TIMES, [x, inverse]), one)])
    var finite_nonzero = s.conj([fx, s.not_(s.eq(x, zero))])
    clauses.append(s.quantify(True, [x], s.imp(finite_nonzero, inverse_laws)))
    return s.conj(clauses)


def _g3(d: _DagSession, s: _DagSyntax, mut v: _Fresh) raises LibError -> DagExpr:
    """G3: the real subfield, imaginary unit, and existence of real coordinates."""
    var x = v(d, "x", s.scalar)
    var a = v(d, "a", s.scalar)
    var b = v(d, "b", s.scalar)
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var imag = s.op(_IMAG, [])
    var rx = s.op(_REAL, [x])
    var clauses: List[DagExpr] = [s.quantify(True, [x], s.imp(rx, s.op(_FINITE, [x]))), s.op(_REAL, [zero]),
                                  s.op(_REAL, [one])]
    var real_pair = s.conj([rx, s.op(_REAL, [a])])
    for op in [_PLUS, _TIMES]:
        clauses.append(s.quantify(True, [x, a], s.imp(real_pair, s.op(_REAL, [s.op(op, [x, a])]))))
    clauses.append(s.quantify(True, [x], s.imp(rx, s.op(_REAL, [s.op(_NEG, [x])]))))
    var real_nonzero = s.conj([rx, s.not_(s.eq(x, zero))])
    clauses.append(s.quantify(True, [x], s.imp(real_nonzero, s.op(_REAL, [s.op(_INV, [x])]))))
    clauses.append(s.op(_FINITE, [imag]))
    clauses.append(s.not_(s.op(_REAL, [imag])))
    clauses.append(s.eq(s.op(_TIMES, [imag, imag]), s.op(_NEG, [one])))
    var coordinates = s.conj([s.op(_REAL, [a]), s.op(_REAL, [b]), s.eq(x, s.op(_PLUS, [a, s.op(_TIMES, [imag, b])]))])
    coordinates = s.quantify(False, [a, b], coordinates)
    clauses.append(s.quantify(True, [x], s.imp(s.op(_FINITE, [x]), coordinates)))
    return s.conj(clauses)


def _ext_body(s: _DagSyntax, x: DagExpr) raises LibError -> DagExpr:
    var positive = s.op(_DINF, [s.op(_ONE, [])])
    var negative = s.op(_DINF, [s.op(_NEG, [s.op(_ONE, [])])])
    return s.or_(s.op(_REAL, [x]), s.or_(s.eq(x, positive), s.eq(x, negative)))


def _g4(d: _DagSession, s: _DagSyntax, mut v: _Fresh) raises LibError -> DagExpr:
    """G4: the complete real order."""
    var x = v(d, "x", s.scalar)
    var y = v(d, "y", s.scalar)
    var w = v(d, "w", s.scalar)
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var rx = s.op(_REAL, [x])
    var rxy = s.conj([rx, s.op(_REAL, [y])])
    var rxyw = s.conj([rx, s.op(_REAL, [y]), s.op(_REAL, [w])])
    var clauses = List[DagExpr]()
    clauses.append(s.quantify(True, [x], s.imp(rx, s.not_(s.op(_LT, [x, x])))))
    var trans = s.imp(s.op(_LT, [x, y]), s.imp(s.op(_LT, [y, w]), s.op(_LT, [x, w])))
    clauses.append(s.quantify(True, [x, y, w], s.imp(rxyw, trans)))
    var total = s.or_(s.op(_LT, [x, y]), s.or_(s.eq(x, y), s.op(_LT, [y, x])))
    clauses.append(s.quantify(True, [x, y], s.imp(rxy, total)))
    var addition = s.imp(s.op(_LT, [x, y]), s.op(_LT, [s.op(_PLUS, [x, w]), s.op(_PLUS, [y, w])]))
    clauses.append(s.quantify(True, [x, y, w], s.imp(rxyw, addition)))
    var product = s.imp(s.op(_LT, [zero, x]), s.imp(s.op(_LT, [zero, y]), s.op(_LT, [zero, s.op(_TIMES, [x, y])])))
    clauses.append(s.quantify(True, [x, y], s.imp(rxy, product)))
    clauses.append(s.op(_LT, [zero, one]))
    var le = s.iff(s.op(_LE, [x, y]), s.or_(s.op(_LT, [x, y]), s.eq(x, y)))
    clauses.append(s.quantify(True, [x, y], s.imp(rxy, le)))
    # Completeness quantifies over Scalar → Prop.
    var p = v(d, "P", dag_arrow(s.scalar, d.prop_type()))
    var a = v(d, "a", s.scalar)
    var b = v(d, "b", s.scalar)
    var sup = v(d, "s", s.scalar)
    var pa = p(a)
    var inhabited = s.quantify(False, [a], pa)
    var real_only = s.quantify(True, [a], s.imp(pa, s.op(_REAL, [a])))
    var upper_b = s.quantify(True, [a], s.imp(pa, s.op(_LE, [a, b])))
    var bounded = s.quantify(False, [b], s.conj([s.op(_REAL, [b]), upper_b]))
    var upper_s = s.quantify(True, [a], s.imp(pa, s.op(_LE, [a, sup])))
    var least = s.quantify(True, [b], s.imp(s.op(_REAL, [b]), s.imp(upper_b, s.op(_LE, [sup, b]))))
    var exists_sup = s.quantify(False, [sup], s.conj([s.op(_REAL, [sup]), upper_s, least]))
    var completeness = s.imp(inhabited, s.imp(real_only, s.imp(bounded, exists_sup)))
    clauses.append(dag_forall(p, completeness))
    return s.conj(clauses)


def _g5(d: _DagSession, s: _DagSyntax, mut v: _Fresh) raises LibError -> DagExpr:
    """G5: the order's extension to the two real infinities."""
    var x = v(d, "x", s.scalar)
    var y = v(d, "y", s.scalar)
    var z = v(d, "z", s.scalar)
    var positive = s.op(_DINF, [s.op(_ONE, [])])
    var negative = s.op(_DINF, [s.op(_NEG, [s.op(_ONE, [])])])
    var ext_x = _ext_body(s, x)
    var domain = s.imp(s.op(_LT, [x, y]), s.conj([ext_x, _ext_body(s, y)]))
    var between = s.imp(s.op(_REAL, [x]), s.conj([s.op(_LT, [negative, x]), s.op(_LT, [x, positive])]))
    var le = s.iff(s.op(_LE, [x, y]), s.or_(s.op(_LT, [x, y]), s.conj([s.eq(x, y), ext_x])))
    return s.conj([
        s.quantify(True, [x, y], domain),
        s.quantify(True, [x], between),
        s.op(_LT, [negative, positive]),
        s.quantify(True, [x], s.not_(s.op(_LT, [x, x]))),
        s.quantify(True, [x, y], le),
        s.quantify(True, [x, y, z], s.imp(s.op(_LT, [x, y]), s.imp(s.op(_LT, [y, z]), s.op(_LT, [x, z])))),
    ])


def _coordinate(d: _DagSession, s: _DagSyntax, profile: _DagProfile, imaginary: Bool,
                mut v: _Fresh) raises LibError -> DagExpr:
    # E-1: λz. ite (finite z) (ε a. real a ∧ ∃b. real b ∧ z = pair) indet, the pair's coordinates swapped for im.
    var z = v(d, "z", s.scalar)
    var a = v(d, "a", s.scalar)
    var b = v(d, "b", s.scalar)
    var real_part = b if imaginary else a
    var imag_part = a if imaginary else b
    var pair = s.op(_PLUS, [real_part, s.op(_TIMES, [s.op(_IMAG, []), imag_part])])
    var other = s.quantify(False, [b], s.conj([s.op(_REAL, [b]), s.eq(z, pair)]))
    var predicate = dag_lambda(a, s.conj([s.op(_REAL, [a]), other]))
    var selected = d.import_symbol(profile.name("epsilon"), [s.scalar])(predicate)
    var ite = d.import_symbol(profile.name("ite"), [s.scalar])
    return dag_lambda(z, _apply(ite, [s.op(_FINITE, [z]), selected, s.op(_INDET, [])]))


def _derived_coordinate(d: _DagSession, s: _DagSyntax, profile: _DagProfile, squared_norm: Bool,
                        mut v: _Fresh) raises LibError -> DagExpr:
    # E-1's conjugate x ↦ re x + −(i · im x), or squared absolute value x ↦ re x ^ 2 + im x ^ 2.
    var x = v(d, "x", s.scalar)
    var re = d.import_symbol(profile.name("re"))(x)
    var im = d.import_symbol(profile.name("im"))(x)
    var body: DagExpr
    if squared_norm:
        var one = s.op(_ONE, [])
        var two = s.op(_PLUS, [one, one])
        body = s.op(_PLUS, [s.op(_POW, [re, two]), s.op(_POW, [im, two])])
    else:
        body = s.op(_PLUS, [re, s.op(_NEG, [s.op(_TIMES, [s.op(_IMAG, []), im])])])
    return dag_lambda(x, body)


def _choice_prefix_into(d: _DagSession, mut profile: _DagProfile) raises LibError:
    # The prelude, then the choice prefix's declarations in order.
    var v = _Fresh("scalar")
    _prelude_into(d, profile, v)
    _ite_into(d, profile, v)
    var s = _dag_syntax(d, profile)
    var statements: List[DagExpr] = [_g1(d, s, v), _g2(d, s, v), _g3(d, s, v)]
    var names: List[String] = ["G1", "G2", "G3"]
    for i in range(3):
        var fact = d.profile_axiom(String("scalar.", names[i]), statements[i])
        profile.record(names[i], String("scalar.", names[i]), fact)
    for imaginary in [False, True]:
        var role = String("im" if imaginary else "re")
        var coordinate = d.define(String("scalar.", role), _coordinate(d, s, profile, imaginary, v))
        profile.record(role, String("scalar.", role), coordinate.equation())
    for squared in [False, True]:
        var role = String("abs2" if squared else "conj")
        var derived = d.define(String("scalar.", role), _derived_coordinate(d, s, profile, squared, v))
        profile.record(role, String("scalar.", role), derived.equation())
    statements = [_g4(d, s, v), _g5(d, s, v)]
    names = ["G4", "G5"]
    for i in range(2):
        var fact = d.profile_axiom(String("scalar.", names[i]), statements[i])
        profile.record(names[i], String("scalar.", names[i]), fact)


def _dag_choice_prefix(d: _DagSession, var profile: _DagProfile) raises LibError -> _DagProfile:
    """Declare the foundational prelude and choice laws over the classical profile in one transaction.

    Args:
        d: The session, with the classical foundation (`_dag_build_classical`).
        profile: The foundation's roles; the prefix's are added.

    Returns:
        The profile with the prefix's roles.

    Raises:
        LibError: What the session refuses; the transaction is discarded first and no role is added.
    """
    var extended = profile.copy()
    var since = len(extended.entries)
    var tx = d.transaction()
    try:
        _choice_prefix_into(d, extended)
        extended.commit(tx, since)
    except e:
        raise _abandon(tx, e^)
    return extended^
