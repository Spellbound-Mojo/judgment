"""Real-coordinate uniqueness over a proof-DAG session, from G3, choice, and the finite field.

`re`'s choice predicate `λa. real a ∧ ∃b. real b ∧ x = a + i·b` is authored over fixed locals (it mentions the fixed
`x`), so its binders are fixed on one chain: `a` under the proof's frame and `b` under `a`'s. An expression's variables
lie on one chain of frames, so every step that mentions the predicate (or ε of it) runs under `b`'s frame, the
uniqueness branch's witness fixed below it (as is `_exists_elim`'s own variable, under the existential's), and the
result is lifted out over `b` and `a` (`_dag_choice._lift`).
Choice's instances are β-reduced by conversion before they are used.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, implies as dag_implies, lambda_ as dag_lambda,
)
from judgment_shell import contradiction_convertible as _contradiction_convertible, exists_elim as _exists_elim, exists_intro as _exists_intro, move_to as _move_to
from ._primitive_tags import _ZERO, _PLUS, _TIMES, _NEG, _INV, _FINITE, _REAL, _IMAG, _INDET
from ._dag_choice import _lift
from ._dag_field import _zero_product
from ._dag_order import _g3
from ._dag_proofs import _DagProofs
from ._dag_x1 import _DagSyntax


def _pair_body(s: _DagSyntax, x: DagExpr, a: DagExpr, b: DagExpr) raises LibError -> DagExpr:
    # real b ∧ x = a + i·b
    return s.conj([s.op(_REAL, [b]), s.eq(x, s.op(_PLUS, [a, s.op(_TIMES, [s.op(_IMAG, []), b])]))])


def _coordinate_body(s: _DagSyntax, x: DagExpr, a: DagExpr, b: DagExpr) raises LibError -> DagExpr:
    # real a ∧ ∃b. real b ∧ x = a + i·b
    return s.conj([s.op(_REAL, [a]), s.quantify(False, [b], _pair_body(s, x, a, b))])


def _real_part_real(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr, rx: DagStep) raises LibError -> DagStep:
    """`re x = x` under `c`, from `real x` (`rx`)."""
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var imag = s.op(_IMAG, [])
    var rz = _g3(d, p, c, 1, [], [])
    var fi = p.clause(d, c, "G3", 7, 11, [])
    var a = p.fix(d, c, s.scalar, "real_coordinate")
    var b = p.fix(d, a[0], s.scalar, "imaginary_coordinate")
    var at = a[1]
    var bt = b[1]
    # Every step that mentions the predicate (or ε of it) is on its binders' chain: the proof runs under the deepest
    # binder's frame, `b`'s (where `_exists_elim` fixes its own variable too), and is lifted out at the end.
    var w = b[0]
    var predicate = dag_lambda(at, _coordinate_body(s, x, at, bt))
    var equation = p.congr(d, c, _PLUS, [d.eq_refl(c, x), _zero_product(d, p, c, imag, fi)])
    var witness = _exists_intro(d, w, bt, _pair_body(s, x, x, bt), zero, d.and_intro(rz, d.eq_sym(equation)))
    witness = d.and_intro(rx, witness)
    var selected = d.import_symbol(p.profile.name("epsilon"), [s.scalar])(predicate)
    # The chosen existential binds its own variable `v`, fixed under `w`: ε's predicate already binds `b`, and a
    # session's binders are distinct variables. `v` is also the uniqueness branch's witness.
    var v = p.fix(d, w, s.scalar, "imaginary_coordinate")
    var vt = v[1]
    var instance = d.use(w, d.fact(p.profile.name("choice")), [predicate, x], [s.scalar])
    instance = d.convert(instance, dag_implies(_coordinate_body(s, x, x, bt), _coordinate_body(s, x, selected, vt)))
    var chosen = d.imp_elim(instance, witness)
    var ra = d.and_left(chosen)
    var fa = _g3(d, p, w, 0, [selected], [ra])
    var h = p.assume(d, v[0], _pair_body(s, x, selected, vt))
    var evidence = d.hypothesis(h)
    var rv = d.and_left(evidence)
    var fv = _g3(d, p, h, 0, [vt], [rv])
    var coordinates = d.and_right(evidence)
    var vzero = s.eq(vt, zero)
    var hz = p.assume(d, h, vzero)
    var hn = p.assume(d, h, s.not_(vzero))
    var inverse = p.g2(d, hn, 14, [vt], [fv, d.hypothesis(hn)])
    var negative_a = s.op(_NEG, [selected])
    var numerator = s.op(_PLUS, [x, negative_a])
    var rearrange = p.congr(d, hn, _PLUS, [coordinates, d.eq_refl(hn, negative_a)])
    rearrange = d.eq_trans(rearrange, p.congr(d, hn, _PLUS, [d.eq_refl(hn, s.op(_TIMES, [imag, vt])),
                                                              p.g2(d, hn, 12, [selected], [fa])]))
    var divide = p.congr(d, hn, _TIMES, [rearrange, d.eq_refl(hn, s.op(_INV, [vt]))])
    divide = d.eq_trans(divide, p.congr(d, hn, _TIMES, [d.eq_refl(hn, imag), d.and_right(inverse)]))
    var real_negative = _g3(d, p, hn, 5, [selected], [ra])
    var real_numerator = _g3(d, p, hn, 3, [x, negative_a], [rx, real_negative])
    var real_inverse = _g3(d, p, hn, 6, [vt], [rv, d.hypothesis(hn)])
    var real_quotient = _g3(d, p, hn, 4, [numerator, s.op(_INV, [vt])], [real_numerator, real_inverse])
    var impossible = d.eq_subst(s.op(_REAL, []), divide, real_quotient)
    var falsehood = _contradiction_convertible(d, p.clause(d, hn, "G3", 8, 11, []), impossible)
    var em = d.use(h, d.fact(p.profile.name("excluded_middle")), [vzero])
    var zero_proof = d.or_elim(em, d.imp_intro(hz, d.hypothesis(hz)), d.imp_intro(hn, d.false_elim(falsehood, vzero)))
    var product_zero = p.congr(d, h, _TIMES, [d.eq_refl(h, imag), zero_proof])
    product_zero = d.eq_trans(product_zero, _zero_product(d, p, h, imag, fi))
    var selected_eq = d.eq_sym(d.eq_trans(coordinates, p.congr(d, h, _PLUS, [d.eq_refl(h, selected), product_zero])))
    selected_eq = _exists_elim(d, d.and_right(chosen), v[0], h, selected_eq)
    var fx = _g3(d, p, c, 0, [x], [rx])
    var ite = d.fact(p.profile.name("ite_true"))
    var conditional = d.imp_elim(d.use(w, ite, [s.op(_FINITE, [x]), selected, s.op(_INDET, [])], [s.scalar]), fx)
    var re = d.import_symbol(p.profile.name("re"))
    var result = d.convert(d.eq_trans(conditional, _move_to(d, selected_eq, w)), s.eq(re(x), x), [re])
    return _lift(d, _lift(d, result, b[0], zero), a[0], zero)


def _closed_real_part(d: _DagSession, mut p: _DagProofs) raises LibError -> DagStep:
    """`∀x. real x → re x = x`, closed at the base frame."""
    var s = p.s.copy()
    var root = d.base()
    var x = p.fix(d, root, s.scalar, "x")
    var h = p.assume(d, x[0], s.op(_REAL, [x[1]]))
    var proof = _real_part_real(d, p, h, x[1], d.hypothesis(h))
    return d.discharge(_move_to(d, proof, h), [h, x[0]])
