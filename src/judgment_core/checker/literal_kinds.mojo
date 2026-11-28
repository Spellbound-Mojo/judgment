"""Literal kinds in the theory pass: the declaration's check and the laws it cites (K1.3, Definition T-7; C1.4; K2.2).

A `LiteralKind` declaration (layout `SNT?T;*NR;*ND;?D;`: name,
implementation, carrier, an optional domain, the bindings as
`(LiteralOp, instance)` pairs, the laws as `(LiteralLaw code, declaration)`
pairs, an optional base kind) is accepted when:

- the implementation is one of C1.4's: `EXACT_INTEGER`, `EXACT_RATIONAL`,
  `FORMAL_POLYNOMIAL`;
- its head `lit:<name>` is registered as a literal head;
- the carrier is a ground type before it, headed by a type constructor
  other than the arrow, that no literal kind of the parent's signature
  binds;
- a polynomial kind names a base, an `EXACT_RATIONAL` kind visible in the
  parent on another carrier, and has no domain; no other kind names one;
- the domain, if any, is a closed term of type `C → Prop`;
- each bound operation is one the implementation has, bound once, to a
  closed instance of a plain `Constant` (`EXPONENT` also of a definition;
  never an overloaded constant, as C1.4 says) of the operation's type, the instances pairwise distinct and
  none `eq[C]`; the required operations are bound; `POW` with `EXPONENT`
  (a polynomial kind: `POW` only when its base binds `EXPONENT`); the
  integer kind binds no `INV`;
- `ADD` and `MUL` are ACU instances of the parent's signature whose units
  are the instances bound to `ZERO` and `ONE`, and no other bound instance
  is an ACU instance;
- each law the bindings require (Definitions C-5 and C-5P) is cited once,
  by a theorem or axiom visible in the parent whose statement, read in the
  parent's signature, is exactly the law built here; no other law is cited.

The laws are built with the checker's canonical constructors in the
parent's signature, in C1.4's one concrete form: quantifiers nested with
the first-listed variable outermost, implications and disjunctions nested
to the right, the guards first in the order of the variables.

Refusals: `MISMATCH` (`DETAIL_DECL_FORM`) for a malformed or wrong
declaration, `SIDE_CONDITION` for a conflict with the parent's signature,
`UNSUPPORTED` for an unknown implementation.
"""
from termbank.dag import DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_LITERAL_KIND, DECL_PROVEN, SegId

from ..checker_base import (
    CheckFail, DETAIL_DECL_FORM, DETAIL_TYPE, DETAIL_VISIBLE, K_CONSTANT, K_LITERAL, K_TYPE_CONSTRUCTOR, NONE, NO_REF,
    OP_ADD, OP_COEFF, OP_COUNT, OP_EXPONENT, OP_INDET, OP_INV, OP_LE, OP_LT, OP_MUL, OP_NEG, OP_ONE, OP_POW, OP_ZERO,
    Ref, RefusalKind, fail,
)
from ..checker_engine import canonical_app, instance_info, make_spine, rebuild, type_arity
from ..checker_facts import th_after, th_includes
from ..checker_scratch import Scratch
from ..checker_terms import make_bvar, make_node, t_arity, t_class, t_head, type_params
from .dag_view import DagCheckView, _fail

comptime IMPL_INTEGER: UInt32 = 1
"""`LiteralImpl.EXACT_INTEGER`."""
comptime IMPL_RATIONAL: UInt32 = 2
"""`LiteralImpl.EXACT_RATIONAL`."""
comptime IMPL_POLYNOMIAL: UInt32 = 3
"""`LiteralImpl.FORMAL_POLYNOMIAL`."""
comptime LAW_COUNT = 32
"""Literal laws: R1–R7 0–6, O1–O7 7–13, F1–F2 14–15, E1–E4 16–19, P1–P4 20–23, Q1–Q8 24–31."""
comptime _Q1 = 24


def law_required(code: Int, impl: UInt32, has_pow: Bool, has_domain: Bool) -> Bool:
    """Whether a literal kind must cite a law; it may cite no other (Definitions C-5 and C-5P).

    Args:
        code: The law's number.
        impl: The implementation.
        has_pow: Whether `POW` is bound.
        has_domain: Whether a domain is given.

    Returns:
        The answer.
    """
    if impl == IMPL_POLYNOMIAL:
        return code >= _Q1 and (code < _Q1 + 6 or has_pow)
    if code >= _Q1:
        return False
    # R1–R5, F1 and E4 conclude D t: without a domain they would state only True.
    if not has_domain and (code <= 4 or code == 14 or code == 19):
        return False
    if code <= 13:
        return True
    var rational = impl == IMPL_RATIONAL
    if code <= 15:
        return rational
    if code <= 22:
        return has_pow
    return has_pow and rational


struct _Law(Movable):
    """Builds closed statements canonically in one signature over one carrier."""

    var sig: UInt32
    var carrier: Ref
    var not_h: UInt32
    var iff_h: UInt32

    def __init__(out self, sig: UInt32, carrier: Ref, not_h: UInt32, iff_h: UInt32):
        self.sig = sig
        self.carrier = carrier
        self.not_h = not_h
        self.iff_h = iff_h

    def app(self, v: DagCheckView, mut s: Scratch, f: Ref, args: List[Ref]) raises CheckFail -> Ref:
        var at = len(s.refs)
        for a in args:
            s.refs.append(a)
        return canonical_app(v, s, self.sig, f, at)

    def spine(self, v: DagCheckView, mut s: Scratch, head: UInt32, args: List[Ref]) raises CheckFail -> Ref:
        var at = len(s.refs)
        for a in args:
            s.refs.append(a)
        return make_spine(v, s, self.sig, head, at)

    def forall(self, v: DagCheckView, mut s: Scratch, count: Int, body: Ref) raises CheckFail -> Ref:
        var core = v.core()
        var t = body
        for _ in range(count):
            var at = len(s.refs)
            s.refs.append(self.carrier)
            s.refs.append(t)
            var lam = make_node(v, s, core.lam, 0, 0, at)
            t = self.spine(v, s, core.forall_, [self.carrier, lam])
        return t

    def eq(self, v: DagCheckView, mut s: Scratch, a: Ref, b: Ref) raises CheckFail -> Ref:
        return self.spine(v, s, v.core().eq, [self.carrier, a, b])

    def imp(self, v: DagCheckView, mut s: Scratch, a: Ref, b: Ref) raises CheckFail -> Ref:
        return self.spine(v, s, v.core().imp, [a, b])

    def or_(self, v: DagCheckView, mut s: Scratch, a: Ref, b: Ref) raises CheckFail -> Ref:
        return self.spine(v, s, v.core().or_, [a, b])

    def not_(self, v: DagCheckView, mut s: Scratch, a: Ref) raises CheckFail -> Ref:
        return self.spine(v, s, self.not_h, [a])

    def iff(self, v: DagCheckView, mut s: Scratch, a: Ref, b: Ref) raises CheckFail -> Ref:
        return self.spine(v, s, self.iff_h, [a, b])


def _holds(v: DagCheckView, mut s: Scratch, q: _Law, domain: Ref, t: Ref) raises CheckFail -> Ref:
    if domain == NO_REF:
        raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)
    return q.app(v, s, domain, [t])


def _guard(v: DagCheckView, mut s: Scratch, q: _Law, domain: Ref, vars: List[Ref], body: Ref) raises CheckFail -> Ref:
    # D x₁ → … → D xₙ → body, or the body without a domain.
    if domain == NO_REF:
        return body
    var t = body
    var i = len(vars) - 1
    while i >= 0:
        t = q.imp(v, s, q.app(v, s, domain, [vars[i]]), t)
        i -= 1
    return t


def _core_head(v: DagCheckView, mut s: Scratch, name: StaticString) raises CheckFail -> UInt32:
    # The head of a logic-core declaration, found by its name in the core's segment.
    ref view = v.view
    var expected = name.as_bytes()
    var e = v.theory_entry(v.core().root, 0)
    var seg = SegId(UInt32(e >> 32))
    var hit = NONE
    var work = 0
    try:
        for pos in range(1, Int(e & 0xFFFF_FFFF) + 1):
            work += 1
            var found = view.decl_at(seg, UInt32(pos))
            if not found:
                continue
            var n = view.decl(found.value()).name
            if n.index == NONE or view.pool_length(n) != len(expected):
                continue
            var same = True
            for i in range(len(expected)):
                work += 1
                if view.pool_byte(n, i) != expected[i]:
                    same = False
                    break
            if same:
                hit = found.value().index
                break
    except e2:
        raise _fail(e2)
    s.charge(UInt64(work))
    if hit == NONE:
        raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)
    return v.decl_head(hit)


def literal_law(v: DagCheckView, mut s: Scratch, sig: UInt32, code: Int, carrier: Ref, domain: Ref,
                bindings: List[Ref], base: UInt32) raises CheckFail -> Ref:
    """Build the statement of a literal law for these bindings, canonical in the signature (Definitions C-5, C-5P).

    Args:
        v: The view.
        s: The scratch.
        sig: The parent's signature theory.
        code: The law's number.
        carrier: `C`.
        domain: `D`, or `NO_REF`.
        bindings: The bound instances by `LiteralOp` code, `NO_REF` where unbound.
        base: A polynomial kind's base; `NONE` otherwise.

    Returns:
        The statement.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `INTERNAL` for a law its kind cannot have.
    """
    var q = _Law(sig, carrier, _core_head(v, s, "core.not"), _core_head(v, s, "core.iff"))
    if code >= _Q1:
        return _poly_law(v, s, q, code - _Q1, bindings, base)
    var zero = bindings[OP_ZERO]
    var one = bindings[OP_ONE]
    var add = bindings[OP_ADD]
    var mul = bindings[OP_MUL]
    var negate = bindings[OP_NEG]
    var lt = bindings[OP_LT]
    var le = bindings[OP_LE]
    var inverse = bindings[OP_INV]
    var pow = bindings[OP_POW]
    var expo = bindings[OP_EXPONENT]
    var v0 = make_bvar(v, s, 0)
    var v1 = make_bvar(v, s, 1)
    var v2 = make_bvar(v, s, 2)
    if code == 0 or code == 1:
        return _holds(v, s, q, domain, zero if code == 0 else one)
    if code == 2 or code == 3:
        var r = _holds(v, s, q, domain, q.app(v, s, add if code == 2 else mul, [v1, v0]))
        return q.forall(v, s, 2, _guard(v, s, q, domain, [v1, v0], r))
    if code == 4:
        var r = _holds(v, s, q, domain, q.app(v, s, negate, [v0]))
        return q.forall(v, s, 1, _guard(v, s, q, domain, [v0], r))
    if code == 5:
        var r = q.eq(v, s, q.app(v, s, add, [v0, q.app(v, s, negate, [v0])]), zero)
        return q.forall(v, s, 1, _guard(v, s, q, domain, [v0], r))
    if code == 6:
        var left = q.app(v, s, mul, [v2, q.app(v, s, add, [v1, v0])])
        var right = q.app(v, s, add, [q.app(v, s, mul, [v2, v1]), q.app(v, s, mul, [v2, v0])])
        return q.forall(v, s, 3, _guard(v, s, q, domain, [v2, v1, v0], q.eq(v, s, left, right)))
    if code == 7:
        var r = q.not_(v, s, q.app(v, s, lt, [v0, v0]))
        return q.forall(v, s, 1, _guard(v, s, q, domain, [v0], r))
    if code == 8:
        var r = q.imp(v, s, q.app(v, s, lt, [v2, v1]), q.imp(v, s, q.app(v, s, lt, [v1, v0]), q.app(v, s, lt, [v2, v0])))
        return q.forall(v, s, 3, _guard(v, s, q, domain, [v2, v1, v0], r))
    if code == 9:
        var r = q.or_(v, s, q.app(v, s, lt, [v1, v0]), q.or_(v, s, q.eq(v, s, v1, v0), q.app(v, s, lt, [v0, v1])))
        return q.forall(v, s, 2, _guard(v, s, q, domain, [v1, v0], r))
    if code == 10:
        var r = q.imp(v, s, q.app(v, s, lt, [v2, v1]),
                      q.app(v, s, lt, [q.app(v, s, add, [v2, v0]), q.app(v, s, add, [v1, v0])]))
        return q.forall(v, s, 3, _guard(v, s, q, domain, [v2, v1, v0], r))
    if code == 11:
        var r = q.imp(v, s, q.app(v, s, lt, [zero, v1]),
                      q.imp(v, s, q.app(v, s, lt, [zero, v0]), q.app(v, s, lt, [zero, q.app(v, s, mul, [v1, v0])])))
        return q.forall(v, s, 2, _guard(v, s, q, domain, [v1, v0], r))
    if code == 12:
        return q.app(v, s, lt, [zero, one])
    if code == 13:
        var right = q.or_(v, s, q.app(v, s, lt, [v1, v0]), q.eq(v, s, v1, v0))
        var r = q.iff(v, s, q.app(v, s, le, [v1, v0]), right)
        return q.forall(v, s, 2, _guard(v, s, q, domain, [v1, v0], r))
    if code == 14:
        var nonzero = q.not_(v, s, q.eq(v, s, v0, zero))
        var r = q.imp(v, s, nonzero, _holds(v, s, q, domain, q.app(v, s, inverse, [v0])))
        return q.forall(v, s, 1, _guard(v, s, q, domain, [v0], r))
    if code == 15:
        var nonzero = q.not_(v, s, q.eq(v, s, v0, zero))
        var r = q.imp(v, s, nonzero, q.eq(v, s, q.app(v, s, mul, [v0, q.app(v, s, inverse, [v0])]), one))
        return q.forall(v, s, 1, _guard(v, s, q, domain, [v0], r))
    if code == 16:
        return q.app(v, s, expo, [zero])
    if code == 17:
        return q.forall(v, s, 1, q.imp(v, s, q.app(v, s, expo, [v0]), q.app(v, s, expo, [q.app(v, s, add, [v0, one])])))
    if code == 18:
        return q.forall(v, s, 1, q.imp(v, s, q.app(v, s, expo, [v0]), q.app(v, s, expo, [q.app(v, s, negate, [v0])])))
    if code == 19:
        return q.forall(v, s, 1, q.imp(v, s, q.app(v, s, expo, [v0]), _holds(v, s, q, domain, v0)))
    if code == 20:
        var nonzero = q.not_(v, s, q.eq(v, s, v0, zero))
        var r = q.imp(v, s, nonzero, q.eq(v, s, q.app(v, s, pow, [v0, zero]), one))
        return q.forall(v, s, 1, _guard(v, s, q, domain, [v0], r))
    if code == 21:
        var nonzero = q.not_(v, s, q.eq(v, s, v1, zero))
        var left = q.app(v, s, pow, [v1, q.app(v, s, add, [v0, one])])
        var right = q.app(v, s, mul, [v1, q.app(v, s, pow, [v1, v0])])
        var r = q.imp(v, s, q.app(v, s, expo, [v0]),
                      q.imp(v, s, nonzero, q.imp(v, s, q.app(v, s, le, [zero, v0]), q.eq(v, s, left, right))))
        return q.forall(v, s, 2, _guard(v, s, q, domain, [v1], r))
    if code == 22:
        var r = q.imp(v, s, q.app(v, s, expo, [v0]),
                      q.imp(v, s, q.app(v, s, lt, [zero, v0]), q.eq(v, s, q.app(v, s, pow, [zero, v0]), zero)))
        return q.forall(v, s, 1, r)
    if code == 23:
        var nonzero = q.not_(v, s, q.eq(v, s, v1, zero))
        var left = q.app(v, s, pow, [v1, q.app(v, s, negate, [v0])])
        var right = q.app(v, s, inverse, [q.app(v, s, pow, [v1, v0])])
        var r = q.imp(v, s, q.app(v, s, expo, [v0]),
                      q.imp(v, s, nonzero, q.imp(v, s, q.app(v, s, lt, [zero, v0]), q.eq(v, s, left, right))))
        return q.forall(v, s, 2, _guard(v, s, q, domain, [v1], r))
    raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)


def _poly_law(v: DagCheckView, mut s: Scratch, p: _Law, which: Int, bindings: List[Ref], base: UInt32) raises CheckFail -> Ref:
    # Q1–Q8 (Definition C-5P) over P and the base's carrier B, guarded by the base's domain.
    if base == NONE:
        raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)
    var b = _Law(p.sig, Ref(v.decl_operand(base, 2)), p.not_h, p.iff_h)
    var b_domain = NO_REF
    if v.decl_operand(base, 3) == 1:
        b_domain = Ref(v.decl_operand(base, 4))
    var b_zero = Ref(v.lit_bind(base, OP_ZERO))
    var b_one = Ref(v.lit_bind(base, OP_ONE))
    var b_add = Ref(v.lit_bind(base, OP_ADD))
    var b_mul = Ref(v.lit_bind(base, OP_MUL))
    var b_le = Ref(v.lit_bind(base, OP_LE))
    var b_expo_raw = v.lit_bind(base, OP_EXPONENT)
    var zero = bindings[OP_ZERO]
    var one = bindings[OP_ONE]
    var add = bindings[OP_ADD]
    var mul = bindings[OP_MUL]
    var negate = bindings[OP_NEG]
    var pow = bindings[OP_POW]
    var coeff = bindings[OP_COEFF]
    var v0 = make_bvar(v, s, 0)
    var v1 = make_bvar(v, s, 1)
    var v2 = make_bvar(v, s, 2)
    if which == 0:
        return p.forall(v, s, 1, p.eq(v, s, p.app(v, s, add, [v0, p.app(v, s, negate, [v0])]), zero))
    if which == 1:
        var left = p.app(v, s, mul, [v2, p.app(v, s, add, [v1, v0])])
        var right = p.app(v, s, add, [p.app(v, s, mul, [v2, v1]), p.app(v, s, mul, [v2, v0])])
        return p.forall(v, s, 3, p.eq(v, s, left, right))
    if which == 2 or which == 3:
        return p.eq(v, s, p.app(v, s, coeff, [b_zero if which == 2 else b_one]), zero if which == 2 else one)
    if which == 4 or which == 5:
        var left = p.app(v, s, coeff, [b.app(v, s, b_add if which == 4 else b_mul, [v1, v0])])
        var right = p.app(v, s, add if which == 4 else mul, [p.app(v, s, coeff, [v1]), p.app(v, s, coeff, [v0])])
        return b.forall(v, s, 2, _guard(v, s, b, b_domain, [v1, v0], p.eq(v, s, left, right)))
    if which == 6:
        return p.forall(v, s, 1, p.eq(v, s, p.app(v, s, pow, [v0, b_zero]), one))
    if which == 7:
        if b_expo_raw == NONE:
            raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)
        var left = p.app(v, s, pow, [v1, b.app(v, s, b_add, [v0, b_one])])
        var right = p.app(v, s, mul, [v1, p.app(v, s, pow, [v1, v0])])
        var r = p.imp(v, s, b.app(v, s, Ref(b_expo_raw), [v0]),
                      p.imp(v, s, b.app(v, s, b_le, [b_zero, v0]), p.eq(v, s, left, right)))
        return p.forall(v, s, 1, b.forall(v, s, 1, r))
    raise fail(RefusalKind.INTERNAL, DETAIL_DECL_FORM)


def _arrow(v: DagCheckView, mut s: Scratch, a: Ref, r: Ref) raises CheckFail -> Ref:
    var at = len(s.refs)
    s.refs.append(a)
    s.refs.append(r)
    return make_node(v, s, v.core().arrow, 0, 0, at)


def _op(v: DagCheckView, d: UInt32, i: Int) raises CheckFail -> UInt32:
    if i < 0 or i >= Int(v.decl_operand_count(d)):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(i))
    return v.decl_operand(d, UInt32(i))


struct KindLayout(Movable):
    """A literal kind's operands, read once (`SNT?T;*NR;*ND;?D;`)."""

    var impl: UInt32
    """The implementation code."""
    var carrier: Ref
    """`C`."""
    var domain: Ref
    """`D`, or `NO_REF`."""
    var bindings: List[Ref]
    """By `LiteralOp` code, `NO_REF` where unbound."""
    var bind_at: List[Int]
    """By `LiteralOp` code, the bound instance's operand position (for refusals), or -1."""
    var laws: List[UInt32]
    """By law number, `NONE` where not cited."""
    var base: UInt32
    """The base kind, or `NONE`."""

    def __init__(out self, v: DagCheckView, d: UInt32) raises CheckFail:
        """Read and shape-check the operands; a repeated operation or law is `MISMATCH`.

        Args:
            v: The view.
            d: A literal-kind declaration.

        Raises:
            CheckFail: `MISMATCH` for a malformed layout.
        """
        self.impl = _op(v, d, 1)
        self.carrier = Ref(_op(v, d, 2))
        var at = 3
        var has_domain = _op(v, d, at)
        if has_domain > 1:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(at))
        self.domain = Ref(_op(v, d, at + 1)) if has_domain == 1 else NO_REF
        # NONE is never an operand value: a slot it filled would read as absent, a second encoding.
        if has_domain == 1 and _op(v, d, at + 1) == NONE:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(at + 1))
        at += 1 + Int(has_domain)
        self.bindings = List[Ref](length=OP_COUNT, fill=NO_REF)
        self.bind_at = List[Int](length=OP_COUNT, fill=-1)
        var nb = Int(_op(v, d, at))
        for i in range(nb):
            var op = Int(_op(v, d, at + 1 + 2 * i))
            if op >= OP_COUNT or self.bindings[op] != NO_REF or _op(v, d, at + 2 + 2 * i) == NONE:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(at + 1 + 2 * i))
            self.bindings[op] = Ref(_op(v, d, at + 2 + 2 * i))
            self.bind_at[op] = at + 2 + 2 * i
        at += 1 + 2 * nb
        self.laws = List[UInt32](length=LAW_COUNT, fill=NONE)
        var nl = Int(_op(v, d, at))
        for i in range(nl):
            var code = Int(_op(v, d, at + 1 + 2 * i))
            if code >= LAW_COUNT or self.laws[code] != NONE or _op(v, d, at + 2 + 2 * i) == NONE:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(at + 1 + 2 * i))
            self.laws[code] = _op(v, d, at + 2 + 2 * i)
        at += 1 + 2 * nl
        var has_base = _op(v, d, at)
        if has_base > 1:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(at))
        self.base = _op(v, d, at + 1) if has_base == 1 else NONE
        if has_base == 1 and self.base == NONE:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(at + 1))
        if Int(v.decl_operand_count(d)) != at + 1 + Int(has_base):
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(at))


def check_literal_kind(v: DagCheckView, mut s: Scratch, sig: UInt32, d: UInt32, k: KindLayout, domain_type: Ref,
                       types: List[Ref]) raises CheckFail:
    """Check a literal kind in its parent, read in the parent's signature theory (module docstring).

    The caller has checked that the carrier is a type before `d`, and the
    domain and the bound instances closed canonical terms before it.

    Args:
        v: The pass's view.
        s: The scratch.
        sig: The parent's signature theory.
        d: The declaration.
        k: Its operands.
        domain_type: The domain's type, or `NO_REF`.
        types: The bound instances' types by `LiteralOp` code, `NO_REF` where unbound.

    Raises:
        CheckFail: The refusal.
    """
    var core = v.core()
    var parent = UInt64(v.decl_parent(d))
    if k.impl != IMPL_INTEGER and k.impl != IMPL_RATIONAL and k.impl != IMPL_POLYNOMIAL:
        raise fail(RefusalKind.UNSUPPORTED, DETAIL_DECL_FORM, 1)
    var rational = k.impl == IMPL_RATIONAL
    var poly = k.impl == IMPL_POLYNOMIAL
    # The head lit:<name>.
    var h = v.decl_head(d)
    if h == NONE or v.head_class(h) != K_LITERAL:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
    # The carrier: a ground type before d, headed by a type constructor other than the arrow.
    var w = len(s.words)
    var tv = type_params(v, s, k.carrier)
    s.words.shrink(w)
    if tv != 0 or t_class(v, s, k.carrier) != K_TYPE_CONSTRUCTOR or t_head(v, s, k.carrier) == core.arrow:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 2)
    if v.sig_carrier(sig, UInt32(k.carrier)) != NONE:
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM, 2)
    # The base (K2.2).
    var b_carrier = NO_REF
    if k.base != NONE:
        if not poly or v.decl_kind(k.base) != DECL_LITERAL_KIND:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        if not th_includes(v, s, parent, th_after(v, s, k.base)):
            raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
        if UInt32(v.lit_impl(k.base)) != IMPL_RATIONAL:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        b_carrier = Ref(v.decl_operand(k.base, 2))
        if b_carrier == k.carrier:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 2)
    elif poly:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    # The domain: C → Prop; a polynomial kind has none.
    var prop = Ref(core.prop)
    if k.domain != NO_REF:
        if poly:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 4)
        if domain_type != _arrow(v, s, k.carrier, prop):
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 4)
    # The bindings' types, NO_REF where the implementation binds none.
    var c = k.carrier
    var c_c = _arrow(v, s, c, c)
    var c_c_c = _arrow(v, s, c, c_c)
    var c_p = _arrow(v, s, c, prop)
    var c_c_p = _arrow(v, s, c, c_p)
    var want: List[Ref] = [c, c, c_c_c, c_c_c, c_c, c_c, c_c_c, c_p, c_c_p, c_c_p, NO_REF, NO_REF]
    if poly:
        var b_p = _arrow(v, s, b_carrier, c)
        want = [c, c, c_c_c, c_c_c, c_c, NO_REF, _arrow(v, s, c, b_p), NO_REF, NO_REF, NO_REF, b_p, b_p]
    var at = len(s.refs)
    s.refs.append(c)
    var eq_c = make_node(v, s, core.eq, 0, 0, at)
    for op in range(OP_COUNT):
        var x = k.bindings[op]
        if x == NO_REF:
            continue
        if want[op] == NO_REF:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        if types[op] != want[op]:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE)
        # An instance of a plain Constant (C1.4: never an overloaded constant); EXPONENT also of a definition.
        var ok = t_class(v, s, x) == K_CONSTANT
        if ok:
            var bd = v.head_decl(t_head(v, s, x))
            var bk = v.decl_kind(bd) if bd != NONE else UInt8(0)
            ok = bd != NONE and (bk == DECL_CONSTANT or (op == OP_EXPONENT and bk == DECL_DEFINITION))
            ok = ok and t_arity(v, s, x) == type_arity(v, s, t_head(v, s, x))
        if not ok:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        if x == eq_c:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        for other in range(op):
            if k.bindings[other] == x:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        # The summary's bindings (LITBIND) are these. termbank's writer derives LITBIND from the same operands, so this
        # is a consistency guard on the storage, not an independent check of the declaration.
        if v.lit_bind(d, op) != UInt32(x):
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var required: List[Int] = [OP_ZERO, OP_ONE, OP_ADD, OP_MUL, OP_NEG]
    if poly:
        required.append(OP_INDET)
        required.append(OP_COEFF)
    else:
        required.append(OP_LT)
        required.append(OP_LE)
    if rational:
        required.append(OP_INV)
    for op in required:
        if k.bindings[op] == NO_REF:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    if k.impl == IMPL_INTEGER and k.bindings[OP_INV] != NO_REF:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var has_pow = k.bindings[OP_POW] != NO_REF
    if poly:
        if has_pow and v.lit_bind(k.base, OP_EXPONENT) == NONE:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    elif has_pow != (k.bindings[OP_EXPONENT] != NO_REF):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    # ADD and MUL: ACU instances of the parent's signature with units ZERO and ONE; no other bound instance is one.
    for op in range(OP_COUNT):
        var x = k.bindings[op]
        if x == NO_REF:
            continue
        var inst = instance_info(v, s, sig, x)
        if op == OP_ADD or op == OP_MUL:
            var unit = k.bindings[OP_ZERO if op == OP_ADD else OP_ONE]
            if inst.acu == NONE or inst.unit != unit:
                raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
        elif inst.acu != NONE:
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
    # The laws: exactly the required ones, each stating its law, read in the parent's signature.
    var has_domain = k.domain != NO_REF
    for code in range(LAW_COUNT):
        var cited = k.laws[code]
        var required_law = law_required(code, k.impl, has_pow, has_domain)
        if cited == NONE:
            if required_law:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
            continue
        if not required_law:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        var kind = v.decl_kind(cited)
        if (kind != DECL_PROVEN and kind != DECL_AXIOM) or not th_includes(v, s, parent, th_after(v, s, cited)):
            raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
        var stated = rebuild(v, s, sig, Ref(v.decl_operand(cited, 1)))
        if stated != literal_law(v, s, sig, code, k.carrier, k.domain, k.bindings, k.base):
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
